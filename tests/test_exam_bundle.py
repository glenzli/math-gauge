from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile, ZipInfo

from scripts import exam_operator as exam


ROOT = Path(__file__).resolve().parents[1]


class ExamPolicyTest(unittest.TestCase):
    def setUp(self):
        self.policy = json.loads((ROOT / "protocol/exam-execution-policy-v1.4.1.json").read_bytes())
        self.open_proof = {"group": "open_proof", "parent": None, "budget_seconds": 10800}
        self.long_written = {**self.open_proof, "group": "written_proof"}
        self.followup = {"group": "independent_open_research", "parent": "Example:R1", "budget_seconds": 2700}

    def test_timeout_exemption_targets_open_proofs_not_all_long_or_open_research(self):
        run = exam.decision
        window = run(self.policy, self.open_proof, "answer-deadline", 1)
        self.assertEqual((window["action"], window["seconds"], window["context"]), ("collect", 900, "same-effective-attempt"))
        first = run(self.policy, self.long_written, "answer-deadline", 1)
        self.assertEqual((first["action"], first["context"], first["seconds"]), ("retry", "fresh", 10800))
        self.assertEqual(run(self.policy, self.long_written, "answer-deadline", 2), window)
        self.assertEqual(run(self.policy, self.followup, "answer-deadline", 1)["context"], "frozen-parent")

    def test_early_interruption_uses_shared_retries_and_system_error_keeps_attempt(self):
        for slot in (self.open_proof, self.long_written, self.followup):
            first = exam.decision(self.policy, slot, "retryable-interruption", 1)
            self.assertEqual((first["action"], first["next_effective_attempt"]), ("retry", 2))
            self.assertEqual(exam.decision(self.policy, slot, "retryable-interruption", 2)["outcome"], "delivery-failed")
            failure = exam.decision(self.policy, slot, "system-failure", 2, phase="collection")
            self.assertEqual(failure, {"action": "recover-system", "consumes_retry": False, "reset_collection_deadline": False})
            self.assertEqual(exam.decision(self.policy, slot, "unresolved", 1)["action"], "hold-for-evidence")

    def test_repeated_caps_use_same_attempt_and_current_phase_clock_without_cumulative_limit(self):
        cap = dict(time_left=200, reserve="unknown", session="yes")
        resumed = exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1, **cap)
        self.assertEqual((resumed["action"], resumed["context"], resumed["reset_answer_deadline"]),
                         ("continue", "same-effective-attempt", False))
        for count in (1, 2, 5, 100):
            for obsolete_reserve in ("available", "exhausted", "unknown"):
                self.assertEqual(exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1,
                                               continuations=count, **{**cap, "reserve": obsolete_reserve}), resumed)
        early_stop = exam.decision(self.policy, self.open_proof, "formal-output-exhausted", 1)
        self.assertEqual(early_stop, {"action": "recover-system", "reason": "unsupported-cumulative-output-limit",
                                      "consumes_retry": False, "reset_collection_deadline": False})
        overdue = {**cap, "time_left": 0}
        self.assertEqual(exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1,
                                       continuations=3, **overdue)["trigger"], "answer-deadline")
        self.assertEqual(exam.decision(self.policy, self.long_written, "single-generation-output-cap", 1,
                                       continuations=3, **overdue)["action"], "retry")
        missing = exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1,
                                time_left=200, reserve="available", session="no")
        self.assertEqual(missing["outcome"], "unresolved")
        collected_continuation = exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1,
                                               phase="collection", continuations=7, **cap)
        self.assertEqual(collected_continuation["action"], "continue")
        self.assertFalse(collected_continuation["reset_collection_deadline"])
        self.assertEqual(collected_continuation["prompt"], self.policy["output_budget"]["collection_continuation_prompt_zh"])
        normal = exam.decision(self.policy, self.open_proof, "final", 1, continuations=3)
        late = exam.decision(self.policy, self.open_proof, "final", 1, phase="collection")
        expired = exam.decision(self.policy, self.open_proof, "collection-deadline", 1, phase="collection")
        self.assertEqual(normal["scores"]["SMC"], "original_rubric")
        self.assertEqual(late["scores"], {"MC": "original_rubric", "RMC": "original_rubric", "SMC": 0})
        self.assertEqual(expired["scores"], {"MC": 0, "RMC": 0, "SMC": 0})
        self.assertEqual(exam.decision(self.policy, self.open_proof, "single-generation-output-cap", 1,
                                       phase="collection", **overdue), expired)

    def test_frozen_v2_and_v3_policies_keep_their_original_output_rules(self):
        legacy = {**self.policy, "schema": "math-gauge.assessment-execution-policy/v2",
                  "output_budget": {**self.policy["output_budget"], "continuations_per_effective_attempt": 1},
                  "collection_window": {**self.policy["collection_window"],
                      "output_budget_prompt_zh": "正式输出预算已耗尽。请在 15 分钟内提交已完成的内容。可以标明尚未完成的部分。"}}
        cap = dict(time_left=200, reserve="available", session="yes")
        self.assertEqual(exam.decision(legacy, self.open_proof, "single-generation-output-cap", 1,
                                       **cap)["action"], "continue")
        self.assertEqual(exam.decision(legacy, self.open_proof, "single-generation-output-cap", 1,
                                       continuations=1, **cap)["action"], "collect")
        repeated = {**legacy, "schema": "math-gauge.assessment-execution-policy/v3",
                    "output_budget": {**legacy["output_budget"], "continuations_per_effective_attempt": None}}
        self.assertEqual(exam.decision(repeated, self.open_proof, "single-generation-output-cap", 1,
                                       continuations=4, **cap)["action"], "continue")
        self.assertEqual(exam.decision(repeated, self.open_proof, "single-generation-output-cap", 1,
                                       continuations=4, **{**cap, "reserve": "exhausted"})["action"], "collect")


class ExamPreparationTest(unittest.TestCase):
    def test_release_only_declared_inputs_from_verified_adjacent_parent(self):
        slot = {"parent": "Example:R1", "id": "Example:R2", "task_id": "Example",
                "group": "independent_open_research", "message": "research/Example/control-inputs/R2.md"}
        payloads = {slot["message"]: b"current round\n", "research/Example/control-inputs/R3.md": b"future"}
        with TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            pack = root / "pack"
            pack.mkdir()
            final_raw = b"previous native final"
            (root / "final.md").write_bytes(final_raw)
            policy_sha = "example-policy"
            parent = root / "run-record.json"
            metadata = {"edition": exam.EDITION, "execution_policy_sha256": policy_sha,
                        "slots": [{"slot_id": "Example:R1", "outcome": "normal-final", "sealed_project": [],
                                   "final": {"path": "final.md", **exam.descriptor(final_raw)}}]}
            parent.write_bytes(exam.json_bytes(metadata))
            dispatch = {"execution_policy": {"sha256": policy_sha}}
            prepared = root / "prepared"
            exam.prepare_slot(pack, dispatch, slot, payloads, prepared, parent)
            self.assertEqual([path.name for path in (prepared / "candidate").iterdir()], ["task.md"])
            self.assertEqual((prepared / "candidate/task.md").read_bytes(), payloads[slot["message"]])
            (root / "final.md").write_bytes(b"changed original")
            with self.assertRaisesRegex(ValueError, "Parent bytes changed"):
                exam.prepare_slot(pack, dispatch, slot, payloads, root / "further", parent)
            self.assertFalse((root / "further").exists())

    def test_archives_reject_parent_traversal_and_links(self):
        for name, mode in (("../task.md", 0o100600), ("task.md", 0o120777)):
            buffer = BytesIO()
            with ZipFile(buffer, "w") as archive:
                member = ZipInfo(name)
                member.external_attr = mode << 16
                archive.writestr(member, b"payload")
            with self.assertRaises(ValueError):
                exam.read_zip(buffer.getvalue())


if __name__ == "__main__":
    unittest.main()
