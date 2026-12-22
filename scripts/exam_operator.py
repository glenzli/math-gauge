#!/usr/bin/env python3
"""Offline verification, slot preparation and policy decisions for a Math Gauge exam."""

import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
import math
from pathlib import Path, PurePosixPath
import stat
from zipfile import BadZipFile, ZipFile


EDITION = "1.4.1"
POLICY_PATH = "operator/execution-policy.json"
DISPATCH_PATH = "dispatch-manifest.json"
CHECKSUMS_PATH = "SHA256SUMS"
OPERATOR_FILES = {
    "START-HERE.zh.md", "exam.py", POLICY_PATH, DISPATCH_PATH,
    "operator/run-record.template.json", "operator/neutral/standards.md",
    "operator/neutral/invitation.md",
}
COUNTS = {"public": (20, 23), "private": (25, 27)}
EVENTS = (
    "final", "required-delivery-failure", "answer-deadline", "single-generation-output-cap",
    "formal-output-exhausted", "retryable-interruption", "system-failure",
    "unresolved", "collection-deadline",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest()}


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def checksums(files):
    return "".join(f"{sha256(body).hexdigest()}  {name}\n" for name, body in sorted(files.items())).encode()


def relative(name):
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and path.as_posix() == name
            and not set(name) & {"\\", ":", "\0"} and ".." not in path.parts,
            f"Unsafe exam path: {name!r}")
    return path


def read_file(root, name):
    target = root
    for part in relative(name).parts:
        target = target / part
        require(not target.is_symlink(), f"Symlink in exam file: {name}")
    require(target.is_file(), f"Missing exam file: {name}")
    return target.read_bytes()


def read_zip(raw):
    with ZipFile(BytesIO(raw)) as archive:
        members = archive.infolist()
        names = [member.filename for member in members]
        require(len(names) == len({name.casefold() for name in names}), "Repeated ZIP path")
        for member in members:
            relative(member.filename)
            require(not member.is_dir() and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG),
                    f"Non-regular ZIP member: {member.filename}")
        return {name: archive.read(name) for name in names}


def read_manifest(files, visibility, edition):
    manifest = json.loads(files["manifest.json"])
    require(manifest["edition"] == edition and manifest["visibility"] == visibility, "Wrong task volume")
    payloads = {name: raw for name, raw in files.items() if name not in {"manifest.json", CHECKSUMS_PATH}}
    require(manifest["files"] == {name: descriptor(raw) for name, raw in payloads.items()},
            f"Mismatched file hashes in {visibility} volume")
    require(files[CHECKSUMS_PATH] == checksums({name: raw for name, raw in files.items() if name != CHECKSUMS_PATH}),
            f"Invalid checksum list in {visibility} volume")
    tasks, slots = manifest["tasks"], manifest["slots"]
    require((len(tasks), len(slots)) == COUNTS[visibility], f"Unexpected {visibility} task coverage")
    return manifest


def validate_slots(tasks, slots, files, visibility, policy=None):
    by_id = {slot["id"]: slot for slot in slots}
    require(len(by_id) == len(slots) and len({task["id"] for task in tasks}) == len(tasks),
            f"Repeated {visibility} task or slot")
    declared = []
    for task in tasks:
        parent = None
        require(task["visibility"] == visibility and task["fixed_slots"], "Invalid task visibility or scope")
        for slot_id in task["fixed_slots"]:
            slot = by_id[slot_id]
            require(slot["parent"] == parent and slot["task_id"] == task["id"] and slot["visibility"] == visibility
                    and slot["group"] == task["group"] and slot_id.startswith(task["id"] + ":")
                    and type(slot["budget_seconds"]) is int and slot["budget_seconds"] > 0,
                    f"Invalid slot identity or parent: {slot_id}")
            if policy is not None:
                expected = timeout_retries(policy, slot)
                require(slot["timeout_retries"] == expected and slot["effective_attempts_max"] ==
                        policy["effective_attempts"]["max_per_slot"], f"Slot policy mismatch: {slot_id}")
            slot_files(slot, files)
            declared.append(slot_id)
            parent = slot_id
    require(Counter(declared) == {key: 1 for key in by_id}, "Incomplete fixed-slot chain")


def timeout_retries(policy, slot):
    counts = policy["effective_attempts"]["timeout_retries_by_group"]
    return counts.get(slot["group"], counts["default"])


def load_package(root):
    dispatch = json.loads(read_file(root, DISPATCH_PATH))
    require(dispatch["edition"] == EDITION and dispatch["schema"] == "math-gauge.exam-operator-snapshot/v2",
            "This operator expects a 1.4.1 exam package")
    volumes = dispatch["archives"]
    require(set(volumes) in ({"public"}, {"public", "private"}), "Invalid package scope")
    names = {ref["path"] for ref in volumes.values()}
    require(len(names) == len(volumes) and not names & OPERATOR_FILES, "Invalid volume names")
    files = {name: read_file(root, name) for name in OPERATOR_FILES | names}
    require(read_file(root, CHECKSUMS_PATH) == checksums(files), "Exam package checksum mismatch")
    policy_raw = files[POLICY_PATH]
    require(dispatch["execution_policy"] == {"path": POLICY_PATH, **descriptor(policy_raw)}, "Execution policy changed")
    policy = json.loads(policy_raw)
    policy_schema = policy["schema"]
    require(policy["edition"] == EDITION and policy_schema in {
        "math-gauge.assessment-execution-policy/v2", "math-gauge.assessment-execution-policy/v3",
        "math-gauge.assessment-execution-policy/v4"},
            "Unsupported execution policy")
    output = policy["output_budget"]
    limit = output["continuations_per_effective_attempt"]
    if policy_schema.endswith("/v2"):
        require(type(limit) is int and limit >= 0, "Invalid frozen continuation limit")
    else:
        require(limit is None, "This policy permits repeated continuations")
    if policy_schema.endswith("/v4"):
        require(output["budget"] == "provider_native_per_generation_only"
                and output["cumulative_output_limit"] is None
                and output["continuation_output_reserve"] is None
                and output["reset_answer_deadline"] is False
                and output["reset_collection_deadline"] is False,
                "A v4 exam may not impose an aggregate output or continuation reserve limit")
    require(dispatch["source_edition"] == policy["score_source_edition"], "Wrong source edition")

    slots = {}
    neutral = set()
    for visibility, ref in volumes.items():
        raw = files[ref["path"]]
        require(ref == {"path": ref["path"], **descriptor(raw)}, f"Changed {visibility} archive")
        payloads = read_zip(raw)
        manifest = read_manifest(payloads, visibility, EDITION)
        require(manifest["execution_policy_sha256"] == dispatch["execution_policy"]["sha256"], "Volume uses another policy")
        validate_slots(manifest["tasks"], manifest["slots"], payloads, visibility, policy)
        neutral.update(task["id"] for task in manifest["tasks"] if task["neutral_continuation_eligible"])
        for slot in manifest["slots"]:
            require(slot["id"] not in slots, "Repeated slot across volumes")
            slots[slot["id"]] = slot, payloads
    counts = dispatch["counts"]
    require(counts["tasks"] == sum(COUNTS[key][0] for key in volumes) and counts["fixed_deliveries"] == len(slots),
            "Dispatch counts disagree with task volumes")
    eligible = dispatch["eligible_neutral_continuation"]["task_ids"]
    require(len(eligible) == len(neutral) and set(eligible) == neutral, "Wrong conditional continuation list")
    return dispatch, policy, slots


def slot_files(slot, payloads):
    files = {"task.md": payloads[slot["message"]]}
    instruction = slot.get("instructions")
    if instruction:
        files["rules.md"] = payloads[instruction]
    prefix = (PurePosixPath(slot["message"]).parent if slot["group"] == "independent_open_research"
              else PurePosixPath("cases", slot["task_id"], "attachments"))
    for name in slot.get("provided_files", []):
        target = relative(name).relative_to(prefix).as_posix()
        require(target not in files, f"Conflicting candidate material: {target}")
        files[target] = payloads[name]
    require(len(files) == len({name.casefold() for name in files}), "Candidate paths differ only by case")
    return files


def parent_binding(record, slot, policy_sha):
    if slot["parent"] is None:
        require(record is None, "This slot starts without a parent")
        return None
    require(record is not None, f"Provide the frozen operator record for {slot['parent']}")
    record = record.absolute()
    raw = read_file(record.parent.resolve(), record.name)
    ledger = json.loads(raw)
    require(ledger["edition"] == EDITION and ledger["execution_policy_sha256"] == policy_sha,
            "Parent record uses another edition or policy")
    rows = [row for row in ledger["slots"] if row["slot_id"] == slot["parent"]]
    require(len(rows) == 1 and rows[0]["outcome"] == "normal-final",
            "The fixed trajectory needs its adjacent sealed normal final")
    row, = rows
    refs = [row["final"], *row["sealed_project"]]
    if slot["group"] == "lean":
        require({"Main.lean", "alignment.json"} <= {PurePosixPath(ref["path"]).name for ref in refs[1:]},
                "The adjacent Lean parent needs its sealed project and alignment table")
    for ref in refs:
        require(isinstance(ref, dict), "Missing parent file binding")
        name = ref["path"]
        require(ref == {"path": name, **descriptor(read_file(record.parent.resolve(), name))}, "Parent bytes changed")
    return {"slot_id": slot["parent"], "run_record": descriptor(raw), "final": row["final"],
            "sealed_project": row["sealed_project"]}


def prepare_slot(root, dispatch, slot, payloads, output, parent_record=None):
    output = output.absolute()
    require(not output.exists() and not output.is_symlink() and output.parent.is_dir(), "Choose a fresh output directory")
    require(not output.resolve().is_relative_to(root.resolve()), "Keep the release workspace outside the exam package")
    policy_sha = dispatch["execution_policy"]["sha256"]
    parent = parent_binding(parent_record, slot, policy_sha)
    materials = slot_files(slot, payloads)
    output.mkdir(mode=0o700)
    for name, raw in materials.items():
        target = output / "candidate" / relative(name)
        target.parent.mkdir(parents=True, mode=0o700, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
    receipt = {"edition": EDITION, "execution_policy_sha256": policy_sha, "slot": slot, "parent": parent,
               "materials": {name: descriptor(raw) for name, raw in sorted(materials.items())}}
    (output / "issue.json").write_bytes(json_bytes(receipt))
    return receipt


def decision(policy, slot, event, attempt, *, phase="formal", continuations=0, time_left=None,
             reserve="unknown", session="unknown"):
    maximum = policy["effective_attempts"]["max_per_slot"]
    budget = policy["output_budget"]
    continuation_limit = budget["continuations_per_effective_attempt"]
    window = policy["collection_window"]
    time_limited = policy["schema"].endswith("/v4")
    require(type(attempt) is int and 1 <= attempt <= maximum, "Invalid effective attempt")
    require(phase in {"formal", "collection"} and event in EVENTS, "Invalid execution event or phase")
    require(type(continuations) is int and continuations >= 0
            and (continuation_limit is None or continuations <= continuation_limit),
            "Invalid continuation count")

    def collect(trigger):
        return {"action": "collect", "trigger": trigger, "context": "same-effective-attempt", "seconds": window["seconds"],
                "prompt": window["prompt_zh" if trigger == "answer-deadline" else "output_budget_prompt_zh"]}

    def retry():
        return {"action": "retry", "next_effective_attempt": attempt + 1,
                "context": "frozen-parent" if slot["parent"] else "fresh", "seconds": slot["budget_seconds"]}

    if event == "unresolved":
        return {"action": "hold-for-evidence", "outcome": "unresolved"}
    if event == "system-failure":
        return {"action": "recover-system", "consumes_retry": False, "reset_collection_deadline": False}
    if event == "final":
        if phase == "formal":
            return {"action": "settle", "outcome": "normal-final",
                    "scores": {mode: "original_rubric" for mode in ("MC", "RMC", "SMC")}}
        return {"action": "settle", "outcome": "collected-final", "scores": window["final_within_window"]}
    if event == "required-delivery-failure":
        return {"action": "settle", "outcome": "required-delivery-failure"}
    if time_limited and event == "formal-output-exhausted":
        # An aggregate output stop under this policy is an operator interruption,
        # not a candidate deadline or an exhausted effective attempt.
        return {"action": "recover-system", "reason": "unsupported-cumulative-output-limit",
                "consumes_retry": False, "reset_collection_deadline": False}
    if time_limited and event == "single-generation-output-cap":
        require(time_left is not None and math.isfinite(time_left) and time_left >= 0,
                "Provide the observed remaining time in the current phase")
        if time_left > 0:
            if session != "yes":
                return {"action": "hold-for-evidence", "outcome": "unresolved", "reason": "context-unavailable"}
            prompt_key = "collection_continuation_prompt_zh" if phase == "collection" else "continuation_prompt_zh"
            continuation = {"action": "continue", "context": "same-effective-attempt",
                            "reset_answer_deadline": False, "prompt": budget[prompt_key]}
            if phase == "collection":
                continuation["reset_collection_deadline"] = False
            return continuation
        event = "collection-deadline" if phase == "collection" else "answer-deadline"
    if phase == "collection":
        if event == "collection-deadline":
            return {"action": "settle", "outcome": "collection-failure", "scores": window["no_eligible_final_within_window"]}
        return {"action": "retain-collection-deadline"}
    require(event != "collection-deadline", "A collection deadline requires an open collection window")
    if event == "single-generation-output-cap":
        require(time_left is not None and math.isfinite(time_left) and time_left >= 0, "Provide the observed remaining formal time")
        if continuations == continuation_limit or reserve == "exhausted":
            return collect("formal-output-exhausted")
        if time_left > 0:
            if reserve == "available" and session == "yes":
                return {"action": "continue", "context": "same-effective-attempt", "reset_answer_deadline": False,
                        "prompt": budget["continuation_prompt_zh"]}
            return {"action": "hold-for-evidence", "outcome": "unresolved", "reason": "reserve-or-context-unavailable"}
        event = "answer-deadline"
    if event == "formal-output-exhausted":
        return collect(event)
    if event == "answer-deadline":
        return retry() if attempt < maximum and attempt <= timeout_retries(policy, slot) else collect(event)
    return retry() if attempt < maximum else {"action": "settle", "outcome": "delivery-failed"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parent)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify", help="Check both the outer inventory and each task volume")
    listing = commands.add_parser("list", help="List fixed slots, their parents and formal limits")
    listing.add_argument("--visibility", choices=tuple(COUNTS))
    prepare = commands.add_parser("prepare", help="Stage only the selected slot's original candidate materials")
    prepare.add_argument("slot")
    prepare.add_argument("--out", type=Path, required=True)
    prepare.add_argument("--parent-record", type=Path)
    decide = commands.add_parser("decide", help="Apply the frozen policy to an observed execution event")
    decide.add_argument("slot")
    decide.add_argument("event", choices=EVENTS)
    decide.add_argument("--attempt", type=int, required=True)
    decide.add_argument("--phase", choices=("formal", "collection"), default="formal")
    decide.add_argument("--continuations", type=int, default=0, help="Number of prior continuations in this effective attempt")
    decide.add_argument("--time-left-seconds", type=float)
    decide.add_argument("--output-reserve", choices=("available", "exhausted", "unknown"), default="unknown",
                        help="Reserve observation for historical v2/v3 exam packages")
    decide.add_argument("--session-resumable", choices=("yes", "no", "unknown"), default="unknown")
    args = parser.parse_args(argv)
    try:
        root = args.package.resolve()
        dispatch, policy, slots = load_package(root)
        if args.command == "verify":
            result = {"edition": EDITION, "verified": True, "counts": dispatch["counts"],
                      "execution_policy": dispatch["execution_policy"]}
        elif args.command == "list":
            result = [{key: slot[key] for key in ("id", "visibility", "group", "parent", "budget_seconds", "timeout_retries")}
                      for slot, _ in slots.values() if args.visibility is None or slot["visibility"] == args.visibility]
        else:
            require(args.slot in slots, f"Unknown slot: {args.slot}")
            slot, payloads = slots[args.slot]
            if args.command == "prepare":
                result = prepare_slot(root, dispatch, slot, payloads, args.out, args.parent_record)
            else:
                result = decision(policy, slot, args.event, args.attempt, phase=args.phase,
                                  continuations=args.continuations, time_left=args.time_left_seconds,
                                  reserve=args.output_reserve, session=args.session_resumable)
    except (ValueError, OSError, KeyError, TypeError, BadZipFile) as error:
        parser.exit(1, f"Exam operator: {error}\n")
    print(json_bytes(result).decode(), end="")


if __name__ == "__main__":
    main()
