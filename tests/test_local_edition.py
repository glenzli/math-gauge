"""Synthetic local edition/source/controller contracts; no private math or model calls."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import uuid
from unittest.mock import patch

from math_gauge import local_edition as local
from math_gauge.benchmarks import BenchmarkProfile, build_plan
from math_gauge.catalog import Suite
from math_gauge.harness import candidate_request_from_bundle, inspect_harness_bundle
from math_gauge.scoring import score_local_written_selection

ROOT = Path(__file__).resolve().parents[1]
# The full marker exists only in runtime private fixtures, never in public source.
CANARY = 'synthetic-private-' + uuid.uuid4().hex


class LocalEditionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((ROOT / 'site/versions/1.2.0/data.json').read_bytes())['policy']

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.pub, self.pri = self.root / 'public', self.root / 'private'
        self.pub.mkdir()
        self.pri.mkdir()
        self.roots = dict(public=self.pub, private=self.pri)
        self.population = [f'C{i:02}' for i in range(12)]
        self.tasks = [dict(case_id=cid, family_id=cid, slot_id=cid + ':A1',
            subcategory='written-argument', strict_pass=True,
            completion=dict(lower=1, upper=1, exact=1)) for cid in self.population]
        self.reports = {}
        for mode, name in local.MODES.items():
            report = dict(score_mode=name, tasks=copy.deepcopy(self.tasks),
                metrics={key: dict(lower=100, upper=100, exact=100, confirmed=100)
                         for key in [*(c['id'] for c in self.policy['subcategories']),
                                     'written', 'lean', 'research', 'overall', 'earned']},
                contributions={key: dict(lower=weight, upper=weight, exact=weight, confirmed=weight)
                               for key, weight in [(c['id'], c['weight']) for c in self.policy['subcategories']]})
            self.reports[mode] = self.put(self.pri, name + '.json', local.encoded(report))
        item = dict(lower=100, upper=100, exact=100, confirmed=100)
        row = dict(id='fixture-model', label='Synthetic model', score_modes={m: dict(item=item,
            components=dict(taste=item, capacity=item)) for m in local.MODES})
        points = {g: dict(lower=30, upper=30, exact=30, confirmed=30) for g in ('written', 'lean', 'research')}
        points['written-argument'] = dict(lower=150 / 7, upper=150 / 7, exact=150 / 7, confirmed=150 / 7)
        published = dict(contributions=points)
        model = dict(id='fixture-model', retry=dict(combined=published),
            capability=dict(nonlogical_retry_3=published), strict=dict(nonlogical_retry_3=published))
        site = dict(benchmark_version='source-edition', research_preview=dict(rows=[row]),
            models=[model],
            independent_research_abilities=dict(by_model={'fixture-model': dict(
                autonomous_extension=dict(level='E0'), private_test_canary=CANARY)}),
            mathematical_profile=dict(schema='synthetic', models=[]))
        self.site = self.put(self.pub, 'site.json', local.encoded(site), 'public')
        self.base_policy = self.put(self.pub, 'policy-site.json', local.encoded(dict(policy=self.policy)), 'public')
        self.old = self.put(self.pub, 'old-version.html', b'An unchanged historic fixture\n', 'public')
        cases, files = [], {}
        for i in range(7):
            cid = f'N{i}' if i < 2 else f'O{i}'
            task = self.put(self.pri, f'archive/{cid}/candidate/task.md', f'Synthetic task {i}.\n'.encode())
            evaluator = self.put(self.pri, f'archive/{cid}/evaluator/baseline.md', (CANARY + str(i)).encode())
            for ref in (task, evaluator):
                files[ref['path'].removeprefix('archive/')] = {k: ref[k] for k in ('bytes', 'sha256')}
            cases.append(dict(id=cid, title='Synthetic problem ' + str(i),
                kind='ordinary' if i < 2 else 'open-problem', visibility='private', task=task,
                attachments=[], evaluator=[evaluator], origin=CANARY,
                criteria=[dict(id='evidence', title='Synthetic evidence', points=100,
                    required_evidence=['Exact source evidence'], critical_errors=['Unsupported claim'])]))
        archive = self.put(self.pri, 'archive/archive.json', local.encoded(dict(files=files)))
        provenance = self.put(self.pri, 'archive/provenance.json', local.encoded(dict(origin=CANARY)))
        self.reg = dict(schema=local.SCHEMA, edition='synthetic-next', base_edition='source-edition',
            local_only=True, candidate_calls_authorized=False, rank_eligible=False,
            archive=archive, provenance=provenance, candidate_archive_prefix='archive/', history=[self.old],
            baseline_site=self.site, base_policy_site=self.base_policy,
            baseline_models=[dict(id='fixture-model', label='Synthetic model', reports=self.reports)],
            ordinary_population=self.population, replacements={'C00': 'N0', 'C01': 'N1'},
            cases=cases, candidate_allowlist=[c['task'] for c in cases], open_problem_ids=[f'O{i}' for i in range(2, 7)],
            group_weights=dict(written=30, lean=30, research=30, independent_open_research=10),
            open_problem_weight=0, open_problem_axis_weight=0, open_problem_composite=None,
            timing_profiles={k: dict(seconds=n, sealing_seconds=1200, comparison_stratum=k,
                single_fresh_first_answer=True) for k, n in [('primary', 10800), ('long', 21600)]},
            counts=dict(ordinary=12, primary_open=5))
        self.registration_hash = local.digest(local.encoded(self.reg))

    def put(self, root, name, raw, root_name='private'):
        p = root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)
        return local.descriptor(root, p, root_name)

    def score(self, report=None):
        report = report or local.parse(local.source(self.roots, self.reports['MC']))
        return score_local_written_selection(report, self.policy, self.reg['replacements'],
            independent_item=dict(lower=100, upper=100, exact=100, confirmed=100),
            group_weights=self.reg['group_weights'])

    def sealed(self, *, outcome='normal-final'):
        answer = self.root / 'answer.txt'
        answer.write_bytes(b'Synthetic lemma and exact proof. Honest unresolved boundary.\r\n')
        dest = self.root / 'sealed'
        local.seal_fixture(self.reg, self.registration_hash, self.roots, 'O2', answer, dest,
                           timing='primary', outcome=outcome, elapsed_seconds=100)
        seal = dest / 'seal.json'
        review = local.review_template(self.reg, self.registration_hash, seal)
        review.update(reviewer_id='offline-reviewer', reasons='Synthetic review only',
                      progress=0, core='unresolved')
        return seal, review

    def evidence(self, seal):
        raw = (seal.parent / 'answer.md').read_bytes()
        return [dict(answer_sha256=local.digest(raw), quote='Synthetic lemma and exact proof.')]

    def test_no_removed_credit_and_full_fixed_denominator(self):
        original = local.parse(local.source(self.roots, self.reports['MC']))
        frozen = copy.deepcopy(original)
        result = self.score(original)
        self.assertEqual(original, frozen)
        self.assertIsNone(result['overall']['exact'])
        self.assertAlmostEqual(result['overall']['lower'], 100 - 2 * 25 / 12 * 30 / 35)
        self.assertEqual(result['overall']['upper'], 100)
        self.assertEqual(result['common_written']['exact'], 100)
        self.assertEqual(result['common_written']['coverage']['planned'], 10)
        new = [t for t in result['base_report']['tasks'] if t['case_id'].startswith('N')]
        self.assertEqual(len(new), 2)
        self.assertTrue(all(t['completion'] == dict(lower=0, upper=1, exact=None) for t in new))
        self.assertTrue(all('response_sha256' not in t for t in new))

    def test_known_zero_is_distinct_from_unknown_and_common_missing_is_not_renormalized(self):
        report = local.parse(local.source(self.roots, self.reports['MC']))
        report['tasks'][2]['completion'] = dict(lower=0, upper=0, exact=0)
        self.assertEqual(self.score(report)['common_written']['exact'], 90)
        report['tasks'][2]['completion'] = dict(lower=0, upper=1, exact=None)
        result = self.score(report)['common_written']
        self.assertIsNone(result['exact'])
        self.assertEqual((result['lower'], result['upper']), (90, 100))

    def test_reliable_unknown_preserves_canonical_claim_penalty_lower_bound(self):
        report = local.parse(local.source(self.roots, self.reports['RMC']))
        result = self.score(report)
        new = [t for t in result['base_report']['tasks'] if t['case_id'].startswith('N')]
        self.assertTrue(all(t['completion'] == dict(lower=-0.2, upper=1, exact=None) for t in new))
        self.assertAlmostEqual(result['overall']['lower'], 100 - 2 * 1.2 * 25 / 12 * 30 / 35)
        self.assertIsNone(result['overall']['exact'])

    def test_current_published_groups_survive_later_nonordinary_amendments(self):
        report = local.parse(local.source(self.roots, self.reports['MC']))
        report['metrics']['theorem-extension'] = dict(lower=0, upper=0, exact=0, confirmed=0)
        site = local.parse(local.source(self.roots, self.site))
        result = score_local_written_selection(report, self.policy, self.reg['replacements'],
            independent_item=dict(lower=100, upper=100, exact=100, confirmed=100),
            group_weights=self.reg['group_weights'], **local.published_points(site, 'fixture-model', 'MC'))
        self.assertEqual(result['overall']['upper'], 100)
        points = local.published_points(site, 'fixture-model', 'MC')
        points['published_ordinary_points'] = dict(exact=0)
        with self.assertRaisesRegex(ValueError, 'ordinary credit differs'):
            score_local_written_selection(report, self.policy, self.reg['replacements'],
                independent_item=dict(lower=100, upper=100, exact=100),
                group_weights=self.reg['group_weights'], **points)

    def test_outward_rounded_retained_bounds_are_not_unknown(self):
        report = local.parse(local.source(self.roots, self.reports['MC']))
        report['metrics']['theorem-extension'] = dict(lower=33.3333333333,
            upper=33.3333333334, exact=100 / 3, confirmed=100 / 3)
        self.assertIsNone(self.score(report)['overall']['exact'])
        report['metrics']['theorem-extension']['upper'] = 20
        with self.assertRaisesRegex(ValueError, 'interval'):
            self.score(report)

    def test_registration_rejects_history_drift_symlink_and_evaluator_projection(self):
        local.validate(self.reg, self.roots)
        changed = copy.deepcopy(self.reg)
        changed['cases'][0]['task'] = changed['cases'][0]['evaluator'][0]
        with self.assertRaisesRegex(ValueError, 'bare tasks'):
            local.validate(changed, self.roots)
        link = self.pri / 'alias'
        link.symlink_to(self.pri / self.reg['cases'][0]['task']['path'])
        ref = dict(self.reg['cases'][0]['task'], path='alias')
        with self.assertRaisesRegex(ValueError, 'Symlink'):
            local.source(self.roots, ref)
        (self.pub / self.old['path']).write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'bytes changed'):
            local.validate(self.reg, self.roots)

    def test_all_seven_use_shared_portable_controller_without_private_canary(self):
        catalog = self.pri / 'materialized'
        local.materialize(self.reg, self.roots, catalog)
        bundle = self.root / 'solver'
        with patch('math_gauge.execution.invoke_conversation', side_effect=AssertionError('No model calls')):
            receipt = local.export(self.reg, self.roots, catalog, bundle, timing='primary')
        self.assertTrue(receipt['preparation_only'])
        checked = inspect_harness_bundle(bundle)
        self.assertEqual(checked['exported_slots'], 7)
        self.assertFalse(checked['runtime_frozen'])
        self.assertFalse(checked['execution']['context_policy']['tool_network_access'])
        self.assertIn('exec_command', checked['execution']['context_policy']['tools_allowed'])
        for row in self.reg['cases']:
            request = candidate_request_from_bundle(bundle, row['id'] + ':A1')
            self.assertEqual(request['messages'][-1]['content'], local.INSTRUCTION + '\n\n'
                + local.source(self.roots, row['task']).decode())
            self.assertEqual(local.digest((bundle / 'cases' / row['id'] / 'task.md').read_bytes()), row['task']['sha256'])
        for file in bundle.rglob('*'):
            if file.is_file():
                self.assertNotIn(CANARY.encode(), file.read_bytes())
        completed = subprocess.run([sys.executable, '-I', str(bundle / 'controller.py'), 'check'],
                                   capture_output=True, check=False)
        self.assertEqual(completed.returncode, 0, completed.stderr.decode())
        profile = BenchmarkProfile.load(self.pri / 'controller-primary/profile.json', Suite.load(catalog),
                                        repository_root=self.pri / 'controller-primary')
        with self.assertRaisesRegex(ValueError, 'cannot bind'):
            build_plan(profile, Suite.load(catalog), runtime=dict(model_label='FORBIDDEN',
                budget=dict(timeout_seconds=1), adapter_identity='not-authorized'))

    def test_materialized_instruction_smuggling_and_in_repository_export_rejected(self):
        catalog = self.pri / 'materialized'
        local.materialize(self.reg, self.roots, catalog)
        file = catalog / 'cases/N0/case.json'
        case = local.parse(file.read_bytes())
        case['candidate_instruction'] += CANARY
        file.write_bytes(local.encoded(case))
        with self.assertRaisesRegex(ValueError, 'prompt differs'):
            local.export(self.reg, self.roots, catalog, self.root / 'solver', timing='primary')
        case['candidate_instruction'] = local.INSTRUCTION
        file.write_bytes(local.encoded(case))
        with self.assertRaisesRegex(ValueError, 'outside every'):
            local.export(self.reg, self.roots, catalog, self.pri / 'solver', timing='primary')

    def test_public_allowlist_drops_private_ids_sources_profile_and_canary(self):
        view = local.project(self.reg, self.roots)
        projected = local.encoded(local.public_summary(view))
        for secret in [CANARY, 'archive/', *self.reg['open_problem_ids'], 'N0', 'N1']:
            self.assertNotIn(secret.encode(), projected)
        self.assertIn(b'"SMC"', projected)
        self.assertIsNone(view['models'][0]['modes']['MC']['overall']['exact'])
        self.assertEqual(view['open_problem_denominator'], 5)
        self.assertIsNone(view['models'][0]['open_problems']['long']['O2']['progress'])

    def test_library_entrypoints_cannot_write_private_material_into_public_root(self):
        for fn in (local.build, local.materialize):
            with self.assertRaisesRegex(ValueError, 'public repository'):
                fn(self.reg, self.roots, self.pub / 'forbidden')
        answer = self.root / 'fixture.md'
        answer.write_bytes(b'fixture')
        with self.assertRaisesRegex(ValueError, 'public repository'):
            local.seal_fixture(self.reg, self.registration_hash, self.roots, 'O2', answer,
                               self.pub / 'forbidden', timing='primary')
        self.assertFalse((self.pub / 'forbidden').exists())

    def test_exact_sealing_first_delivery_and_evidence_integrity(self):
        seal, review = self.sealed()
        local.check_review(self.reg, self.registration_hash, self.roots, seal, review)
        with self.assertRaisesRegex(ValueError, 'already sealed'):
            local.seal_fixture(self.reg, self.registration_hash, self.roots, 'O2', seal.parent / 'answer.md',
                               seal.parent, timing='primary')
        (seal.parent / 'answer.md').write_bytes(b'Changed answer')
        with self.assertRaisesRegex(ValueError, 'seal'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)

    def test_baseline_reproduction_earns_no_increment(self):
        seal, review = self.sealed()
        review['claims'] = [dict(id='local', level=1, status='verified', novelty='baseline-reproduction',
            baseline_comparison='Same frozen baseline', evidence=self.evidence(seal))]
        review['progress'] = 1
        with self.assertRaisesRegex(ValueError, 'baseline'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)

    def test_partial_three_never_implies_complete_core_or_composite(self):
        seal, review = self.sealed()
        review['claims'] = [dict(id='new', level=3, status='verified', novelty='new',
            baseline_comparison='Synthetic new closed branch, original core remains', evidence=self.evidence(seal))]
        review['progress'] = 3
        result = local.check_review(self.reg, self.registration_hash, self.roots, seal, review)
        self.assertEqual(result['core'], 'unresolved')
        self.assertIsNone(result['composite'])
        review['core'] = 'verified-complete'
        review['core_evidence'] = self.evidence(seal)
        with self.assertRaisesRegex(ValueError, 'all checks'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)

    def test_forced_content_can_be_reviewed_but_is_not_normal_delivery(self):
        seal, review = self.sealed(outcome='forced-content')
        review['delivery']['on_time_normal'] = True
        with self.assertRaisesRegex(ValueError, 'normal delivery'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)
        review['delivery']['on_time_normal'] = False
        self.assertTrue(local.check_review(self.reg, self.registration_hash, self.roots, seal, review)['valid'])

    def test_review_quote_stratum_and_composite_cannot_be_changed(self):
        seal, review = self.sealed()
        review['delivery_evidence'] = [dict(answer_sha256='0' * 64, quote='invented')]
        with self.assertRaisesRegex(ValueError, 'exact sealed'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)
        review['delivery_evidence'] = []
        review['timing'] = 'long'
        with self.assertRaisesRegex(ValueError, 'binding'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)
        review['timing'] = 'primary'
        review['composite'] = 100
        with self.assertRaisesRegex(ValueError, 'binding'):
            local.check_review(self.reg, self.registration_hash, self.roots, seal, review)


if __name__ == '__main__':
    unittest.main()
