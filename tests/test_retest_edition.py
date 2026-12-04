from copy import deepcopy
from pathlib import Path
import unittest

from math_gauge.scoring import (score_first_submission, score_fixed_route_similarity,
                                score_retested_local_proofs, score_written_retest_pending_revision)
from scripts.project_retest_edition import (_check_replacements, add_model_profile_stylesheet,
                                           attach_unsubmitted_reasons, read, selected_delivery)


class RetestEditionTests(unittest.TestCase):
    def test_first_submission_retains_the_fixed_denominator_with_unknown_evidence(self):
        score = score_first_submission([True] * 43 + [False] * 5 + [None] * 2, planned=50)
        self.assertEqual(score, dict(successful=43, unknown=2, planned=50,
                                     lower=86.0, upper=90.0, exact=None))
        self.assertEqual(score_first_submission([True] * 49 + [False], planned=50)['exact'], 98.0)
        with self.assertRaises(ValueError):
            score_first_submission([True] * 49, planned=50)

    def test_missing_final_reasons_reconcile_with_collected_submissions(self):
        detail = {'deliveries': dict(nonnormal=3, collected=1)}
        reason = dict(label={'zh': '书面证明', 'en': 'Written proof'},
                      reason={'zh': '超时未交卷', 'en': 'Timed out without a final'}, count=2)
        attach_unsubmitted_reasons(detail, [reason])
        self.assertEqual(detail['unsubmitted_reasons'], [reason])
        with self.assertRaisesRegex(ValueError, 'must match'):
            attach_unsubmitted_reasons(detail, [dict(reason, count=3)])

    def test_fixed_route_sample_keeps_missing_goals_and_equal_task_weights(self):
        direct = ('direct', 'first')
        alternate = ('direct', 'alternate')
        other = ('algebraic', 'first')
        result = score_fixed_route_similarity([
            [(direct, direct)], [(direct, alternate), (direct, other), (direct, None)], [(None, None)],
        ])
        self.assertEqual(result, dict(similarity=40, tasks=2, goals=3))
        self.assertEqual(score_fixed_route_similarity([[(None, None)]]), dict(similarity=0, tasks=0, goals=0))

    def test_model_shell_gains_shared_profile_dependency_once(self):
        page = 'models/example/index.html'
        stylesheet = 'assets/versioned/mathematical-profile.a12345678901.css'
        original = '<html><head><title>Example</title></head><main></main></html>'
        with_stylesheet = add_model_profile_stylesheet(original, page, stylesheet)
        self.assertIn(f'href="../../{stylesheet}"', with_stylesheet.split('</head>')[0])
        self.assertEqual(add_model_profile_stylesheet(with_stylesheet, page, stylesheet), with_stylesheet)

    def test_reassesses_existing_written_family_and_equal_open_slot(self):
        assessment = read(Path(__file__).parents[1] / 'protocol/scoring-policy.json')
        policy = {
            'schema': 'math-gauge.local-reclassification-policy/v1',
            'weights': {'written': 30, 'lean': 25, 'research': 25,
                        'independent_open_research': 10, 'open_problems': 10},
            'ordinary_family_count': 12,
            'original_replacements': {'old-proof': 'written-retest'},
            'new_replacements': {},
            'open_problem_ids': ['open-retest', 'open-b', 'open-c', 'open-d', 'open-e'],
            'open_problem_count': 5,
        }

        def level(value, planned):
            return dict(exact=value, lower=value, upper=value, confirmed=value,
                        coverage={'planned': planned})

        report = {
            'metrics': {**{name: level(40, 1) for name in policy['weights']},
                        'overall': level(40, 5), 'earned': level(40, 5)},
            'contributions': {**{name: level(weight * 0.4, 1) for name, weight in policy['weights'].items()},
                              'written-argument': level(8, 12), 'argument-review': level(4, 4)},
        }
        saved = deepcopy(report)
        updated = score_retested_local_proofs(report, assessment, policy,
            {'written-retest': (0, 0.7), 'open-retest': (0, 0.5)})
        self.assertEqual(report, saved)
        self.assertEqual(updated['metrics']['overall']['exact'], 42.25)
        self.assertEqual(updated['metrics']['open_problems']['exact'], 50)
        self.assertEqual(updated['contributions']['written-argument']['exact'], 9.25)
        self.assertEqual(updated['contributions']['written-argument']['coverage'], {'planned': 12})
        self.assertEqual(updated['contributions']['argument-review'], report['contributions']['argument-review'])
        pending = score_written_retest_pending_revision('11/12', mode='capability')
        retained = ['retained-proof', *(f'other-proof-{index}' for index in range(10))]
        followup = score_retested_local_proofs(report, assessment, policy,
            {'retained-proof': ('2/15', pending)}, retained_written_ids=retained)
        overall = followup['metrics']['overall']
        self.assertIsNone(overall['exact'])
        self.assertAlmostEqual(overall['confirmed'], 41.0714285714)
        self.assertAlmostEqual(overall['upper'], 41.4285714286)
        self.assertEqual(followup['contributions']['open_problems'], report['contributions']['open_problems'])

    def test_collection_has_its_own_count_and_excludes_legacy_cutoff(self):
        source = dict(active_final=43, confirmed_normal=43, confirmed_nonnormal=7,
                      forced_content=1, planned=50, unknown=0)
        rows = [{'delivery': 'collected-final'}, {'delivery': 'normal-final'},
                {'delivery': 'collection-failure'}]
        chosen = selected_delivery(source, rows)
        self.assertEqual((chosen['active_final'], chosen['collected_final'], chosen['planned']), (44, 1, 50))
        self.assertEqual(chosen['delivered'], 45)
        self.assertEqual(chosen['forced_content'], 1)
        self.assertNotIn('collected_final', source)

    def test_collection_expiry_cannot_receive_any_mathematical_credit(self):
        row = dict(case_id='proof', group='written', delivery='collection-failure',
                   additional_effective_attempts=1,
                   old_scores=dict(capability=0, partial=0, strict=0),
                   new_scores=dict(capability=0.2, partial=0, strict=0))
        with self.assertRaisesRegex(ValueError, 'contradicts the collection outcome'):
            _check_replacements([row])
