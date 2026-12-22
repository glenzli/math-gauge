from copy import deepcopy
from fractions import Fraction
import unittest

from scripts.project_v141_minimax import (FAMILIES, MODEL_ID, MODE_LABEL, build_reports,
                                           neutral_review_summary)


class MiniMaxNeutralProjectionTests(unittest.TestCase):
    def fixture(self):
        labels = tuple(MODE_LABEL.values())
        first = {'model_id': MODEL_ID, 'edition': '1.4.1', 'slots': [],
                 'neutral': {'selected': []},
                 'weights_exact': dict.fromkeys(('background-check', 'manuscript-completion',
                                                 'theorem-extension'), '25/3'),
                 'subcategory_exact_points': {key: dict.fromkeys(labels, Fraction()) for key in FAMILIES}}
        neutral = {'model_id': MODEL_ID, 'edition': '1.4.1', 'selected_view': 'accepted_fault_recovery',
                   'first_answer_weight': '4/5', 'neutral_answer_weight': '1/5', 'slots': []}
        changes = {label: Fraction() for label in labels}
        samples = (
            ('background-check', '25/12', 'formal_in_first_window', (100, 95, 100), (100, '99.9999999999', 100)),
            ('theorem-extension', '25/18', 'formal_in_first_window', (0, 0, 0), (100, 100, 100)),
            ('manuscript-completion', '5/3', 'collection_after_first_window', (100, 80, 0), (0, 0, 0)),
            ('theorem-extension', '25/18', 'accepted_fault_recovery', (100, 90, 0), (100, 95, 0)),
        )
        for index, (leaf, weight, state, before, after) in enumerate(samples):
            case_id = f'fixture-{index}'
            slot_id = case_id + ':A1'
            parent = f'parent-{index}'
            first['neutral']['selected'].append(slot_id)
            first['slots'].append(dict(slot_id=slot_id, final_sha256=parent,
                                       exact_math_percent=dict(zip(labels, map(str, before), strict=True))))
            base, credited, blended, delta = {}, {}, {}, {}
            for label, original, continuation in zip(labels, before, after, strict=True):
                original, continuation = Fraction(original), Fraction(continuation)
                base[label] = {'exact': str(original)}
                # The full-rate gate must use the exact value even if a display rounds it to 100.
                credited[label] = {'exact': str(continuation), 'points': round(float(continuation), 2)}
                value = Fraction(4, 5) * original + Fraction(1, 5) * continuation
                difference = Fraction(weight) * (value - original) / 100
                blended[label] = {'exact': str(value)}
                delta[label] = {'exact': str(difference)}
                first['subcategory_exact_points'][leaf][label] += Fraction(weight) * original / 100
                changes[label] += difference
            neutral['slots'].append(dict(case_id=case_id, subcategory=leaf, task_weight=weight,
                window_state=state, parent_final_sha256=parent, first_answer_math_percent=base,
                credit={'accepted_fault_recovery': dict(credited_revision_percent=credited,
                    blended_task_percent=blended, delta_benchmark_points=delta)}))
        total = {label: sum(leaf[label] for leaf in first['subcategory_exact_points'].values()) for label in labels}
        first['first_round_math_exact_points'] = {label: str(value) for label, value in total.items()}
        neutral['first_round_observed'] = {label: {'exact': str(value)} for label, value in total.items()}
        neutral['scored_delivered_neutral_count'] = len(samples)
        neutral['scores'] = {'accepted_fault_recovery': {'scores': {
            label: {'exact': str(value + changes[label])} for label, value in total.items()}}}
        active = {'active_capacity': 100}
        weights = {'category_points': {'written': 30, 'lean': 25, 'research': 25,
                    'independent_open_research': 10, 'open_problems': 10},
                   'supporting_research_points': {'background-check': 7.5,
                    'manuscript-completion': 7.5, 'theorem-extension': 10}}
        return first, neutral, active, weights

    def test_selected_return_counts_failures_and_reweights_signed_delta(self):
        first, neutral, active, weights = self.fixture()
        reports = build_reports(first, neutral, active, weights, 5)
        original = deepcopy((first, neutral, reports))
        completion, delta, before = neutral_review_summary(first, neutral, active, weights, 5, reports)
        self.assertEqual((completion['selected'], completion['reviewed'], completion['delivery_failed']), (4, 3, 1))
        self.assertEqual(completion['accepted_fault_recoveries'], 1)
        self.assertEqual(completion['full_count']['exact'], 1)
        self.assertEqual(completion['full_rate']['exact'], .25)
        self.assertAlmostEqual(before['strict'], 1.875)
        self.assertAlmostEqual(delta['strict'], 1 / 3)
        self.assertAlmostEqual(delta['capability'], 1 / 3 - .30)
        self.assertAlmostEqual(delta['partial'], .01875 + 1 / 3 - .24 + 1 / 60)
        self.assertEqual((first, neutral, reports), original)

    def test_a_different_parent_cannot_supply_revision_summary(self):
        first, neutral, active, weights = self.fixture()
        reports = build_reports(first, neutral, active, weights, 5)
        neutral['slots'][0]['parent_final_sha256'] = 'another-parent'
        with self.assertRaisesRegex(ValueError, 'another parent final'):
            neutral_review_summary(first, neutral, active, weights, 5, reports)
