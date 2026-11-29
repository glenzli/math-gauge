"""Pure synthetic clock, strict-score, evidence and no-policy-inference contracts."""
from copy import deepcopy
from fractions import Fraction
import unittest

from math_gauge import local_edition_execution as X
from math_gauge.scoring import score_local_open_proof_edition


def metric(value):
    return dict(lower=value,upper=value,exact=value,confirmed=value,complete=True,
        coverage=dict(planned=1,adjudicated=1,unknown=0))


def base(value=100):
    groups=('written','lean','research','independent_open_research')
    return dict(overall=metric(value),category_metrics={g:metric(value) for g in groups},
        category_contributions={g:metric(10 if g=='independent_open_research' else 30) for g in groups},
        ordinary_contribution=metric(150/7),common_written=metric(value),rank_eligible=True)


class LocalEditionExecutionTests(unittest.TestCase):
    def score(self,states,mode='strict',value=100):
        return score_local_open_proof_edition(base(value),mode=mode,open_states=states,policy=X.POLICY)

    def test_five_fixed_two_point_strict_tasks(self):
        no=self.score(['verified-incomplete']*5)
        self.assertEqual(no['overall']['exact'],90)
        for passed in range(6):
            row=self.score(['verified-complete-normal-final']*passed+['verified-incomplete']*(5-passed))
            self.assertEqual(row['overall']['exact'],90+2*passed)
            self.assertEqual(row['category_contributions']['open_problems']['exact'],2*passed)
        self.assertEqual(self.score(['verified-incomplete']*5,value=0)['overall']['exact'],0)

    def test_unknowns_never_renormalize_and_system_fault_is_not_zero(self):
        states=['verified-complete-normal-final','verified-incomplete','pending','unmeasured','system-fault']
        row=self.score(states)
        self.assertIsNone(row['overall']['exact'])
        self.assertEqual((row['overall']['lower'],row['overall']['upper']),(92,98))
        self.assertEqual(row['category_metrics']['open_problems']['coverage']['adjudicated'],2)
        self.assertEqual(self.score(['system-fault']*5)['overall']['upper'],100)

    def test_mc_rmc_stay_policy_pending_even_after_strict_completion(self):
        for mode in ('partial','capability'):
            row=self.score(['verified-complete-normal-final']*5,mode)
            self.assertIsNone(row['overall']['exact'])
            self.assertEqual(row['overall']['policy_status'],'open-proof-policy-pending')
            self.assertEqual(row['category_metrics']['open_problems']['state'],'policy-pending')
            self.assertEqual(row['ordinary_contribution']['exact'],float(Fraction(str(150/7))*Fraction(9,10)))

    def test_unconfirmed_weight_or_missing_slot_rejected(self):
        with self.assertRaises(ValueError):self.score(['unmeasured']*4)
        policy=deepcopy(X.POLICY);policy['weights']['written']=28
        with self.assertRaises(ValueError):
            score_local_open_proof_edition(base(),mode='strict',open_states=['unmeasured']*5,policy=policy)

    def test_only_explicit_rate_wait_is_subtracted(self):
        clock=X.ActiveClock(10)
        clock.event(20,dict(method='error',params=dict(willRetry=True,error=dict(codexErrorInfo='rateLimitExceeded'))))
        self.assertEqual(clock.elapsed(90),10)
        clock.event(100,dict(method='item/reasoning/summaryTextDelta',params={}))
        self.assertEqual(clock.elapsed(110),20)
        self.assertEqual(clock.report(110)['observed_retry_wait_seconds'],80)
        self.assertIsNone(clock.report(110)['native_generation_seconds'])
        clock.event(115,dict(method='error',params=dict(willRetry=True,error=dict(codexErrorInfo='other'))))
        self.assertTrue(clock.report(120)['unclassified_retry_observed'])

    def test_official_sol_catalog_no_substitution_and_efforts_preserved(self):
        catalog=[dict(model='gpt-6.2-sol',supportedReasoningEfforts=[dict(reasoningEffort=e) for e in ('low','max','xhigh')]),
            dict(model='gpt-6.1-terra',supportedReasoningEfforts=[dict(reasoningEffort='max')])]
        rows=X.sol_cohort(catalog)
        self.assertEqual([r['effort'] for r in rows],['max','xhigh','low'])
        self.assertTrue(all(r['model']=='gpt-6.2-sol' for r in rows))

    def review(self):
        return dict(status='reviewed',complete=False,strict_checks=dict(covers_original=True,
            legal_objects_scope=True,all_dependencies=False,exact_argument=False),progress=1,
            criterion_scores=[dict(id='synthetic',points=30)],evidence_quotes=['Synthetic verified lemma.'],
            findings=[],baseline_comparison='Synthetic original baseline comparison.',
            scope_and_obstacles='Synthetic missing general argument.',delivery=dict(on_time_normal=True,evidence_boundary=True,handoff=True))

    def test_progress_and_honest_delivery_cannot_buy_core_completion(self):
        case=dict(id='SYNTHETIC',kind='open-problem',criteria=[])
        review=self.review();review['progress']=3
        seal=dict(outcome='normal-final',on_time_normal_final=True)
        result=X.validate_review(case,seal,review,'Synthetic verified lemma. Honest unresolved scope.')
        self.assertEqual(result['strict_state'],'verified-incomplete')
        self.assertEqual(result['attack']['progress'],3)
        bad=deepcopy(review);bad.update(complete=True)
        with self.assertRaises(ValueError):X.validate_review(case,seal,bad,'Synthetic verified lemma.')
        bad=deepcopy(review);bad['evidence_quotes']=['Invented quote']
        with self.assertRaises(ValueError):X.validate_review(case,seal,bad,'Synthetic verified lemma.')

    def test_ordinary_math_uses_retained_credit_and_pending_deduction_bounds(self):
        case=dict(id='SYNTHETIC',kind='ordinary',criteria=[dict(id='synthetic',points=100)])
        seal=dict(outcome='normal-final',on_time_normal_final=True)
        review=self.review();row=X.validate_review(case,seal,review,'Synthetic verified lemma.')
        self.assertEqual(row['ordinary_modes']['capability']['exact'],.3)
        self.assertEqual(row['ordinary_modes']['strict']['exact'],0)
        review['status']='pending';row=X.validate_review(case,seal,review,'Synthetic verified lemma.')
        self.assertIsNone(row['ordinary_modes']['partial']['exact'])
        self.assertEqual(row['ordinary_modes']['partial']['lower'],-.2)


if __name__=='__main__':unittest.main()
