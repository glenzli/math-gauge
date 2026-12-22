from copy import deepcopy
import json
from pathlib import Path
import unittest

from math_gauge.scoring import (score_first_submission, score_fixed_route_similarity,
                                score_retested_local_proofs, score_reweighted_supporting_research,
                                score_written_retest_pending_revision)
from scripts.project_retest_edition import (CONFIG, _check_replacements, add_model_profile_stylesheet,
                                           attach_unsubmitted_reasons, bind_inherited_research_rows,
                                           edition_page_files, read, selected_delivery)
from scripts.project_v141_research_weights import refresh_detail_resources, refresh_resource_components
from scripts.results_reasoning_comparison import (project_output_cap_adjustment, project_reasoning_comparison,
                                                  project_repeated_cap_collections,
                                                  reweight_reasoning_comparison)
from scripts.results_retry_resources import project_retry_resources


class RetestEditionTests(unittest.TestCase):
    def test_inherited_research_rows_require_the_selected_three_scores(self):
        def report(value):
            return {'metrics': {'independent_open_research': {'exact': value}}}

        model = {'id': 'example', 'retry': {'combined': report(50)},
                 'strict': {'nonlogical_retry_3': report(0)},
                 'capability': {'nonlogical_retry_3': report(70)}}
        row = {'id': 'example', 'score_modes': {
            label: {'item': {'exact': value}} for label, value in [('SMC', 0), ('RMC', 50), ('MC', 70)]}}
        data = {'models': [model], 'local_research_score_rows': [row]}
        mismatched = deepcopy(data)
        mismatched['local_research_score_rows'][0]['score_modes']['SMC']['item']['exact'] = 10
        with self.assertRaisesRegex(ValueError, 'differs from the selected score'):
            bind_inherited_research_rows(mismatched)
        bind_inherited_research_rows(data)
        self.assertEqual((row['edition'], row['source_edition']), ('1.4.1', '1.4.0'))
        self.assertEqual(row['score_modes']['SMC']['item']['exact'], 0)

    def test_detail_resources_use_adjusted_adopted_usage_and_partial_clock(self):
        model = {'id': 'example'}
        base = {'total_usd': 12, 'known_usd': 12, 'status': 'observed', 'coverage': {'complete': 4, 'planned': 4}}
        revised = {'total_usd': 9, 'known_usd': 8, 'status': 'estimated'}
        clock = {'mean_seconds': 62, 'complete_mean_seconds': None, 'planned': 2, 'timed': 2}
        overlay = {'total': {'cost': revised, 'usage': {'display_recorded_total': True}, 'timing': clock}}
        cost = {'models': [dict(base, model_id='example')],
                'retry_resources': {'models': {'example': {'adopted': overlay}}},
                'token_reference': {'models': {}}}
        timing = {'models': [{'id': 'example', 'summaries': {'total': clock}}]}
        detail = {'cost': {'usd': 12}, 'timing': [{'scope': 'total', 'seconds': 60}]}
        refresh_detail_resources(detail, model, cost, timing)
        self.assertEqual((detail['cost']['usd'], detail['cost']['known_usd']), (9, 8))
        self.assertTrue(detail['cost']['display_recorded_total'])
        self.assertEqual(detail['timing'][0]['seconds'], 62)
        self.assertFalse(detail['timing'][0]['complete'])

    def test_resource_breakdown_uses_the_selected_uniform_tariff(self):
        usage = {'uncached_input_tokens': 1_000_000, 'cached_input_tokens': 1_000_000,
                 'cache_write_input_tokens': 0, 'output_tokens': 1_000_000, 'total_tokens': 3_000_000}
        base = {'label': 'Example · Standard base', 'rates': {
            'uncached_input_tokens': 5, 'cached_input_tokens': .5, 'cache_write_input_tokens': None,
            'output_tokens': 30}}
        alternate = {'label': 'Example · long-context', 'rates': dict(base['rates'], output_tokens=45)}
        card = {'tariffs': [base, alternate], 'cost_components': {}, 'same_mix_usd_per_million': None}
        charge = {'status': 'observed', 'total_usd': 35.5, 'known_usd': 35.5}
        cost = {'models': [dict(charge, model_id='example',
                                api_reference={'calculation': 'uniform-standard-base-token-rates'})],
                'token_reference': {'models': {'example': {'total': usage}}},
                'resource_comparison': {'models': {'example': card}, 'reference_mix': {'tokens': usage}}}
        refresh_resource_components(cost)
        self.assertEqual(card['tariffs'], [base])
        self.assertAlmostEqual(sum(card['cost_components']['total'].values()), 35.5)
        self.assertAlmostEqual(card['same_mix_usd_per_million'], 35.5 / 3)

    def test_research_reweight_keeps_unknowns_and_signed_credit(self):
        weights = {'written': 30, 'lean': 25, 'research': 25,
                   'independent_open_research': 10, 'open_problems': 10}
        research = {'background-check': 7.5, 'manuscript-completion': 7.5, 'theorem-extension': 10}

        def points(known, *, lower=None, upper=None, pending=False):
            return dict(exact=None if pending else known, confirmed=known,
                        lower=known if lower is None else lower, upper=known if upper is None else upper)

        report = {'metrics': {'earned': points(0), 'overall': points(0), 'research': points(0)},
                  'contributions': {key: points(5) for key in weights} | {
                      'background-check': points(5),
                      'manuscript-completion': points(2, lower=1, upper=4, pending=True),
                      'theorem-extension': points(-1),
                  }, 'retained_judgments': {'revision_weight': 0.2}}
        original = deepcopy(report)
        after = score_reweighted_supporting_research(report, source_weights=dict.fromkeys(research, '25/3'),
            target_weights=research, group_weights=weights)
        self.assertEqual(report, original)
        self.assertEqual(after['retained_judgments'], original['retained_judgments'])
        self.assertEqual(after['contributions']['theorem-extension']['exact'], -1.2)
        self.assertEqual(after['metrics']['overall'], dict(exact=None, confirmed=25.1, lower=24.2, upper=26.9))
        self.assertEqual(after['metrics']['research']['confirmed'], 20.4)
        self.assertEqual(after, score_reweighted_supporting_research(after, source_weights=research,
            target_weights=research, group_weights=weights))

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

    def test_model_detail_without_historical_edition_uses_registered_render_identity(self):
        page = 'models/example/index.html'
        envelope = {'schema': 'math-gauge.edition-page-data/v1', 'page': page, 'edition': '1.4.1',
                    'data': {'benchmark_version': '1.4.1', 'ui_base_edition': '1.4.0',
                             'model_detail': {'scores': {'strict': {'value': 52}}}}, 'supplemental': {}}
        original = deepcopy(envelope)
        registration = {'key': 'a' * 64, 'payload': '../../assets/data/old.js'}
        for editions in ({'1.4.1': registration}, {'1.4.0': registration, '1.4.1': registration}):
            with self.subTest(editions=tuple(editions)):
                config = {'page': page, 'latest': '1.4.1', 'versions': editions, 'scripts': []}
                document = '<script type="application/json" id="edition-config">' + json.dumps(config) + '</script>'
                files = edition_page_files(page, envelope, document)
                next_config = json.loads(CONFIG.search(files[page])[2])
                projected = json.loads(files['data/editions/1.4.1/models/example/index.json'])
                expected = '1.4.0' if '1.4.0' in editions else '1.4.1'
                self.assertEqual(projected['data']['ui_base_edition'], expected)
                self.assertIn(expected, next_config['versions'])
                self.assertEqual(projected['data']['model_detail'], original['data']['model_detail'])
                self.assertEqual(envelope, original)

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

    def test_thinking_index_reconciles_collection_before_effort_normalization(self):
        edition = '1.4.1'
        categories = ('written', 'lean', 'research')
        metrics = {name: {'exact': 60} for name in categories}
        models = [dict(id=mid, retry={'combined': {'metrics': metrics}},
                       strict={'nonlogical_retry_3': {'metrics': metrics}}) for mid in ('a', 'b')]
        time = dict(benchmark_version=edition, sample_counts=dict(directed=2, open_proofs=5),
                    models=[dict(id=mid, summaries={'directed': dict(planned=2, complete_mean_seconds=90)})
                            for mid in ('a', 'b')])
        usage = dict(edition=edition, models={mid: {'directed': dict(total_tokens=1000, complete=True)}
                                             for mid in ('a', 'b')})
        home = dict(edition=edition, data=dict(benchmark_version=edition, models=models,
                   active_score={'active_weights': dict.fromkeys((*categories, 'open_problems'), 25)}),
                   supplemental={'timing-reference-data': time, 'cost-reference-data': {'token_reference': usage}})
        proof = dict(edition=edition, case_id='solved', models={
            mid: dict(seconds=120, total_tokens=200, rmc=100, smc=100, usage_complete=True) for mid in ('a', 'b')})
        open_cap = dict(model_id='a', case_id='solved', scope='open', limit_tokens=100,
                        elapsed_seconds=20, selected_attempt=False)
        inputs = dict(home=home, confirmed_caps=[open_cap, dict(open_cap, selected_attempt=True)],
                      solved_open_proof=proof)
        base = project_reasoning_comparison(**inputs)
        result = project_reasoning_comparison(**inputs, collection_adjustments={
            'a': dict(sample_seconds_delta=30, total_tokens_delta=-300)})
        self.assertEqual(result['sample'], base['sample'])
        self.assertEqual(result['models']['a']['output_credit'], base['models']['a']['output_credit'])
        self.assertEqual(result['models']['a']['mean_seconds'], 110)
        self.assertEqual(result['models']['a']['total_tokens'], 900)
        self.assertEqual(result['reference'], dict(mean_seconds=105, total_tokens=1050))
        self.assertEqual(usage['models']['a']['directed']['total_tokens'], 1000)

        inclusive = project_reasoning_comparison(**inputs, retry_adjustments={
            'a': dict(sample_seconds_delta=90, total_tokens_delta=300,
                      timing_complete=True, usage_complete=False)})
        self.assertEqual(inclusive['sample'], base['sample'])
        self.assertEqual(inclusive['models']['a']['output_credit'], base['models']['a']['output_credit'])
        self.assertEqual(inclusive['models']['a']['mean_seconds'], 130)
        self.assertEqual(inclusive['models']['a']['total_tokens'], 1500)
        self.assertEqual(inclusive['reference'], dict(mean_seconds=100, total_tokens=1200))
        self.assertEqual(len(base['confirmed_output_caps']), 2)
        self.assertEqual(len(inclusive['confirmed_output_caps']), 1)
        self.assertTrue(inclusive['confirmed_output_caps'][0]['selected_attempt'])

    def test_repeated_cap_diagnostic_distinguishes_zero_from_missing_evidence(self):
        comparison = {
            'sample': {'directed_timing_items': 2, 'solved_open_proofs': 1},
            'models': {mid: {'index': index} for mid, index in [('known', 30), ('zero', 20), ('missing', 10)]},
        }
        result = project_repeated_cap_collections(comparison, {
            'known': {'directed-a': True, 'directed-b': False, 'open': None},
            'zero': {'directed-a': False, 'directed-b': None, 'open': None},
            'missing': dict.fromkeys(('directed-a', 'directed-b', 'open')),
        })
        self.assertEqual(result['repeated_cap_collections'], {
            'known': {'affected': 1, 'verified': 2}, 'zero': {'affected': 0, 'verified': 1},
        })
        self.assertEqual(result['models'], comparison['models'])
        with self.assertRaises(ValueError):
            project_repeated_cap_collections(comparison, {'known': {'directed-a': True}})

    def test_thinking_index_weights_time_and_confirmed_non_submissions(self):
        row = dict(mean_seconds=60, total_tokens=1000, usage_complete=True, rmc=60, smc=60)
        comparison = dict(schema='math-gauge.reasoning-comparison/v4', edition='1.4.1',
                          reference=dict(mean_seconds=60, total_tokens=1000), models={
                              'fast': dict(row, mean_seconds=30, total_tokens=4000),
                              'slow': dict(row),
                              'missing': dict(row),
                              'unknown': dict(row),
                          })
        before = deepcopy(comparison)
        models = [
            dict(id='fast', answer_delivery=dict(planned=50, confirmed_nonnormal=0, collected_final=0)),
            dict(id='slow', answer_delivery=dict(planned=50, confirmed_nonnormal=3, collected_final=3)),
            dict(id='missing', answer_delivery=dict(planned=50, confirmed_nonnormal=11, collected_final=3)),
            dict(id='unknown'),
        ]
        revised = reweight_reasoning_comparison(comparison, models)
        rows = revised['models']
        self.assertLess(rows['fast']['index'], rows['slow']['index'])
        self.assertAlmostEqual(rows['fast']['index'], 40 * (1 / 2) ** (4 / 5) * 4 ** (1 / 5))
        self.assertEqual(rows['slow']['index'], rows['unknown']['index'])
        self.assertEqual(rows['missing']['delivery'], dict(planned=50, unsubmitted=8, multiplier=1.16))
        self.assertAlmostEqual(rows['missing']['index'], rows['slow']['index'] * 1.16)
        self.assertEqual(revised['reference'], comparison['reference'])
        self.assertEqual(comparison, before)
        self.assertEqual(reweight_reasoning_comparison(revised, models), revised)

    def test_output_cap_adjustment_uses_attributed_tokens_and_does_not_compound(self):
        comparison = {
            'sample': {'directed_timing_items': 3, 'solved_open_proofs': 1},
            'models': {'partial': {'index': 80, 'total_tokens': 1000}, 'unknown': {'index': 90}},
        }
        outcomes = {
            'partial': {'a': True, 'b': None, 'c': None, 'open': None},
        }
        single = {'slot': 'a', 'attempt': 1, 'tokens': 100, 'repeated': False, 'stopped': False}
        usage = {'partial': [single]}
        result = project_output_cap_adjustment(comparison, outcomes, attempt_usage=usage)
        self.assertEqual(result['models']['partial']['output_cap_counts'], {
            'affected': 1, 'verified': 1, 'sample_size': 4, 'extra_tokens': 15,
        })
        self.assertAlmostEqual(result['models']['partial']['index'], 80 * 1.015 ** (1 / 3))
        self.assertEqual(result['models']['partial']['total_tokens'], 1000)
        self.assertEqual(result['models']['unknown'], comparison['models']['unknown'])
        self.assertEqual(project_output_cap_adjustment(result, outcomes, attempt_usage=usage), result)
        weighted = dict(comparison, effort_weights={'time': 4, 'tokens': 1})
        result_v5 = project_output_cap_adjustment(weighted, outcomes, attempt_usage=usage)
        self.assertAlmostEqual(result_v5['models']['partial']['index'], 80 * 1.015 ** (1 / 5))
        stopped = {'partial': {'a': True, 'b': None, 'c': None, 'open': None}}
        repeated = project_output_cap_adjustment(result, outcomes, repeated_outcomes=stopped,
            attempt_usage={'partial': [dict(single, repeated=True)]})
        self.assertAlmostEqual(repeated['models']['partial']['index'], 80 * 1.03 ** (1 / 3))
        both = project_output_cap_adjustment(result, outcomes, repeated_outcomes=stopped, stopped_outcomes=stopped,
            attempt_usage={'partial': [dict(single, repeated=True, stopped=True)]})
        self.assertAlmostEqual(both['models']['partial']['index'], 80 * 1.06 ** (1 / 3))
        with self.assertRaises(ValueError):
            project_output_cap_adjustment(comparison, outcomes, stopped_outcomes={
                'partial': {'a': None, 'b': True, 'c': None, 'open': None},
            })

    def test_retry_resources_bound_directed_history_and_keep_open_collection(self):
        def usage(count):
            return dict(uncached_input_tokens=count, cached_input_tokens=0, cache_write_input_tokens=0,
                        output_tokens=0, total_tokens=count, complete=True)

        scopes = ('total', 'directed', 'open')
        cash = dict(total_usd=10, known_usd=10, status='observed')
        clocks = dict(planned=2, timed=2, mean_seconds=100, complete_mean_seconds=100)
        cost = dict(benchmark_version='1.4.1', models=[dict(cash, model_id='a',
                    cost_breakdown={'directed': cash, 'open': cash})],
                    token_reference={'models': {'a': dict.fromkeys(scopes, usage(1000))}},
                    resource_comparison={'models': {}})
        time = dict(benchmark_version='1.4.1', models=[dict(id='a', summaries=dict.fromkeys(scopes, clocks))])
        older = dict(seconds=60, usd=2, known_usd=2, usage=usage(200), usage_complete=True, components=None)
        previous = dict(older, seconds=40, usd=1, known_usd=1, usage=usage(100),
                        usage_complete=False, usage_tail_only=True)
        collected = dict(older, seconds=20, usd=0.5, known_usd=0.5, usage=usage(50))
        unknown = dict(older, seconds=None, usd=None, known_usd=0, usage=None, usage_complete=False)
        open_previous = dict(older, seconds=90, usd=3, known_usd=3, usage=usage(300), usage_complete=False)
        entries = [
            dict(model_id='a', case_id='private-proof', scope='directed', timed=True,
                 previous=previous, already_in_bill=[older, previous], adopted_corrections=[collected]),
            dict(model_id='a', case_id='private-open', scope='open', timed=True,
                 previous=open_previous, already_in_bill=[open_previous], adopted_corrections=[collected]),
            dict(model_id='a', case_id='private-other', scope='directed', timed=True,
                 previous=unknown, already_in_bill=[], adopted_corrections=[]),
        ]
        baseline = deepcopy((cost, time))
        projection = project_retry_resources(cost, time, entries)
        modes = projection['models']['a']
        adopted = modes['adopted']['total']
        inclusive = modes['with_retries']['total']
        self.assertEqual(projection['attempt_limits'], {'directed': 2, 'open': 1})
        self.assertEqual((adopted['cost']['total_usd'], adopted['usage']['total_tokens']), (5, 500))
        self.assertEqual((inclusive['cost']['total_usd'], inclusive['usage']['total_tokens']), (6, 600))
        self.assertEqual(adopted['timing']['complete_mean_seconds'], 120)
        self.assertEqual(inclusive['timing']['mean_seconds'], 140)
        self.assertEqual(inclusive['timing']['planned'], 2)
        self.assertIsNone(inclusive['timing']['complete_mean_seconds'])
        self.assertEqual(inclusive['cost']['status'], 'estimated')
        self.assertFalse(inclusive['usage']['complete'])
        self.assertEqual(modes['adopted']['open'], modes['with_retries']['open'])
        self.assertEqual(modes['with_retries']['open']['usage']['total_tokens'], 750)
        self.assertEqual(modes['with_retries']['open']['timing']['complete_mean_seconds'], 110)
        recorded = project_retry_resources(cost, time, entries[:2])['models']['a']['with_retries']['total']['usage']
        self.assertFalse(recorded['complete'])
        self.assertTrue(recorded['display_recorded_total'])
        self.assertNotIn('private-', str(projection))
        self.assertEqual((cost, time), baseline)
