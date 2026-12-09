#!/usr/bin/env python3
"""Project reviewed MiniMax M4 Max evidence into the existing 1.4.1 preview."""

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from datetime import datetime
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
from statistics import mean, median
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from math_gauge.scoring import (_assessment_metric, score_first_submission,
                                score_reweighted_supporting_research)
from scripts import project_retest_edition as edition
from scripts.project_v141_research_weights import (HOME, MANIFEST, VERSION, json_asset, refresh_cost_scores,
                                                   refresh_detail)
from scripts.render_results_site import grouped_bars, render_content_rates, render_gap_chart
from scripts.results_publication import digest
from scripts.results_rankings import set_model_display_order

MODEL_ID = 'minimax-m4-max'
LABEL = 'MiniMax M4 (max)'
LOGO = {'label': 'MiniMax', 'data_url': 'assets/logos/minimax.png'}
THEME = {'color': '#e2167e', 'ink': '#a5195b', 'tint': '#fceaf1'}
PRICES = 'https://platform.minimax.io/docs/pricing/overview'
PRICE_KEYS = dict(input_tokens='uncached_input_tokens', cache_read_input_tokens='cached_input_tokens',
                  cache_creation_input_tokens='cache_write_input_tokens', output_tokens='output_tokens')
PAYMENT_RATES = dict(uncached_input_tokens=0.8, cached_input_tokens=0.05,
                     cache_write_input_tokens=None, output_tokens=3.1)
GROUP_CHILDREN = {
    'written': ('written-argument', 'argument-review'),
    'lean': ('lean-audit', 'lean-formalization', 'lean-selfcheck'),
    'research': ('background-check', 'manuscript-completion', 'theorem-extension'),
    'independent_open_research': ('independent_open_research',),
    'open_problems': ('open_problems',),
}
FAMILIES = dict(zip((key for group in GROUP_CHILDREN.values() for key in group),
                    (12, 4, 2, 2, 1, 4, 5, 6, 1, 5), strict=True))
MODE_LABEL = dict(capability='MC', partial='RMC', strict='SMC')
SHORT_AND_LONG = ('MG-LP001', 'MG-LP002', 'MG-OP001', 'MG-OP002', 'MG-OP004')
OPEN_PROOFS = ('MG-OP003', 'MG-OP005', 'MG-OP006', 'MG-OP007', 'MG-OP008')
NEUTRAL_VIEW = 'original_timing_windows'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def metric(points, *, ceiling=100, planned=1, allow_negative=False):
    if points is None:
        floor = -ceiling if allow_negative else 0
        score = _assessment_metric((Fraction(floor, 100), Fraction(ceiling, 100), None),
            unit='fixed benchmark capacity', planned=planned, adjudicated=0)
        score['confirmed'] = 0
    else:
        score = _assessment_metric((points / 100,) * 3, unit='fixed benchmark capacity',
            planned=planned, adjudicated=planned)
        score['confirmed'] = float(points)
    return score


def build_reports(first, neutral, active_score, weights, replacement_count):
    old_research = {key: first['weights_exact'][key] for key in GROUP_CHILDREN['research']}
    view = neutral.get('selected_view', NEUTRAL_VIEW)
    reports = {}
    for mode, label in MODE_LABEL.items():
        leaves = {key: Fraction(row[label]) for key, row in first['subcategory_exact_points'].items()}
        for row in neutral['slots']:
            leaves[row['subcategory']] += Fraction(row['credit'][view]['delta_benchmark_points'][label]['exact'])
        group_points = {key: sum(leaves[child] for child in children) for key, children in GROUP_CHILDREN.items()}
        total = max(Fraction(), sum(group_points.values()))
        check(total == Fraction(neutral['scores'][view]['scores'][label]['exact']),
              'The original neutral-cell sum differs from its reviewed total')
        leaf_metrics = {key: metric(value, planned=FAMILIES[key]) for key, value in leaves.items()}
        # Research leaves retain exact source-bound point values through the policy change.
        for key in GROUP_CHILDREN['research']:
            leaf_metrics[key].update(dict.fromkeys(('lower', 'upper', 'exact', 'confirmed'), float(leaves[key])))
        category_metrics = {key: metric(value * 100 / weights['category_points'][key], planned=FAMILIES.get(key, 1))
                            for key, value in group_points.items()}
        category_metrics.update({key: dict(metric(total, planned=5), active_capacity=active_score['active_capacity'])
                                 for key in ('overall', 'earned')})
        contributions = {key: metric(value, planned=FAMILIES.get(key, 1)) for key, value in group_points.items()}
        report = dict(active_score=deepcopy(active_score), base_edition=edition.EDITION,
            contributions={**leaf_metrics, **contributions},
            metrics=category_metrics, score_construct='retained-exam-and-neutral-review',
            replacement_coverage=dict(planned=replacement_count, adjudicated=replacement_count, unknown=0),
            display_exact_only=True)
        reports[mode] = score_reweighted_supporting_research(report, source_weights=old_research,
            target_weights=weights['supporting_research_points'], group_weights=weights['category_points'])
    return reports


def unavailable_first_attempt(report, mode, weights):
    """The archive reviewed selected answers, so other first attempts remain unevaluated."""
    result = deepcopy(report)
    capacities = {**{key: Fraction(value) for key, value in weights['category_points'].items()},
                  **{key: Fraction(value) for key, value in weights['leaf_points'].items()}}
    result['metrics'] = {key: metric(None, planned=metric_data['coverage']['planned'],
                                     allow_negative=mode == 'partial' and key not in ('earned', 'overall'))
                         for key, metric_data in report['metrics'].items()}
    for key in ('overall', 'earned'):
        result['metrics'][key]['active_capacity'] = report['metrics'][key]['active_capacity']
    replacements = report['replacement_coverage']['planned']
    result['replacement_coverage'] = dict(planned=replacements, adjudicated=0, unknown=replacements)
    result['contributions'] = {key: metric(None, ceiling=capacities[key], planned=FAMILIES.get(key, 1),
                                            allow_negative=mode == 'partial')
                               for key in report['contributions']}
    result['display_exact_only'] = False
    return result


def cost_values(resource, coverage):
    usage = {out: resource[key] for key, out in PRICE_KEYS.items()}
    usage.update(reasoning_output_tokens=None, total_tokens=resource['total_tokens'],
                 complete=resource['requests_unresolved'] == 0)
    check(sum(usage[key] for key in PRICE_KEYS.values()) == usage['total_tokens'], 'Usage totals differ')
    payments = {key: float(Decimal(str(rate or 0)) * usage[key] / 1_000_000)
                for key, rate in PAYMENT_RATES.items()}
    check(abs(sum(payments.values()) - float(resource['usd'])) < 1e-9, 'Native usage and the reference cost disagree')
    dollar = float(resource['usd'])
    charge = dict(total_usd=dollar, known_usd=dollar, estimate_range_usd=None, coverage=coverage,
                  status='partial' if not usage['complete'] else 'observed', known_lower_bound=not usage['complete'])
    return charge, usage, payments


def sum_resources(base, extra):
    result = {key: base[key] + extra[key] for key in (*PRICE_KEYS, 'total_tokens', 'requests_unresolved')}
    result['usd'] = str(Decimal(base['usd']) + Decimal(extra['usd']))
    return result


def active_seconds(invocation):
    start = datetime.fromisoformat(invocation['dispatched_utc'])
    end = (invocation.get('first_final_utc') if invocation['native_stop_reason'] == 'end_turn'
           and invocation['status'] == 'ok' else None) or invocation['ended_utc']
    if end is None:
        return None
    finish = datetime.fromisoformat(end)
    if invocation['deadline_utc'] is not None:
        finish = min(finish, datetime.fromisoformat(invocation['deadline_utc']))
    return max(0, (finish - start).total_seconds())


def clocks(usage, revised, slots, timing, *, formal_timing=None):
    fixed = [f"{row['id']}:A1" for row in timing['cases']]
    directed = fixed + [f'{name}:A1' for name in SHORT_AND_LONG] + ['MG-C003:A1']
    opened = [f'{name}:A1' for name in OPEN_PROOFS] + ['MG-MT001:R1']
    check((len(directed), len(opened)) == (timing['sample_counts']['directed'], timing['sample_counts']['open']),
          'The matched 1.4.1 timing set changed')
    formal_timing = formal_timing or {}
    check(formal_timing.keys() <= set(directed), 'Recovered formal timings must belong to directed samples')
    notes = {row['case']: row['timing'] for row in revised['phases']}
    results, anchor = {}, None
    for view in ('adopted', 'with_retries'):
        elapsed = defaultdict(list)
        for request in usage['invocations']:
            if (request['disposition'] is None and request['counted_with_retries']
                    and (view == 'with_retries' or request['adopted_attempt'])):
                elapsed[request['case']].append(active_seconds(request))
        for sid, n in notes.items():
            if sid in directed:
                elapsed[sid].append(formal_timing.get(sid, n['recorded_formal_runner_elapsed_seconds']))
                elapsed[sid].append(n['recorded_collection_runner_elapsed_seconds'] or 0)

        def duration(sid):
            phases = elapsed[sid]
            return sum(phases) if phases and None not in phases else None

        def summarize(sample):
            recorded = [amount for sid in sample if (amount := duration(sid)) is not None]
            return dict(planned=len(sample), timed=len(recorded), mean_seconds=mean(recorded) if recorded else None,
                complete_mean_seconds=mean(recorded) if len(recorded) == len(sample) else None,
                collected_final=sum(slots[sid]['review_outcome'] == 'collected-final' for sid in sample),
                nondelivery=sum(slots[sid]['review_outcome'] == 'collection-failure' for sid in sample),
                delivery_unknown=0)
        results[view] = {'directed': summarize(directed), 'open': summarize(opened),
                         'total': summarize(directed + opened)}
        if view == 'adopted':
            anchor = duration('MG-C003:A1')
    return results, anchor


def read_neutral_formal_timing(directory, usage, usage_digest):
    raw = (directory / 'admission.json').read_bytes()
    record = json.loads(raw)
    check(record['schema'] == 'math-gauge.mm4-neutral-formal-timing/v1'
          and record['edition'] == edition.EDITION and record['model_id'] == MODEL_ID
          and record['neutral_usage_sha256'] == usage_digest
          and record['basis'] == 'verified_runner_timeout_at_recorded_deadline'
          and record['archive_sha256'] == digest((directory / 'timing-return.zip').read_bytes()),
          'The timing supplement does not bind the selected neutral usage and return archive')
    phases = {row['task_id']: row for row in usage['phases']}
    seconds = {}
    for row in record['samples']:
        phase = phases.get(row['task_id'])
        sid = row['case']
        check(phase is not None and phase['case'] == sid and sid not in seconds
              and phase['timing']['recorded_formal_runner_elapsed_seconds'] is None,
              'A timing supplement may only fill one missing formal clock per selected case')
        clock = row['clock']
        check(clock['status'] == 'timeout' and clock['native_stop_reason'] is None
              and datetime.fromisoformat(clock['ended_utc']) >= datetime.fromisoformat(clock['deadline_utc']),
              'The recovered clock requires an observed timeout at the recorded deadline')
        elapsed = active_seconds(clock)
        check(elapsed > 0, 'A recovered formal clock must have a positive elapsed interval')
        seconds[sid] = elapsed
    check(seconds, 'No formal clocks recovered from the timing supplement')
    return seconds, digest(raw)


def update_row(rows, key, entry):
    for index, row in enumerate(rows):
        if row[key] == entry[key]:
            rows[index] = entry
            return
    rows.append(entry)


def resource_projection(home, first_usage, neutral_usage, slots, scores, delivery, *, formal_timing=None):
    cost_panel = home['supplemental']['cost-reference-data']
    time_panel = home['supplemental']['timing-reference-data']
    time_variants, c003 = clocks(first_usage, neutral_usage, slots, time_panel, formal_timing=formal_timing)
    extra = neutral_usage['views']['returned_series']
    variants = {}
    for view in ('adopted', 'with_retries'):
        old = first_usage['views'][view]
        coverage = {}
        totals = {
            'total': neutral_usage['views']['combined_adopted' if view == 'adopted' else 'combined_with_retries'],
            'directed': sum_resources(first_usage['usage_breakdown'][view]['directed'], extra),
            'open': first_usage['usage_breakdown'][view]['open'],
        }
        for scope in ('directed', 'open'):
            group = first_usage['usage_breakdown'][view][scope]
            partial = len(group['cases_with_missing_usage'])
            additional_partial = len(extra['cases_with_missing_usage']) if scope == 'directed' else 0
            delivered = group['cases_covered'] + (10 if scope == 'directed' else 0)
            coverage[scope] = dict(planned=52 if scope == 'directed' else 8,
                complete=delivered - partial - additional_partial, partial=partial + additional_partial,
                missing=0, not_run=0 if scope == 'directed' else 2)
        coverage['total'] = {key: sum(c[key] for c in coverage.values()) for key in coverage['open']}
        variants[view] = {}
        for scope, resource in totals.items():
            charge, usage, components = cost_values(resource, coverage[scope])
            variants[view][scope] = dict(cost=charge, usage=usage, timing=time_variants[view][scope],
                                          cost_components=components)
        check(totals['total']['total_tokens'] == totals['directed']['total_tokens'] + totals['open']['total_tokens'],
              'Directed and open usage do not account for all adopted requests')
        check(old['total_tokens'] + extra['total_tokens'] == totals['total']['total_tokens'],
              'The revised total does not match the source-bound billing ledger')

    chosen = variants['adopted']
    cost_row = dict(model_id=MODEL_ID, label=LABEL, logo=LOGO, theme=THEME, **chosen['total']['cost'],
        presentation_eligibility=dict(ranked=True, status='listed'), record_id='20261206',
        pricing_basis='standard_api_reference',
        answer_delivery=dict(active_final=delivery['active_final'], planned=delivery['planned'],
                             complete=delivery['active_final'] == delivery['planned']),
        seconds=chosen['total']['timing']['complete_mean_seconds'],
        cost_breakdown={scope: chosen[scope]['cost'] for scope in ('directed', 'open')},
        time_breakdown={scope: {'seconds': chosen[scope]['timing']['complete_mean_seconds']}
                        for scope in ('directed', 'open')})
    update_row(cost_panel['models'], 'model_id', cost_row)
    cost_panel['retry_resources']['models'][MODEL_ID] = variants
    token = cost_panel['token_reference']
    token['models'][MODEL_ID] = {scope: value['usage'] for scope, value in chosen.items()}
    token['notes'][MODEL_ID] = {
        'marker': '⁶', 'zh': 'MiniMax 部分请求缺用量回执，金额按已记录用量折算。',
        'en': 'Some MiniMax requests lack usage receipts. Reference costs use recorded usage.',
    }
    update_row(cost_panel['prices'], 'id', dict(id='minimax-m4-standard', label='MiniMax M4 · Standard', source_url=PRICES))
    comparisons = cost_panel['resource_comparison']
    mix = comparisons['reference_mix']['tokens']
    mix_price = sum(mix[key] * (rate or 0) for key, rate in PAYMENT_RATES.items()) / mix['total_tokens']
    per_case = first_usage['views']['adopted']['known_usage_by_case']
    gaps = set(first_usage['views']['adopted']['cases_with_missing_usage'])

    def matched(ids):
        selected = [f'{cid}:A1' for cid in ids]
        measured = [per_case[sid]['output_tokens'] for sid in selected if sid in per_case and sid not in gaps]
        return dict(planned=len(selected), judged=len(selected), measured=len(measured),
            incomplete_usage=len(selected)-len(measured), median_output=median(measured) if measured else None,
            passed=sum(Fraction(scores[sid]['exact_math_percent']['SMC']) == 100 for sid in selected))
    comparisons['models'][MODEL_ID] = dict(cost_components={scope: point['cost_components'] for scope, point in chosen.items()},
        matched_proofs={'directed': matched(SHORT_AND_LONG[2:]), 'open': matched(OPEN_PROOFS)},
        same_mix_usd_per_million=mix_price,
        tariffs=[dict(label='MiniMax M4 · Standard', link=PRICES, rates=PAYMENT_RATES)])

    update_row(time_panel['models'], 'id', dict(id=MODEL_ID, label=LABEL, logo=LOGO, theme=THEME, harness='Claude Code CLI',
        presentation_eligibility=dict(ranked=True, status='listed'),
        rows=[dict(case_id='MG-C003', seconds=c003, delivery_status='delivered', strict_pass=False)],
        summaries={scope: point['timing'] for scope, point in chosen.items()}))
    time_panel['retry_resources']['models'][MODEL_ID] = {
        view: {scope: point['timing'] for scope, point in entries.items()} for view, entries in variants.items()}
    return cost_row, chosen


def add_shared_chart_rows(document, data, model):
    """Supply the shared HTML rows that the edition controller sorts and updates."""
    model_data = dict(data, models=[model])
    charts = {'chart-groups': grouped_bars(model_data), 'gap-groups': render_gap_chart(model_data),
              'rate-groups': render_content_rates(model_data)}
    for category in data['category_leaderboards']:
        views = {mode: [row for row in view if row['model_id'] == MODEL_ID]
                 for mode, view in category['views'].items()}
        charts[f"category-chart-groups-{category['id']}"] = grouped_bars(model_data, dict(category, views=views))
    for name, html in charts.items():
        container = f'<div class="chart-groups" id="{name}">'
        check(document.count(container) == 1 and html.count(container) == 1, f'Expected one {name} chart')
        group = html.split(container, 1)[1].rpartition('</div></div>')[0]
        check(group.startswith('<div') and f'data-model="{MODEL_ID}"' in group, f'Missing MiniMax row for {name}')
        document = document.replace(container, container + group, 1)
    return document


def deliverables(site, source):
    home = edition.read(site / HOME)
    data = home['data']
    check(data['active_score'].get('supporting_research_points') == edition.read(edition.ASSESSMENT_WEIGHTS)['supporting_research_points'],
          'Install the 1.4.1 weights before admitting the model')
    check(MODEL_ID not in {model['id'] for model in data['models']}, 'MiniMax is already in the displayed roster')
    first_path = source / 'intake/first-round-math.json'
    neutral_dir = source / 'neutral-return-20261207'
    neutral_path = neutral_dir / 'settlement/scores.json'
    frozen = edition.read(first_path)
    neutral = edition.read(neutral_path)
    check(neutral['sources']['baseline']['sha256'] == digest(first_path.read_bytes()), 'Neutral grades bind another first round')
    check(neutral['scored_delivered_neutral_count'] == 10, 'The authorized neutral review is not complete')
    slots = {row['slot_id']: row for row in edition.read(source / 'intake/selection.json')['slots']}
    budget = {row['slot_id']: row for row in edition.read(source / 'intake/execution-budget-review.json')['slots']}
    check(len(slots) == len(budget) == 50 and frozen['fixed_delivery_slots'] == 50, 'The first exam scope changed')
    weights = edition.read(edition.ASSESSMENT_WEIGHTS)
    weights['leaf_points'] = {row['id']: row['weight'] for row in data['policy']['subcategories']}
    replacement_count = edition.selected_result(data['models'][0])['replacement_coverage']['planned']
    reports = build_reports(frozen, neutral, data['active_score'], weights, replacement_count)
    tasks = len({row['case_id'] for row in slots.values()})
    check(tasks == data['active_score']['active_counts']['tasks'], 'The fixed task count changed')
    outcomes = Counter(row['review_outcome'] for row in slots.values())
    normal, collected = outcomes['normal-final'], outcomes['collected-final']
    delivery = dict(active_final=normal, confirmed_normal=normal, confirmed_nonnormal=50-normal,
        delivered=normal+collected, collected_final=collected, forced_content=collected,
        planned=50, unknown=0, unknown_new_tasks=0, source_version='reviewed-exam-operator/1.4.1')
    rate = score_first_submission([
        row['review_outcome'] == 'normal-final' and row['adopted_effective_attempt'] == 1
        and budget[sid]['first_observed_exceedance'] is None for sid, row in slots.items()
    ], planned=50)
    rate['timing_only_replays'] = 0
    data['first_submission']['models'].append(dict(model_id=MODEL_ID, **rate))
    continued = neutral['slots']
    zero_routes = sum(row['window_state'] not in ('formal_in_first_window', 'collection_in_first_window')
                      for row in continued)
    full = sum(all(row['credit'][NEUTRAL_VIEW]['credited_revision_percent'][label]['points'] == 100
                   for label in MODE_LABEL.values()) for row in continued)
    completed = dict(selected=10, reviewed=10, pending=0, delivery_failed=zero_routes,
        settled=True, full_count=dict.fromkeys(('exact', 'lower', 'upper'), full),
        full_rate=dict.fromkeys(('exact', 'lower', 'upper'), full * 10))
    primary = 'nonlogical_retry_3'
    first_attempts = {mode: unavailable_first_attempt(report, mode, weights) for mode, report in reports.items()}
    for report in reports.values():
        report['submission_summary'] = deepcopy(delivery)
    model = dict(id=MODEL_ID, label=LABEL, short_label='MiniMax M4', theme=THEME, logo=LOGO, fully_evaluated=True,
        combined=first_attempts['partial'], retry=dict(combined=reports['partial']),
        harness={'name': 'Claude Code CLI'}, harness_display_name='Claude Code CLI',
        ranking_complete_modes=list(edition.MODES), answer_delivery=delivery,
        presentation_eligibility=dict(ranked=True, status='listed'),
        neutral_revision_completion=completed,
        evaluation_progress={primary: dict(planned=tasks, adjudicated=tasks, pending=0, pending_rounds=0, incomplete=False),
            'single_attempt': dict(planned=tasks, adjudicated=0, pending=tasks, pending_rounds=0, incomplete=True)})
    for mode in ('capability', 'strict'):
        model[mode] = {'single_attempt': first_attempts[mode], primary: reports[mode]}
    data['models'].append(model)
    set_model_display_order(data['models'])
    edition.apply_assessment_weights(data, weight_policy=weights)
    source_rows = {row['slot_id']: row for row in frozen['slots']}
    initial_usage_path = source / 'usage/audit.json'
    neutral_usage_path = neutral_dir / 'usage/audit.json'
    billing, cost_timing = resource_projection(home, edition.read(initial_usage_path), edition.read(neutral_usage_path),
        slots, source_rows, delivery)
    refresh_cost_scores(home['supplemental']['cost-reference-data'], data['models'])

    exemplar = 'glm-5.4-max'
    generic = edition.read(site / f'data/editions/{edition.EDITION}/models/{exemplar}/index.json')
    breakdown = {}
    for visibility in ('public', 'private'):
        rows = [row for row in slots.values() if row['visibility'] == visibility]
        counts = Counter(row['review_outcome'] for row in rows)
        tasks = len({row['case_id'] for row in rows})
        breakdown[visibility] = dict(normal=counts['normal-final'], collected=counts['collected-final'],
            nonnormal=len(rows)-counts['normal-final'], planned=len(rows), unknown=0, reviewed=tasks, tasks=tasks)
    detail = dict(label=LABEL, harness='Claude Code CLI', harness_setup=dict(inherited=False, policies={}, version=None),
        routes=[],
        categories=[dict(id=g['id'], weight=g['weight'], scores={mode:
            edition._detail_metric(report['contributions'][g['id']]) for mode,report in reports.items()})
            for g in data['policy']['groups']],
        attempts=dict(base_affected_tasks=sum(row['adopted_effective_attempt'] == 2 for row in slots.values()),
            base_reported=False, base_retries=None, base_system_exclusions=None, written=None, open=None,
            continuation=dict(reviewed=10, selected=10)),
        deliveries=dict(normal=normal, collected=collected, nonnormal=50-normal, planned=50, unknown=0),
        delivery_groups=breakdown, first_submission=rate,
        timing=[dict(scope=scope, seconds=cost_timing[scope]['timing']['complete_mean_seconds'],
                     timed=cost_timing[scope]['timing']['timed'], planned=cost_timing[scope]['timing']['planned'])
                for scope in ('total', 'directed', 'open')],
        cost={**cost_timing['total']['cost'], 'free': False, 'pricing_basis': 'standard_api_reference',
            'usd': billing['total_usd'], 'note': home['supplemental']['cost-reference-data']['token_reference']['notes'][MODEL_ID]},
        notes=[
            dict(zh='首轮按核验后的实收答卷评审。18 份正式阶段终稿的累计输出超过了运行记录登记的预算。',
                 en='First-round scores use the verified submitted answers. Eighteen formal-phase finals exceeded the cumulative output budget recorded for the run.'),
            dict(zh='10 份中性续答已审。6 份符合原作答和收卷时窗，另外 4 份按交付规则将续答项计为零分。',
                 en='Ten neutral continuations were reviewed. Six met the original answer and collection windows, and four received zero revision credit under the delivery rules.'),
        ])
    edition.attach_unsubmitted_reasons(detail, [
        dict(label=dict(zh='首轮交付', en='First-round submissions'),
             reason=dict(zh='收卷结束时没有有效终稿。', en='The collection window ended without a valid final.'),
             count=outcomes['collection-failure']),
        dict(label=dict(zh='独立开放研究后续稿', en='Later independent-research manuscripts'),
             reason=dict(zh='首轮无有效父稿，后续轮次未发出。', en='The first round had no valid parent manuscript, so later rounds were not issued.'),
             count=outcomes['blocked']),
    ])
    refresh_detail(detail, model)
    generic['page'] = f'models/{MODEL_ID}/index.html'
    generic['data']['model_detail'] = detail
    shell = (site / f'models/{exemplar}/index.html').read_text()
    shell = shell.replace(f'models/{exemplar}/index.html', generic['page']).replace('GLM 5.4 (max)', LABEL)
    files = edition.edition_page_files(generic['page'], generic, shell)
    root_doc = add_shared_chart_rows((site / 'index.html').read_text(), data, model)
    files.update(edition.edition_page_files('index.html', home, root_doc))
    files[f'{VERSION}/data.json'] = json_asset(data)
    for name, value in home['supplemental'].items():
        files[f'{VERSION}/downloads/{name.removesuffix("-data")}.json'] = json_asset(value)
    for mode, condition, report in edition.model_reports(model):
        suffix = edition.MODE_SUFFIX[mode] + ('-retry' if condition == primary else '')
        files[f'{VERSION}/downloads/{MODEL_ID}-combined{suffix}.json'] = json_asset(
            dict(edition=edition.EDITION, model_id=MODEL_ID, score_mode=mode, report=report))

    adoption_path = f'{VERSION}/adoption.json'
    adoption = edition.read(site / adoption_path)
    adoption['cohort_size'] = len(data['models'])
    adoption['parent_adoption_sha256'] = digest((site / adoption_path).read_bytes())
    entry = {
        'reviewer_kind': 'ai', 'human_review': 'pending', 'scope': 'reviewed-local-preview',
        'neutral_revisions': 10, 'neutral_within_original_windows': 6, 'original_window_application': NEUTRAL_VIEW,
        'delivery': {'normal': normal, 'collected': collected, 'missing': 50-normal-collected},
        'evidence_sha256': {label: digest(path.read_bytes()) for label, path in (
            ('first_round', first_path), ('neutral_review', neutral_path),
            ('first_usage', initial_usage_path), ('neutral_usage', neutral_usage_path))},
    }
    adoption['models'][MODEL_ID] = entry
    adoption['selection_sha256'] = digest(edition.literal(
        {'previous': adoption['selection_sha256'], 'model_id': MODEL_ID, 'addition': entry}))
    files[adoption_path] = json_asset(adoption)
    files[MANIFEST] = json.dumps(sorted(set(edition.read(site / MANIFEST)) | files.keys() |
        {LOGO['data_url']}), ensure_ascii=False, indent=2) + '\n'
    return files, data['models'], model, cost_timing


def recovery_deliverables(site, source, recovery, formal_timing_source=None):
    """Replace the selected MiniMax revision using the authorized recovery review."""
    decision_path = recovery / 'decision.json'
    decision = edition.read(decision_path)
    check(decision['schema'] == 'math-gauge.mm4-fault-recovery-adoption/v1'
          and decision['model_id'] == MODEL_ID and decision['edition'] == edition.EDITION
          and decision['collection_gate_applied'], 'The recovery decision does not cover this result')
    score_path, usage_path = recovery / 'scores.json', recovery / 'usage.json'
    check(all(digest(path.read_bytes()) == decision[key] for path, key in (
        (score_path, 'settlement_sha256'), (usage_path, 'usage_sha256'), (recovery / 'review.json', 'review_sha256'))),
        'The approved recovery evidence changed')
    adoption_path = f'{VERSION}/adoption.json'
    adoption = edition.read(site / adoption_path)
    entry = adoption['models'][MODEL_ID]
    evidence = entry['evidence_sha256']
    decision_digest = digest(decision_path.read_bytes())
    already_applied = evidence.get('recovery_decision') == decision_digest
    expected = (decision['settlement_sha256'], decision['usage_sha256']) if already_applied else (
        decision['previous_review_sha256'], decision['previous_usage_sha256'])
    check((evidence['neutral_review'], evidence['neutral_usage']) == expected,
          'The recovery does not follow from the selected MiniMax record')
    usage = edition.read(usage_path)
    formal_timing, timing_digest = ({}, None) if formal_timing_source is None else read_neutral_formal_timing(
        formal_timing_source, usage, decision['usage_sha256'])
    check(evidence.get('neutral_formal_timing') in (None, timing_digest),
          'Reprojection requires the selected formal timing supplement')

    home = edition.read(site / HOME)
    data = home['data']
    model, = (row for row in data['models'] if row['id'] == MODEL_ID)
    first_path = source / 'intake/first-round-math.json'
    first_usage_path = source / 'usage/audit.json'
    neutral = edition.read(score_path)
    check(digest(first_path.read_bytes()) == evidence['first_round'] == neutral['sources']['baseline']['sha256']
          and digest(first_usage_path.read_bytes()) == evidence['first_usage']
          and neutral['selected_view'] == decision['score_selection'], 'The frozen MiniMax inputs differ from adoption')
    first = edition.read(first_path)
    weights = edition.read(edition.ASSESSMENT_WEIGHTS)
    replacement_count = edition.selected_result(model)['replacement_coverage']['planned']
    reports = build_reports(first, neutral, data['active_score'], weights, replacement_count)
    delivery = model['answer_delivery']
    for mode, report in reports.items():
        report['submission_summary'] = deepcopy(delivery)
        edition.set_selected_report(model, mode, report)
    settled = model['neutral_revision_completion']
    check(settled['reviewed'] == neutral['scored_delivered_neutral_count'] ==
          decision['within_original_windows'] + decision['recovered_task_count'] + decision['other_failed_revisions'],
          'The recovery changed the fixed revision coverage')
    settled['delivery_failed'] = decision['other_failed_revisions']
    settled['accepted_fault_recoveries'] = decision['recovered_task_count']
    edition.apply_assessment_weights(data, weight_policy=weights)

    slots = {row['slot_id']: row for row in edition.read(source / 'intake/selection.json')['slots']}
    source_rows = {row['slot_id']: row for row in first['slots']}
    billing, timings = resource_projection(home, edition.read(first_usage_path), usage,
                                           slots, source_rows, delivery, formal_timing=formal_timing)
    cost = home['supplemental']['cost-reference-data']
    refresh_cost_scores(cost, data['models'])
    page = f'models/{MODEL_ID}/index.html'
    envelope = edition.read(site / f'data/editions/{edition.EDITION}/{page.removesuffix(".html")}.json')
    detail = envelope['data']['model_detail']
    refresh_detail(detail, model)
    detail['cost'].update(timings['total']['cost'], usd=billing['total_usd'])
    for row in detail['timing']:
        timing = timings[row['scope']]['timing']
        row.update(seconds=timing['complete_mean_seconds'], timed=timing['timed'], planned=timing['planned'])
    revision_note, = (note for note in detail['notes'] if note['en'].startswith('Ten neutral continuations were reviewed.'))
    revision_note.update(
        zh='10 份中性续答已审。6 份符合原作答和收卷时窗，另有 1 份经确认按故障恢复收卷稿计分。其余 3 份续答项计零。',
        en='Ten neutral continuations were reviewed. Six met the original answer and collection windows. One additional collected final was accepted under an authorized fault recovery. Three received zero revision credit.')

    files = edition.edition_page_files(page, envelope, (site / page).read_text())
    files.update(edition.edition_page_files('index.html', home, (site / 'index.html').read_text()))
    files[f'{VERSION}/data.json'] = json_asset(data)
    for name, value in home['supplemental'].items():
        files[f'{VERSION}/downloads/{name.removesuffix("-data")}.json'] = json_asset(value)
    for mode in edition.MODES:
        name = f'{VERSION}/downloads/{MODEL_ID}-combined{edition.MODE_SUFFIX[mode]}-retry.json'
        download = edition.read(site / name)
        download['report'] = edition.selected_result(model, mode)
        files[name] = json_asset(download)
    if not already_applied:
        adoption['parent_adoption_sha256'] = digest((site / adoption_path).read_bytes())
        entry['neutral_fault_recoveries'] = decision['recovered_task_count']
        evidence.update(neutral_review=decision['settlement_sha256'], neutral_usage=decision['usage_sha256'],
                        recovery_decision=decision_digest)
        adoption['selection_sha256'] = digest(edition.literal({
            'previous': adoption['selection_sha256'], 'model_id': MODEL_ID, 'amendment': entry}))
    if timing_digest is not None:
        evidence['neutral_formal_timing'] = timing_digest
    files[adoption_path] = json_asset(adoption)
    files[MANIFEST] = json.dumps(sorted(set(edition.read(site / MANIFEST)) | files.keys()), ensure_ascii=False, indent=2) + '\n'
    return files, data['models'], model, timings


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--site', type=Path, default=ROOT / 'site')
    p.add_argument('--evidence', type=Path, required=True)
    p.add_argument('--recovery', type=Path, help='Privately authorized neutral recovery evidence for an existing MiniMax row')
    p.add_argument('--formal-timing', type=Path, help='Verified private formal timing supplement for the selected neutral returns')
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    check(not args.out.exists(), 'Choose a fresh temporary staging directory')
    check(args.formal_timing is None or args.recovery is not None, 'Formal timing requires the selected neutral recovery')
    if args.recovery is None:
        files, models, model, resources = deliverables(args.site, args.evidence)
    else:
        files, models, model, resources = recovery_deliverables(args.site, args.evidence, args.recovery, args.formal_timing)
    edition.install(files, args.out)
    print(json.dumps({'cohort': len(models), 'ranking_values': model['ranking_values'],
                      'usage': resources['total']['usage'], 'cost': resources['total']['cost'],
                      'timing': resources['total']['timing']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
