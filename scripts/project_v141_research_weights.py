#!/usr/bin/env python3
"""Refresh the existing 1.4.1 preview from its selected score reports."""

import argparse
from copy import deepcopy
import json
import math
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import project_retest_edition as edition
from scripts.cost_reference import _dot_cost_scores, _frontiers, scoped_cost_scores
from scripts.results_eligibility import mark_withdrawals
from scripts.results_harness import display_harness_labels
from scripts.results_publication import DisplayAssets, digest
from scripts.results_rankings import overall_places
from scripts.results_reasoning_comparison import update_reasoning_output_scores
from math_gauge.costs import priced_token_components

HOME = 'data/editions/1.4.1/index.json'
VERSION = 'versions/1.4.1'
MANIFEST = 'generated-pages.json'
THINKING = 'reasoning_comparison'
RESOURCE_SCORE_GROUPS = {
    'open': ('independent_open_research', 'open_problems'),
    'directed': ('written', 'lean', 'research'),
}
TOKEN_LEGS = {
    'uncached_input_tokens': 'input',
    'cached_input_tokens': 'cached_input',
    'cache_write_input_tokens': 'cache_write',
    'output_tokens': 'output',
}
RECORDED_COST_MODELS = frozenset({
    'claude-hy4-high', 'claude-sonnet-5.5-max', 'glm-5.4-max', 'minimax-m4-max',
})


def json_asset(value):
    return edition.literal(display_harness_labels(value)) + '\n'


def refresh_cost_scores(cost, models):
    """Refresh displayed score coordinates and delivery metadata from the selected results."""
    rows = {model['id']: model for model in models}
    groups = {}
    if cost['benchmark_version'] == edition.EDITION and cost.get('resource_groups') == 'open-directed/v1':
        weights = edition.read(edition.ASSESSMENT_WEIGHTS)['category_points']
        groups = {key: {'categories': categories, 'capacity': sum(weights[cat] for cat in categories)}
                  for key, categories in RESOURCE_SCORE_GROUPS.items()}
        cost['score_groups'] = groups
    for row in cost['models']:
        model = rows[row['model_id']]
        if model.get('presentation_eligibility', {}).get('status') == 'withdrawn':
            row['presentation_eligibility'] = model['presentation_eligibility'].copy()
        elif cost['benchmark_version'] == edition.EDITION and 'answer_delivery' in row:
            delivery = model['answer_delivery']
            totals = row['answer_delivery']
            for key in ('active_final', 'planned', 'confirmed_normal', 'collected_final', 'unknown'):
                if key in totals and key in delivery:
                    totals[key] = delivery[key]
            totals['complete'] = delivery['active_final'] == delivery['planned'] and delivery.get('unknown') == 0
        row['scores'] = _dot_cost_scores(model)
        if groups:
            row['score_breakdown'] = {
                key: scoped_cost_scores(model, group['categories'], group['capacity'])
                for key, group in groups.items()
            }
    cost['frontiers'] = _frontiers(cost['models'])
    cost['group_frontiers'] = {
        group: _frontiers([
            row | row['cost_breakdown'][group] | row['time_breakdown'][group]
                | {'scores': row['score_breakdown'][group] if group in groups else row['scores']}
            for row in cost['models']
        ])
        for group in cost['group_frontiers']
    }
    if cost['benchmark_version'] == edition.EDITION:
        refresh_resource_components(cost)


def _resource_components(usage, tariff):
    if usage is None or any(usage.get(key) is None for key in TOKEN_LEGS):
        return None
    rates = {leg: tariff['rates'][key] for key, leg in TOKEN_LEGS.items()}
    if any(usage[key] and rates[leg] is None for key, leg in TOKEN_LEGS.items()):
        return None
    parts = priced_token_components(usage, rates)
    return {key: parts[leg] for key, leg in TOKEN_LEGS.items()}


def _reconciled_components(usage, tariff, charge):
    if charge.get('total_usd') is None:
        return None
    parts = _resource_components(usage, tariff)
    if parts is not None and math.isclose(sum(parts.values()), charge['total_usd'], rel_tol=0, abs_tol=1e-7):
        return parts
    return None


def refresh_resource_components(cost):
    """Recover display splits where the adopted tariff reconciles to the saved price."""
    comparison = cost.get('resource_comparison')
    if not comparison:
        return
    usage = cost['token_reference']['models']
    retries = cost.get('retry_resources', {}).get('models', {})
    for model in cost['models']:
        mid = model['model_id']
        card = comparison['models'].get(mid)
        if card is None or mid not in usage:
            continue
        if (model.get('api_reference') or {}).get('calculation') == 'uniform-standard-base-token-rates':
            # This source explicitly prices every token at the Standard base rate.
            base, = (tariff for tariff in card['tariffs'] if tariff['label'].endswith(' · Standard base'))
            card['tariffs'] = [base]
        if len(card['tariffs']) != 1:
            continue
        tariff, = card['tariffs']
        components = card['cost_components']
        for scope, observation in usage[mid].items():
            charge = model if scope == 'total' else model['cost_breakdown'][scope]
            if scope not in components:
                parts = _reconciled_components(observation, tariff, charge)
                if parts is not None:
                    components[scope] = parts
        for view in retries.get(mid, {}).values():
            for row in view.values():
                if row.get('cost_components') is None:
                    parts = _reconciled_components(row.get('usage'), tariff, row['cost'])
                    if parts is not None:
                        row['cost_components'] = parts
        reference = comparison['reference_mix']['tokens']
        parts = _resource_components(reference, tariff)
        if parts is not None:
            card['same_mix_usd_per_million'] = sum(parts.values()) / (reference['total_tokens'] / 1_000_000)


def refresh_adopted_resource_reference(cost, timing):
    """Keep the default public resource rows on the retained adopted-attempt basis."""
    variants = cost.get('retry_resources', {}).get('models', {})
    comparison = cost.get('resource_comparison', {})
    token_models = cost['token_reference']['models']
    clocks = {row['id']: row['summaries'] for row in timing['models']}
    for model in cost['models']:
        mid = model['model_id']
        if mid not in variants:
            continue
        adopted = variants[mid]['adopted']
        card = comparison.get('models', {}).get(mid)
        for scope, evidence in adopted.items():
            charge = model if scope == 'total' else model['cost_breakdown'][scope]
            changed = any(charge.get(key) != evidence['cost'].get(key)
                          for key in ('total_usd', 'known_usd', 'status'))
            if changed and charge.get('coverage') and not evidence['cost'].get('coverage'):
                charge['coverage_basis'] = 'retained_ledger'
            elif evidence['cost'].get('coverage'):
                charge.pop('coverage_basis', None)
            charge.update(deepcopy(evidence['cost']))
            if evidence['usage'] is not None:
                token_models[mid][scope] = deepcopy(evidence['usage'])
            summary = evidence['timing']
            clocks[mid][scope] = deepcopy(summary)
            time_row = model if scope == 'total' else model['time_breakdown'][scope]
            time_row['seconds'] = summary['mean_seconds']
            if summary['complete_mean_seconds'] is None:
                time_row['complete'] = False
            elif time_row.get('complete') is False:
                time_row.pop('complete')
            if card is not None:
                if evidence.get('cost_components') is not None:
                    card['cost_components'][scope] = deepcopy(evidence['cost_components'])
                else:
                    card['cost_components'].pop(scope, None)
    reference = comparison.get('reference_mix')
    if reference:
        usage = token_models[reference['id']]['total']
        if usage['complete']:
            reference['tokens'] = {key: usage[key] for key in reference['tokens']}


def refresh_detail_resources(detail, model, cost, timing):
    """Use the same adopted attempt basis as the current homepage resource charts."""
    mid = model['id']
    if model.get('presentation_eligibility', {}).get('ranked') is False:
        return
    row, = (row for row in cost['models'] if row['model_id'] == mid)
    clocks, = (row['summaries'] for row in timing['models'] if row['id'] == mid)
    adopted = cost.get('retry_resources', {}).get('models', {}).get(mid, {}).get('adopted')
    charge = adopted['total']['cost'] if adopted else row
    usage = (adopted['total']['usage'] if adopted else cost['token_reference']['models'].get(mid, {}).get('total'))
    recorded = (charge.get('status') != 'observed'
                and (charge.get('display_recorded_total') or row.get('display_recorded_total')
                     or (usage or {}).get('display_recorded_total') or mid in RECORDED_COST_MODELS))
    value = detail['cost']
    changed = charge['total_usd'] != value.get('usd') or charge['status'] != value.get('status')
    value.update(usd=charge['total_usd'], known_usd=charge['known_usd'], status=charge['status'],
                 pricing_basis=row.get('pricing_basis'), display_recorded_total=bool(recorded))
    if 'total_usd' in value:
        value['total_usd'] = charge['total_usd']
    coverage = charge.get('coverage') or row.get('coverage')
    if coverage:
        value['coverage'] = deepcopy(coverage)
    if row.get('coverage_basis'):
        value['coverage_basis'] = 'retained_ledger'
    else:
        value.pop('coverage_basis', None)
    note = cost['token_reference'].get('notes', {}).get(mid)
    if charge['status'] == 'estimated' and charge['known_usd'] is not None:
        subtotal = f"${charge['known_usd']:.2f}"
        value['note'] = {
            'zh': f'采用作答的参考成本含估算，已核实小计 {subtotal}。' + (note or {}).get('zh', ''),
            'en': f'The adopted reference cost includes estimates; the verified subtotal is {subtotal}. ' + (note or {}).get('en', ''),
        }
    elif note and charge['status'] != 'observed' and (changed or not value.get('note')):
        value['note'] = deepcopy(note)
    elif (row.get('new_test_resources') or {}).get('aggregate_covered_attempts'):
        count = row['new_test_resources']['aggregate_covered_attempts']
        value['note'] = {
            'zh': f'{count} 次作答的费用有汇总账本，逐题明细缺失。',
            'en': f'Aggregate billing covers {count} attempts with missing individual receipts.',
        }
    for clock in detail['timing']:
        scope = clock['scope']
        if scope not in clocks:
            continue
        summary = adopted[scope]['timing'] if adopted else clocks[scope]
        clock.update(planned=summary['planned'], timed=summary['timed'],
                     seconds=summary['complete_mean_seconds'])
        if summary['complete_mean_seconds'] is None:
            clock.update(complete=False, seconds=summary['mean_seconds'])
        else:
            clock.pop('complete', None)


def refresh_detail(detail, model):
    reports = {mode: edition.selected_result(model, mode) for mode in edition.MODES}
    detail['scores'] = {mode: edition._detail_metric(report['metrics']['overall'])
                        for mode, report in reports.items()}
    for category in detail['categories']:
        if category['id'] == 'research':
            category['scores'] = {mode: edition._detail_metric(report['contributions']['research'])
                                  for mode, report in reports.items()}
    if detail.get('profile'):
        score = reports['strict']['metrics']['overall']
        completion, = (axis for axis in detail['profile']['axes'] if axis['id'] == 'completion')
        completion.update({field: score[field] for field in ('exact', 'lower', 'upper')})


def update_profile_geometry(profiles):
    if not profiles:
        return
    runner = '''
const fs = require('node:fs');
const {geometry} = require(process.argv[1]);
const profiles = JSON.parse(fs.readFileSync(0, 'utf8'));
process.stdout.write(JSON.stringify(Object.fromEntries(Object.entries(profiles).map(([id, p]) =>
    [id, geometry(p.axes, Object.fromEntries(p.axes.map(axis => [axis.id, axis])))]))));
'''
    module = ROOT / 'scripts/templates/mathematical-profile.js'
    values = json.loads(subprocess.check_output(['node', '-e', runner, str(module)],
        input=json.dumps(profiles).encode()))
    for mid, profile in profiles.items():
        profile['shape'] = values[mid]


def result_document(document, models):
    start = document.index('## 当前成绩')
    table_start = document.index('| 模型 |', start)
    end = document.index('\n\n', table_start)
    places = overall_places(models)
    header = (
        '# 当前完整结果\n\n'
        f'当前评测版为 **1.4.1**。下表列出 {len(places)} 个已结算配置，以 100 分为满分，默认按 SMC 排序。 '
        '[1.4.1 评分口径](scoring-guide.md#141-评测口径) · [在线榜单](https://glenzli.com/benchmarks/math-gauge/?lang=zh)\n\n'
    )
    table = document[start:table_start]
    table += '| 模型 | SMC | RMC | MC |\n|---|---:|---:|---:|\n'
    for model, _ in places:
        shown = model['ranking_values']
        values = ['—' if shown[mode] is None else f'{shown[mode] / 100:.2f}'
                  for mode in ('strict', 'partial', 'capability')]
        table += '| ' + ' | '.join([model['label'], *values]) + ' |\n'
    return header + table.rstrip('\n') + document[end:]


def retained_home(site):
    home = edition.read(site / HOME)
    if home['edition'] != edition.EDITION or edition.read(site / VERSION / 'data.json') != home['data']:
        raise ValueError('The retained 1.4.1 homepage and master score data disagree')
    return home


def register_generated_pages(site, outputs):
    paths = sorted(set(edition.read(site / MANIFEST)) | set(outputs))
    outputs[MANIFEST] = json.dumps(paths, ensure_ascii=False, indent=2) + '\n'


def resource_score_files(site):
    """Refresh the resource charts without rewriting any benchmark scores."""
    home = retained_home(site)
    cost = home['supplemental']['cost-reference-data']
    refresh_cost_scores(cost, home['data']['models'])
    outputs = edition.edition_page_files('index.html', home, (site / 'index.html').read_text())
    outputs[f'{VERSION}/downloads/cost-reference.json'] = json_asset(cost)
    register_generated_pages(site, outputs)
    return outputs


def cohort_files(site):
    """Apply 1.4.1 publication eligibility to the current display and its comparisons."""
    home = retained_home(site)
    data = home['data']
    edition.refresh_rankings(data)
    cost = home['supplemental']['cost-reference-data']
    timing = home['supplemental']['timing-reference-data']
    refresh_cost_scores(cost, data['models'])
    mark_withdrawals(timing['models'], edition.EDITION)

    outputs = edition.edition_page_files('index.html', home, (site / 'index.html').read_text())
    outputs[f'{VERSION}/data.json'] = json_asset(data)
    outputs[f'{VERSION}/downloads/cost-reference.json'] = json_asset(cost)
    outputs[f'{VERSION}/downloads/timing-reference.json'] = json_asset(timing)
    for model in data['models']:
        model_id = model['id']
        page = f'models/{model_id}/index.html'
        path = f'data/editions/{edition.EDITION}/models/{model_id}/index.json'
        detail = edition.read(site / path)
        if edition.remove_withdrawn_peers(detail['data']['model_detail'], model_id):
            outputs.update(edition.edition_page_files(page, detail, (site / page).read_text()))
    register_generated_pages(site, outputs)
    return outputs


def projected_files(site):
    home = retained_home(site)
    data = home['data']
    before = deepcopy(data['models'])
    edition.apply_assessment_weights(data)
    refresh_adopted_resource_reference(home['supplemental']['cost-reference-data'],
                                       home['supplemental']['timing-reference-data'])
    refresh_cost_scores(home['supplemental']['cost-reference-data'], data['models'])
    if data.get(THINKING):
        data[THINKING] = update_reasoning_output_scores(data[THINKING], before, data['models'],
            data['active_score']['active_weights'])

    outputs = {}
    previous_home = (site / 'index.html').read_text()
    config = json.loads(edition.CONFIG.search(previous_home)[2])
    old_notes, = [path for path in config['scripts'] if '/edition-notes.' in path]
    source = ROOT / 'scripts/templates/edition-notes.js'
    notes = DisplayAssets(outputs).add('assets/edition-notes.js', source.read_bytes())
    outputs.update(edition.edition_page_files('index.html', home, previous_home,
        controllers={old_notes: notes}))
    outputs[f'{VERSION}/data.json'] = json_asset(data)
    outputs[f'{VERSION}/downloads/cost-reference.json'] = json_asset(home['supplemental']['cost-reference-data'])
    outputs[f'{VERSION}/downloads/timing-reference.json'] = json_asset(home['supplemental']['timing-reference-data'])

    details, profiles = {}, {}
    for model in data['models']:
        model_id = model['id']
        page = f'models/{model_id}/index.html'
        path = f'data/editions/{edition.EDITION}/models/{model_id}/index.json'
        detail = edition.read(site / path)
        model_detail = detail['data']['model_detail']
        refresh_detail(model_detail, model)
        refresh_detail_resources(model_detail, model, home['supplemental']['cost-reference-data'],
                                 home['supplemental']['timing-reference-data'])
        edition.remove_withdrawn_peers(model_detail, model_id)
        details[page] = detail
        if model_detail.get('profile'):
            profiles[model_id] = model_detail['profile']
        for mode, condition, report in edition.model_reports(model):
            suffix = edition.MODE_SUFFIX[mode] + ('-retry' if condition == 'nonlogical_retry_3' else '')
            name = f'{VERSION}/downloads/{model_id}-combined{suffix}.json'
            download = edition.read(site / name)
            download['report'].update(report)
            outputs[name] = json_asset(download)
    update_profile_geometry(profiles)
    for page, detail in details.items():
        outputs.update(edition.edition_page_files(page, detail, (site / page).read_text()))

    policy_path = f'{VERSION}/assessment-weights.json'
    outputs[policy_path] = edition.ASSESSMENT_WEIGHTS.read_bytes()
    adoption_path = f'{VERSION}/adoption.json'
    adoption = edition.read(site / adoption_path)
    adoption['assessment_weights_sha256'] = digest(outputs[policy_path])
    outputs[adoption_path] = json_asset(adoption)
    register_generated_pages(site, outputs)
    return outputs, before, data['models']


def compare_places(before, after):
    changes, maximum = {}, (0, None, None)
    for mode in edition.MODES:
        old = {model['id']: (rank, model) for model, rank in overall_places(before, mode)}
        rows = []
        for model, rank in overall_places(after, mode):
            previous_rank, previous = old[model['id']]
            if previous_rank != rank:
                rows.append({'model': model['label'], 'before': previous_rank, 'after': rank})
            old_score = edition.selected_result(previous, mode)['metrics']['earned']['confirmed']
            new_score = edition.selected_result(model, mode)['metrics']['earned']['confirmed']
            change = new_score - old_score
            if abs(change) > abs(maximum[0]):
                maximum = (change, model['label'], mode)
        changes[mode] = rows
    return {'places': changes, 'largest_delta': maximum}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site', type=Path, default=ROOT / 'site')
    parser.add_argument('--out', type=Path, required=True)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument('--resource-scores-only', action='store_true')
    scope.add_argument('--cohort-only', action='store_true')
    args = parser.parse_args()
    if args.out.exists():
        raise ValueError('Choose a fresh staging directory')
    if args.resource_scores_only:
        edition.install(resource_score_files(args.site), args.out)
        return
    if args.cohort_only:
        edition.install(cohort_files(args.site), args.out)
        return
    files, before, after = projected_files(args.site)
    edition.install(files, args.out)
    print(json.dumps(compare_places(before, after), ensure_ascii=False))


if __name__ == '__main__':
    main()
