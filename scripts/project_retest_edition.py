"""Project reviewed retests into an independent local assessment edition."""

from copy import deepcopy
import json
import math
from pathlib import Path
import posixpath
import re

from math_gauge.scoring import (score_first_submission, score_retested_local_proofs,
                                score_reweighted_supporting_research)
from scripts.results_editions import LOADER_SCRIPT, chart_scenes, edition_loader_source, relative
from scripts.results_eligibility import mark_withdrawals, withdrawn_models
from scripts.results_harness import display_harness_labels
from scripts.results_presentation import display_model_name_html, display_model_names
from scripts.results_publication import DisplayAssets, atomic_write, digest
from scripts.results_privacy import display_data, display_html
from scripts.results_rankings import category_rankings, set_published_scores
from scripts.render_results_site import gap_diagnostics, selected_result


SOURCE_EDITION = '1.4.0'
EDITION = '1.4.1'
MODES = ('capability', 'partial', 'strict')
CONDITIONS = ('single_attempt', 'nonlogical_retry_3')
MODE_SUFFIX = {'capability': '-capability', 'partial': '', 'strict': '-strict'}
CONFIG = re.compile(r'(<script\b[^>]*\bid="edition-config"[^>]*>)([\s\S]*?)(</script>)')
PROFILE_STYLESHEET = re.compile(r'<link\b[^>]*\bhref="([^"]*mathematical-profile\.[a-f0-9]{12}\.css)"[^>]*>')
ASSESSMENT_WEIGHTS = Path(__file__).resolve().parents[1] / 'protocol/assessment-weights-v1.4.1.json'


def read(path):
    return json.loads(path.read_bytes())


def literal(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'),
        allow_nan=False).replace('<', '\\u003c').replace('&', '\\u0026')


def model_reports(model):
    for mode in MODES:
        if mode == 'partial':
            yield mode, 'single_attempt', model['combined']
            yield mode, 'nonlogical_retry_3', model['retry']['combined']
        else:
            for condition in CONDITIONS:
                yield mode, condition, model[mode][condition]


def set_selected_report(model, mode, report):
    if mode == 'partial':
        model['retry']['combined'] = report
    else:
        model[mode]['nonlogical_retry_3'] = report


def apply_assessment_weights(data, *, weight_policy=None):
    """Project all retained score views through the 1.4.1 aggregation policy."""
    weight_policy = read(ASSESSMENT_WEIGHTS) if weight_policy is None else weight_policy
    if (data['benchmark_version'] != EDITION or weight_policy['edition'] != EDITION
            or weight_policy['schema'] != 'math-gauge.assessment-weights/v1'):
        raise ValueError('The assessment-weight policy requires 1.4.1 score reports')
    groups = data['policy']['groups']
    group_weights = {group['id']: group['weight'] for group in groups}
    if group_weights != weight_policy['category_points']:
        raise ValueError('The 1.4.1 category capacities must match the frozen total')
    target = weight_policy['supporting_research_points']
    subcategories = [sub for sub in data['policy']['subcategories'] if sub['id'] in target]
    source = {sub['id']: sub['weight'] for sub in subcategories}
    for model in data['models']:
        for mode, condition, report in list(model_reports(model)):
            result = score_reweighted_supporting_research(report, source_weights=source,
                target_weights=target, group_weights=group_weights)
            if condition == 'nonlogical_retry_3':
                set_selected_report(model, mode, result)
            elif mode == 'partial':
                model['combined'] = result
            else:
                model[mode][condition] = result
        set_published_scores(model)
    for sub in subcategories:
        sub['weight'] = target[sub['id']]
    data['active_score']['supporting_research_points'] = deepcopy(target)
    refresh_rankings(data)


def refresh_rankings(data):
    for field in ('models', 'profile_models', 'local_open_models', 'pending_models'):
        mark_withdrawals(data.get(field, ()), data['benchmark_version'])
    if data['benchmark_version'] == EDITION:
        bind_inherited_research_rows(data)
    data['category_leaderboards'] = category_rankings(data['models'], data['policy']['groups'])
    data['gap_diagnostics'] = gap_diagnostics(data['models'])
    data['chart_scenes'] = chart_scenes(data)


def bind_inherited_research_rows(data):
    """Register unchanged independent-research views in the receiving edition."""
    models = {model['id']: model for model in data['models']}
    modes = {'MC': 'capability', 'RMC': 'partial', 'SMC': 'strict'}
    for row in data.get('local_research_score_rows', ()):
        if row.get('edition') is not None or row['id'] not in models:
            continue
        for label, mode in modes.items():
            item = row['score_modes'][label]['item']['exact']
            score = selected_result(models[row['id']], mode)['metrics']['independent_open_research']['exact']
            if item is None or score is None or not math.isclose(item, score, rel_tol=0, abs_tol=1e-8):
                raise ValueError('An inherited independent-research row differs from the selected score')
        row.update(edition=EDITION, source_edition=SOURCE_EDITION)


def selected_delivery(before, cases):
    delivery = deepcopy(before)
    delivery['collected_final'] = 0
    if not cases:
        return delivery
    normal = sum(row['delivery'] == 'normal-final' for row in cases)
    collected = sum(row['delivery'] == 'collected-final' for row in cases)
    delivery['collected_final'] = collected
    delivery['active_final'] += normal
    delivery['confirmed_normal'] += normal
    delivery['confirmed_nonnormal'] -= normal
    if delivery['confirmed_nonnormal'] < collected:
        raise ValueError('Normal, collected and undispatched slots exceed the fixed population')
    delivery['delivered'] = delivery['confirmed_normal'] + collected
    delivery['source_version'] = 'reviewed-retest-collection/1.4.1'
    delivery.pop('status_note', None)
    return delivery


def attach_first_submission(home, outcomes, *, timing_only_replays=None):
    """Expose the rates for one edition and omit evaluator-only per-delivery evidence."""
    data = home['data']
    models = {model['id']: model for model in data['models']}
    if home['edition'] != EDITION or set(outcomes) != set(models):
        raise ValueError('First-submission outcomes must cover the displayed 1.4.1 cohort')
    timing_only_replays = timing_only_replays or {}
    if not set(timing_only_replays) <= set(models):
        raise ValueError('Timing-only replays must belong to the displayed cohort')
    planned = 50
    rates = []
    for model_id, model in models.items():
        rate = score_first_submission(outcomes[model_id], planned=planned)
        delivery = model['answer_delivery']
        if delivery['planned'] != planned or rate['successful'] + rate['unknown'] > delivery['active_final']:
            raise ValueError('First-submission outcomes exceed the normal-final population')
        replays = timing_only_replays.get(model_id, 0)
        if type(replays) is not int or not 0 <= replays <= rate['successful']:
            raise ValueError('Timing-only replays require verified first submissions')
        rates.append(dict(model_id=model_id, timing_only_replays=replays, **rate))
    data['first_submission'] = dict(planned=planned, models=rates)


def _check_replacements(rows):
    if len(rows) != len({row['case_id'] for row in rows}):
        raise ValueError('More than one selected retest for a proof slot')
    for row in rows:
        new = row['new_scores']
        delivery = row['delivery']
        if (set(row['old_scores']) != set(MODES) or set(new) != set(MODES)
                or delivery not in ('normal-final', 'collected-final', 'collection-failure')
                or row['group'] not in ('written', 'open')
                or row.get('visibility', 'private') not in ('public', 'private')
                or type(row['additional_effective_attempts']) is not int
                or row['additional_effective_attempts'] < 1):
            raise ValueError('Retest selection lacks a verified delivery or a complete three-score judgment')
        if ((delivery != 'normal-final' and new['strict'] != 0)
                or (delivery == 'collection-failure' and any(new.values()))):
            raise ValueError('The applied score contradicts the collection outcome')


def project_home(base, assessment, proof_policy, replacements, *, retained_written_ids=()):
    """Update the rule-selected reports. The historical first physical attempts remain inspectable."""
    envelope = deepcopy(base)
    data = envelope['data']
    if envelope['edition'] != SOURCE_EDITION or data['benchmark_version'] != SOURCE_EDITION:
        raise ValueError('Retest projection must start from the fixed 1.4.0 board')
    if not set(replacements) <= {model['id'] for model in data['models']}:
        raise ValueError('Retesting does not change the fixed displayed cohort')
    envelope['edition'] = EDITION
    data.update(benchmark_version=EDITION, edition_paths={'download_prefix': f'versions/{EDITION}/'},
        edition_status='private-local-preview')
    data['active_score']['execution_policy_edition'] = EDITION
    for model in data['models']:
        rows = replacements.get(model['id'], [])
        _check_replacements(rows)
        selected = selected_delivery(model['answer_delivery'], rows)
        for mode, condition, report in list(model_reports(model)):
            is_selected = condition == 'nonlogical_retry_3'
            if is_selected and rows:
                changes = {row['case_id']: (row['old_scores'][mode],
                           row.get('effective_scores', row['new_scores'])[mode]) for row in rows}
                report = score_retested_local_proofs(report, assessment, proof_policy, changes,
                                                     retained_written_ids=retained_written_ids)
                set_selected_report(model, mode, report)
            submission = report.get('submission_summary')
            if submission is not None:
                report['submission_summary'] = (deepcopy(selected) if is_selected and rows else
                    selected_delivery(submission, ()))
        model['answer_delivery'] = selected
        if rows:
            open_delta = sum(int(row['progress']['current'] >= 2) - int(row['progress']['previous'] >= 2)
                             for row in rows if row['group'] == 'open')
            if open_delta:
                progress = data['local_edition_preview']['open_progress']
                count, total = progress[model['id']].split('/')
                progress[model['id']] = f'{int(count) + open_delta}/{total}'
    apply_assessment_weights(data)
    return envelope


def _detail_metric(metric):
    return {'lower': metric['lower'], 'settled': metric['exact'] is not None,
            'upper': metric['upper'], 'value': metric['exact'] if metric['exact'] is not None
            else metric.get('confirmed')}


def attach_unsubmitted_reasons(detail, reasons):
    """Keep the delivery explanation tied to the number of confirmed missing finals."""
    delivery = detail['deliveries']
    identified = set()
    for row in reasons:
        if (not isinstance(row, dict) or set(row) - {'case_ids'} != {'label', 'reason', 'count'}
                or type(row['count']) is not int or row['count'] < 1):
            raise ValueError('Each reported reason needs a count, task label and description')
        if 'case_ids' in row:
            identifiers = row['case_ids']
            if (not isinstance(identifiers, list) or len(identifiers) != row['count']
                    or any(not isinstance(case, str) or not re.fullmatch(r'[A-Z][A-Z0-9-]{1,31}(?::R[1-9][0-9]*)?', case)
                           for case in identifiers)
                    or len(set(identifiers)) != len(identifiers) or identified.intersection(identifiers)):
                raise ValueError('Missing deliveries require distinct task or round identifiers')
            identified.update(identifiers)
        for field in ('label', 'reason'):
            if (not isinstance(row[field], dict) or set(row[field]) != {'zh', 'en'}
                    or not all(isinstance(value, str) and value.strip() for value in row[field].values())):
                raise ValueError('Each reported reason needs bilingual labels and descriptions')
    if sum(row['count'] for row in reasons) != delivery['nonnormal'] - delivery['collected']:
        raise ValueError('Reported non-submissions must match the confirmed delivery totals')
    detail['unsubmitted_reasons'] = deepcopy(reasons)


def project_detail(base, model, cases, *, unsubmitted_reasons=None):
    envelope = deepcopy(base)
    if envelope['edition'] != SOURCE_EDITION:
        raise ValueError('Retest model projections require the fixed 1.4.0 source')
    envelope['edition'] = EDITION
    data = envelope['data']
    data.update(benchmark_version=EDITION, ui_base_edition=SOURCE_EDITION)
    detail = data['model_detail']
    delivery = model['answer_delivery']
    detail['deliveries']['collected'] = delivery['collected_final']
    for visibility, group in detail['delivery_groups'].items():
        selected = [row for row in cases if row.get('visibility', 'private') == visibility]
        normal = sum(row['delivery'] == 'normal-final' for row in selected)
        group['collected'] = sum(row['delivery'] == 'collected-final' for row in selected)
        group['normal'] += normal
        group['nonnormal'] -= normal
    if cases:
        counts = detail['deliveries']
        counts.update(normal=delivery['confirmed_normal'], nonnormal=delivery['confirmed_nonnormal'])
        for key in ('normal', 'collected', 'nonnormal'):
            if sum(group[key] for group in detail['delivery_groups'].values()) != counts[key]:
                raise ValueError('Public and private submissions must match the model total')
        for group in ('written', 'open'):
            additions = sum(row['additional_effective_attempts'] for row in cases if row['group'] == group)
            detail['attempts'][group]['retries'] += additions
        detail['scores'] = {mode: _detail_metric(selected_result(model, mode)['metrics']['overall'])
                            for mode in MODES}
        for category in detail['categories']:
            category['scores'] = {mode: _detail_metric(selected_result(model, mode)['contributions'][category['id']])
                                  for mode in MODES}
    if unsubmitted_reasons is not None:
        attach_unsubmitted_reasons(detail, unsubmitted_reasons)
    remove_withdrawn_peers(detail, model['id'])
    return envelope


def remove_withdrawn_peers(detail, model_id):
    withdrawn = withdrawn_models(EDITION)
    if model_id in withdrawn:
        return False
    changed = False
    for field in ('routes', 'overall_routes', 'supporting_routes'):
        peers = detail.get(field, ())
        active = [row for row in peers if row['id'] not in withdrawn]
        if len(active) < len(peers):
            detail[field] = active
            changed = True
    return changed


def add_model_profile_stylesheet(document, page, stylesheet):
    if PROFILE_STYLESHEET.search(document):
        return document
    head = document.index('</head>')
    href = relative(page, stylesheet)
    return document[:head] + f'<link rel="stylesheet" href="{href}">\n' + document[head:]


def edition_page_files(page, envelope, document, *, controllers=None):
    """Register one page payload and only the controllers it needs."""
    document = display_model_name_html(page, display_html(page, document))
    matched = CONFIG.search(document)
    if matched is None:
        raise ValueError('The shared edition configuration is missing')
    configuration = json.loads(matched[2])
    if (configuration['page'] != page
            or not {SOURCE_EDITION, EDITION}.intersection(configuration['versions'])):
        raise ValueError('The shared page has no retained 1.4 context')

    # A newly listed model can use the current detail shell without having a
    # result in 1.4.0. Its render identity must name a registered edition.
    if (envelope['data'].get('model_detail') is not None
            and envelope['data'].get('ui_base_edition') == SOURCE_EDITION
            and SOURCE_EDITION not in configuration['versions']):
        envelope = deepcopy(envelope)
        envelope['data']['ui_base_edition'] = EDITION

    body = literal(display_data(display_harness_labels(envelope)))
    key = digest(body)
    asset = 'assets/data/' + key + '.js'
    files = {
        f'data/editions/{EDITION}/' + page.removesuffix('.html') + '.json': body + '\n',
        asset: 'window.MGEditionData(' + literal(key) + ',' + body + ');\n',
    }
    assets = DisplayAssets(files)
    templates = Path(__file__).with_name('templates')
    if LOADER_SCRIPT.search(document):
        loader = assets.add('assets/edition-loader.js', edition_loader_source(templates))
        document = LOADER_SCRIPT.sub(lambda match: match[1] + relative(page, loader) + match[2], document)
        matched = CONFIG.search(document)
    configuration['latest'] = EDITION
    configuration['versions'][EDITION] = {'key': key, 'payload': relative(page, asset),
        'label': {'en': EDITION, 'zh': EDITION}, 'status': {'en': '', 'zh': ''}}
    controllers = controllers or {}
    scripts = []
    for src in configuration['scripts']:
        site_path = posixpath.normpath(posixpath.join(posixpath.dirname(page), src))
        scripts.append(relative(page, controllers[site_path]) if site_path in controllers else src)
    if page == 'index.html':
        cost_pattern = r'assets/versioned/cost-reference\.[a-f0-9]{12}\.js'
        if envelope['supplemental'].get('cost-reference-data', {}).get('score_groups'):
            cost = assets.add('assets/cost-reference.js', (templates / 'cost-reference.js').read_bytes())
            scripts = [cost if re.fullmatch(cost_pattern, src) else src for src in scripts]
        style_pattern = r'assets/versioned/mathematical-style\.[a-f0-9]{12}\.js'
        if envelope['data'].get('local_mathematical_style_route_matrix') and any(
                re.fullmatch(style_pattern, src) for src in scripts):
            style = assets.add('assets/mathematical-style.js', (templates / 'mathematical-style.js').read_bytes())
            scripts = [style if re.fullmatch(style_pattern, src) else src for src in scripts]
        name = 'reasoning-comparison.js'
        scripts = [src for src in scripts if not re.fullmatch(r'assets/versioned/reasoning-comparison\.[a-f0-9]{12}\.js', src)]
        if envelope['data'].get('reasoning_comparison') is not None:
            if not any(re.fullmatch(r'assets/versioned/token-format\.[a-f0-9]{12}\.js', src) for src in scripts):
                scripts.insert(0, assets.add('assets/token-format.js', (templates / 'token-format.js').read_bytes()))
            scripts.append(assets.add('assets/' + name, (templates / name).read_bytes()))
    elif any(peer.get('fixed_sample') is True for peer in (envelope['data'].get('model_detail') or {}).get('routes', ())):
        route_controllers = ('mathematical-style', 'model-detail-summary')
        scripts = [src for src in scripts if Path(src).name.split('.', 1)[0] not in route_controllers]
        for name in route_controllers:
            path = assets.add(f'assets/{name}.js', (templates / f'{name}.js').read_bytes())
            scripts.append(relative(page, path))
    configuration['scripts'] = scripts
    files[page] = document[:matched.start(2)] + literal(configuration) + document[matched.end(2):]
    return files


def edition_files(home, details, site, *, controllers=None):
    """Create versioned registrations, score downloads and navigation entries."""
    home = display_model_names(home, edition=EDITION)
    data = home['data']
    controllers = controllers or {}
    files = {'versions/' + EDITION + '/data.json': literal(data) + '\n'}
    archives = {model['id']: model for model in data['models']}
    first_submissions = {row['model_id']: {k: v for k, v in row.items() if k != 'model_id'}
                         for row in data.get('first_submission', {}).get('models', [])}
    model_pages = {}
    for mid, envelope in details.items():
        if mid in first_submissions:
            envelope = deepcopy(envelope)
            envelope['data']['model_detail']['first_submission'] = first_submissions[mid]
        model_pages[f'models/{mid}/index.html'] = display_model_names(envelope, edition=EDITION)
    home_document = (site / 'index.html').read_text()
    stylesheet = PROFILE_STYLESHEET.search(home_document)
    if details and stylesheet is None:
        raise ValueError('The shared profile stylesheet is missing')
    for page, envelope in {'index.html': home, **model_pages}.items():
        document = home_document if page == 'index.html' else add_model_profile_stylesheet(
            (site / page).read_text(), page, stylesheet[1])
        files.update(edition_page_files(page, envelope, document, controllers=controllers))
    for model_id, model in archives.items():
        for mode, condition, report in model_reports(model):
            suffix = MODE_SUFFIX[mode] + ('-retry' if condition == 'nonlogical_retry_3' else '')
            name = f'downloads/{model_id}-combined{suffix}.json'
            # Archives can carry comparison metadata not present in browser rows.
            original = read(site / 'versions' / SOURCE_EDITION / name)
            original.update(edition=EDITION, report={**original['report'], **report})
            files[f'versions/{EDITION}/{name}'] = literal(original) + '\n'
    for name, value in home['supplemental'].items():
        name = name.removesuffix('-data')
        files[f'versions/{EDITION}/downloads/{name}.json'] = literal(value) + '\n'
    catalog = read(site / 'editions.json')
    entry = next(row for row in catalog['editions'] if row['version'] == EDITION)
    entry.update(kind='retested_configurations', data=f'data/editions/{EDITION}/index.json',
        adoption=f'versions/{EDITION}/adoption.json')
    catalog['latest'] = EDITION
    files['editions.json'] = json.dumps(catalog, ensure_ascii=False, indent=2) + '\n'
    return files


def install(files, directory):
    for name in sorted(files, key=lambda item: (item == 'index.html', item.endswith('.html'), item)):
        atomic_write(directory / name, files[name])
