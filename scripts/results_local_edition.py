"""Opt-in private edition data on the existing single-page results UI.

No alternate CSS, site renderer or scoring implementation lives here. Historical
payloads remain byte-identical, and nothing writes to the public site.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import shutil
from tempfile import NamedTemporaryFile

from math_gauge import local_edition as local
from scripts.results_editions import chart_scenes, edition_loader_source
from scripts.results_rankings import category_rankings, published_value
from scripts.render_results_site import render_category_board, selected_result

CONFIG = re.compile(r'(<script[^>]+id="edition-config"[^>]*>)(.*?)(</script>)', re.S)
CONTROLLERS = {'results-core', 'research-preview', 'board-controls', 'home-results',
    'mathematical-profile', 'edition-notes', 'exploration-orientation'}


def project_data(baseline, view):
    """Adapt saved source-owned metrics; do not calculate mathematical scores."""
    data = deepcopy(baseline)
    data.update(benchmark_version=view['edition'], ui_base_edition=view['source_edition'],
        edition_status='private-local-preview', diagnostic_source_edition=view['source_edition'])
    data['edition_paths'] = dict(download_prefix='versions/' + view['edition'] + '/')
    open_weight = view.get('open_problem_weight', 0)
    pending_modes = view.get('pending_score_modes', [])
    if open_weight:
        data['policy'] = deepcopy(view['display_policy'])
        data['completion_axis'] = view['completion_axis']
    else:
        data['display_only_categories'] = [dict(id='open_problems', title='开放无参考证明', weight=0)]
    by_id = {m['id']: m for m in view['models']}
    for model in data['models']:
        row = by_id[model['id']]
        model.update(fully_evaluated=False, ranking_complete=False,
            ranking_values={name: None for name in data['score_modes']})
        for abbreviation, mode in local.MODES.items():
            metrics = row['modes'][abbreviation]
            old = model['retry']['combined'] if mode == 'partial' else model[mode]['nonlogical_retry_3']
            report = deepcopy(old)
            report.update(display_exact_only=True, base_edition=view['edition'])
            report['metrics'].update(earned=deepcopy(metrics['overall']),
                overall=deepcopy(metrics['overall']), **deepcopy(metrics['category_metrics']))
            report['contributions'].update(deepcopy(metrics['category_contributions']))
            if 'leaf_contributions' in metrics:
                report['contributions'].update(deepcopy(metrics['leaf_contributions']))
            report['contributions']['written-argument'] = deepcopy(metrics['ordinary_contribution'])
            report['contributions']['written-argument']['display_exact_only'] = True
            report['submission_summary'] = dict(planned=view['counts']['scored_core']['deliveries'],
                active_final=None, forced_content=None, delivered=None,
                unknown_new_tasks=row['ordinary_coverage']['new_unknown'])
            if mode == 'partial':
                model['combined'] = deepcopy(report)
                model['retry']['combined'] = report
            else:
                model[mode] = {condition: deepcopy(report) for condition in model[mode]}
        model['answer_delivery'] = deepcopy(model['retry']['combined']['submission_summary'])
        if open_weight:
            model['ranking_values']={mode:published_value(selected_result(model,mode)['metrics']['earned']['exact'])
                for mode in data['score_modes']}
            model['ranking_complete_modes']=['strict'] if model['ranking_values']['strict'] is not None else []
    extras=[]
    if view.get('open_only_models'):
        brand=next(m for m in data['models'] if m['logo']['label']=='OpenAI')
        for index,row in enumerate(view['open_only_models']):
            model={key:deepcopy(brand[key]) for key in ('theme','logo','harness')}
            model.update(id=row['id'],label=row['label'],short_label=row['label'],
                display_order=len(data['models'])+index,local_component_only=True,
                presentation_eligibility=dict(ranked=True),harness_display_name='Codex CLI')
            for abbreviation,mode in local.MODES.items():
                report=dict(metrics=dict(open_problems=deepcopy(row['score_modes'][abbreviation])))
                if mode=='partial':model['retry']=dict(combined=report)
                else:model[mode]=dict(nonlogical_retry_3=report)
            extras.append(model)
    data['local_open_models']=extras
    groups = data['policy']['groups']

    def select_for_display(model, mode):
        metrics = selected_result(model, mode)['metrics']
        return dict(metrics={g['id']: _exact_only(metrics[g['id']]) for g in groups})

    data['category_leaderboards'] = category_rankings(data['models'], groups,
        result_selector=select_for_display)
    if extras:
        group=next(g for g in groups if g['id']=='open_problems')
        board=category_rankings([*data['models'],*extras],[group],result_selector=lambda m,mode:
            dict(metrics=dict(open_problems=_exact_only(selected_result(m,mode)['metrics']['open_problems']))))[0]
        data['category_leaderboards']=[board if g['id']=='open_problems' else g for g in data['category_leaderboards']]
    pending_machine_modes = {local.MODES[m] for m in pending_modes}
    for board in data['category_leaderboards']:
        for mode, rows in board['views'].items():
            for row in rows:
                if row['incomplete']:
                    row.update(value=None, rank=None)
                if board['id'] == 'open_problems' and mode in pending_machine_modes:
                    row['state'] = 'policy-pending'
    inherited_gap = deepcopy(data['chart_scenes']['gap-groups'])
    data['gap_diagnostics']['axis'] = deepcopy(inherited_gap['axis'])
    data['chart_scenes'] = chart_scenes(data)
    data['chart_scenes']['gap-groups'] = inherited_gap
    by_model = {m['id']: m for m in data['models']}
    for mid, modes in data['chart_scenes']['chart-groups']['bars'].items():
        for mode, bar in modes.items():
            metric = selected_result(by_model[mid], mode)['metrics']['earned']
            if metric['exact'] is None:
                bar.update(value=None, width=0, text='—')
    if open_weight:
        for modes in data['chart_scenes']['category-chart-groups-open_problems']['bars'].values():
            for mode in pending_modes:
                modes[local.MODES[mode]]['state'] = 'policy-pending'
    # Only this allowlist enters private browser data; no evaluator files/reasons.
    data['local_edition_preview'] = dict(source_edition=view['source_edition'],
        counts=deepcopy(view['counts']), candidate_calls=view.get('candidate_calls',0), open_problem_weight=open_weight,
        pending_score_modes=list(pending_modes),
        run_progress=deepcopy(view.get('run_progress')),
        cases=[deepcopy(c) for c in view['cases']],
        models=[dict(id=m['id'], common_written={a: deepcopy(v['common_written'])
            for a, v in m['modes'].items()}, open_problems=deepcopy(m['open_problems']))
            for m in view['models']]+[dict(id=m['id'],open_problems=deepcopy(m['open_problems']))
                for m in view.get('open_only_models',[])])
    return data


def _exact_only(metric):
    if metric['exact'] is not None:
        return metric
    return dict(metric, confirmed=None, complete=False,
        coverage=dict(metric['coverage'], adjudicated=0))


def _asset(destination, name, raw):
    digest = hashlib.sha256(raw).hexdigest()
    relative = 'assets/local/' + name + '.' + digest[:12] + '.js'
    _write(destination / relative, raw)
    return relative


def _write(path, raw):
    with NamedTemporaryFile(dir=path.parent, prefix='.' + path.name + '.', delete=False) as slot:
        temporary = Path(slot.name)
        try:
            slot.write(raw)
            slot.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def _initialize(dest, site, view):
    assets = dest / 'assets'
    if dest.exists():
        previous = local.parse((dest / 'private-view.json').read_bytes())
        local.need(previous.get('schema') == 'math-gauge.private-local-edition-view/v1'
            and previous.get('edition') == view['edition']
            and previous.get('source_edition') == view['source_edition']
            and previous.get('local_only') is True
            and not assets.is_symlink(), 'Output is not a matching generated private preview')
    else:
        dest.mkdir(parents=True)
        assets.mkdir()
        for name in ('versioned', 'data'):
            shutil.copytree(site / 'assets' / name, assets / name)
        for path in (site / 'assets').iterdir():
            if path.name not in ('versioned', 'data', 'local'):
                (assets / path.name).symlink_to(path, target_is_directory=path.is_dir())
        for name in ('models', 'downloads', 'method.html', 'cases'):
            target = site / name
            if target.exists():
                (dest / name).symlink_to(target, target_is_directory=target.is_dir())
    local_assets = assets / 'local'
    local.need(not local_assets.is_symlink(), 'Local asset directory cannot be a symlink')
    local_assets.mkdir(exist_ok=True)


def build(reg, roots, destination):
    view = local.project(reg, roots)
    dest = local.private_destination(roots, destination)
    public = Path(roots['public']).resolve()
    site = public / 'site'
    shell = (site / 'index.html').read_text()
    config = json.loads(CONFIG.search(shell)[2])
    local.need(view['source_edition'] in config['versions'], 'UI source edition unavailable')
    envelope = json.loads((site / 'data/editions' / view['source_edition'] / 'index.json').read_bytes())
    data = project_data(envelope['data'], view)
    envelope.update(edition=view['edition'], data=data)
    _initialize(dest, site, view)
    if view.get('open_problem_weight'):
        board = next(group for group in data['category_leaderboards'] if group['id'] == 'open_problems')
        markup = ''.join(render_category_board(dict(data,models=[*data['models'],*data.get('local_open_models',[])]),
            board, subcategories=False))
        category_template = '<template id="local-open-category-template">' + markup + '</template>'
        pattern = r'<template id="local-open-category-template">[\s\S]*?</template>'
        if re.search(pattern, shell):
            shell = re.sub(pattern, lambda match: category_template, shell, count=1)
        else:
            shell = shell.replace('</body>', category_template + '</body>', 1)
    scripts = []
    templates = public / 'scripts/templates'
    for address in config['scripts']:
        name = Path(address).name.split('.')[0]
        if name == 'local-edition-preview':
            continue
        template = templates / (name + '.js')
        scripts.append(_asset(dest, name, template.read_bytes()) if name in CONTROLLERS else address)
        if name == 'research-preview':
            scripts.append(_asset(dest, 'local-edition-preview',
                (templates / 'local-edition-preview.js').read_bytes()))
    config['scripts'] = scripts
    raw = local.encoded(envelope)
    digest = local.digest(raw)
    payload = 'assets/local/payload.' + digest + '.js'
    _write(dest / payload, b'window.MGEditionData(' + json.dumps(digest).encode() + b','
        + raw.replace(b'</', b'<\\/') + b');\n')
    def version_key(version):
        return tuple(map(int, version.split('.')))

    historical = sorted(config['versions'], key=version_key, reverse=True)
    # An older private preview has its own edition frame. Its source and aliases
    # in the public site retain their separate registration and payload identity.
    retained = {edition: config['versions'][edition] for edition in historical
                if version_key(edition) < version_key(view['edition'])
                and config['versions'][edition].get('source') != view['edition']}
    config.update(latest=view['edition'], versions={view['edition']: dict(key=digest,
        payload=payload, label=dict(zh=view['edition'], en=view['edition']),
        status=dict(zh='', en='')), **retained})
    config_raw = json.dumps(config, ensure_ascii=False).replace('</', '<\\/')
    shell = CONFIG.sub(lambda m: m[1] + config_raw + m[3], shell)
    loader = _asset(dest, 'edition-loader', edition_loader_source(templates).encode())
    shell = re.sub(r'assets/versioned/edition-loader\.[a-f0-9]+\.js', loader, shell)
    edition = dest / 'versions' / view['edition']
    downloads = edition / 'downloads'
    local.need(not (dest / 'versions').is_symlink() and not edition.is_symlink() and not downloads.is_symlink(),
        'Generated edition output cannot use a symlink')
    downloads.mkdir(parents=True, exist_ok=True)
    _write(edition / 'data.json', local.encoded(data))
    _write(dest / 'data.json', local.encoded(data))
    for model in data['models']:
        for abbreviation, mode in local.MODES.items():
            report = model['retry']['combined'] if mode == 'partial' else model[mode]['nonlogical_retry_3']
            suffix = '' if mode == 'partial' else '-' + mode
            for retry in ('', '-retry'):
                _write(downloads / (model['id'] + '-combined' + suffix + retry + '.json'),
                    local.encoded(dict(edition=view['edition'], local_only=True,
                        rank_eligible=report['metrics']['earned']['exact'] is not None,
                        model_id=model['id'], score_mode=abbreviation, report=report)))
    _write(dest / 'private-view.json', local.encoded(view))
    _write(dest / 'index.html', shell.encode('utf-8'))
    return dict(edition=view['edition'], models=len(view['models']), shared_ui=view['source_edition'],
        unknown_new_tasks=max((m['ordinary_coverage']['new_unknown'] for m in view['models']), default=0),
        open_problem_denominator=view['open_problem_denominator'],
        candidate_calls=0, rank_eligible=False)
