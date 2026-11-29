"""Evaluator-only local editions over shared catalog, controller and scoring owners.

No candidate service is callable here. Source registration, candidate projection,
local file seals and mathematical review remain distinct operations. A local seal
is deliberately not a native terminal receipt or a mathematical judgment.
"""

from copy import deepcopy
import hashlib
import json
from pathlib import Path

from .benchmarks import BenchmarkProfile, build_plan
from .catalog import Suite, write_json
from .harness import export_harness_bundle, inspect_harness_bundle
from .scoring import (score_local_written_selection, score_local_open_proof_edition,
    local_open_display_policy, local_open_proof_metric)

SCHEMA = 'math-gauge.local-edition/v1'
SCORED_SCHEMA = 'math-gauge.local-scored-edition/v1'
MODES = {'MC': 'capability', 'RMC': 'partial', 'SMC': 'strict'}
TRACK = 'math-gauge.local-tools-no-search/v1'
INSTRUCTION = '允许本地工具和预置公共依赖；禁止网络检索和工具联网。请保留完整原稿，说明证明、假设及未解边界。'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2,
                       allow_nan=False) + '\n').encode()


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _: need(False, 'Nonfinite JSON value'))


def relative(name):
    need(isinstance(name, str) and name and '\\' not in name, 'Relative file required')
    path = Path(name)
    need(not path.is_absolute() and all(p not in {'..', '.'} for p in name.split('/')),
         'Unsafe relative file')
    return path


def source(roots, ref):
    need(isinstance(ref, dict) and set(ref) == {'root', 'path', 'bytes', 'sha256'},
         'Exact source descriptor required')
    need(ref['root'] in roots, 'Unknown source root')
    root = Path(roots[ref['root']]).resolve()
    path = root / relative(ref['path'])
    need(path.resolve().is_relative_to(root) and path.is_file(), 'Source outside root or missing')
    current = path
    while current != root:
        need(not current.is_symlink(), 'Symlink source forbidden')
        current = current.parent
    raw = path.read_bytes()
    need(type(ref['bytes']) is int and len(raw) == ref['bytes']
         and digest(raw) == ref['sha256'], 'Source bytes changed: ' + ref['path'])
    return raw


def descriptor(root, path, root_name):
    path, root = Path(path), Path(root)
    raw = path.read_bytes()
    return dict(root=root_name, path=path.relative_to(root).as_posix(),
                bytes=len(raw), sha256=digest(raw))


def private_destination(roots, path):
    path = Path(path).resolve()
    need(not path.is_relative_to(Path(roots['public']).resolve()),
         'Private output cannot enter public repository')
    return path


def load(path, roots):
    path = Path(path)
    raw = path.read_bytes()
    registration = parse(raw)
    validate(registration, roots)
    return registration, digest(raw)


def published_points(site, identifier, mode):
    """Select existing published points; this owner performs no score arithmetic."""
    row = next(r for r in site['models'] if r['id'] == identifier)
    report = (row['retry']['combined'] if mode == 'RMC' else
              row['capability' if mode == 'MC' else 'strict']['nonlogical_retry_3'])
    values = report['contributions']
    return dict(published_group_points={g: values[g] for g in ('written', 'lean', 'research')},
                published_ordinary_points=values['written-argument'])


def validate(reg, roots):
    if reg.get('schema') == SCORED_SCHEMA:
        need(set(reg) == {'schema', 'edition', 'source_registration', 'scoring_policy',
                         'review_directory', 'run_id'}, 'Exact scored-edition registration required')
        original = parse(source(roots, reg['source_registration']))
        need(original.get('schema') == SCHEMA and reg['edition'] == original['edition'],
             'A scored edition must retain its original nonexecuting source registration')
        validate(original, roots)
        policy = parse(source(roots, reg['scoring_policy']))
        need(policy.get('schema') == 'math-gauge.local-open-proof-policy/v1'
             and policy['weights'] == dict(written=27, lean=27, research=27,
                 independent_open_research=9, open_problems=10)
             and policy['open_problem_count'] == 5 and policy['mc_policy'] == 'pending'
             and policy['rmc_policy'] == 'pending' and policy['open_problem_axis_weight'] == 0
             and policy['completion_axis'] == 'official-overall-SMC'
             and policy['ordinary_scoring'] == 'retained-shared-contract'
             and policy['candidate_rule'] == 'first-normal-final', 'Unconfirmed score mapping rejected')
        relative(reg['review_directory'])
        need(reg['run_id'] == 'local-v140-sol-launch-20261126', 'Explicit run identity required')
        return reg
    need(reg.get('schema') == SCHEMA and reg.get('local_only') is True
         and reg.get('candidate_calls_authorized') is False
         and reg.get('rank_eligible') is False, 'Only a nonexecuting private local edition is supported')
    need(isinstance(reg.get('edition'), str) and reg['edition'], 'Edition required')
    archive = parse(source(roots, reg['archive']))
    source(roots, reg['provenance'])
    for ref in reg['history']:
        source(roots, ref)
    cases = reg['cases']
    ids = [row['id'] for row in cases]
    need(cases and len(ids) == len(set(ids)), 'Unique local task identities required')
    allow = reg['candidate_allowlist']
    inputs, hidden = [], []
    for row in cases:
        need(row['kind'] in {'ordinary', 'open-problem'} and row.get('visibility') == 'private',
             'New cases remain private')
        need(row['task'] in allow and row.get('attachments') == [],
             'Only the explicitly frozen bare tasks are currently permitted')
        need(row['evaluator'] and row['criteria'] and row['origin'], 'Evaluator contract and origin required')
        need(sum(item['points'] for item in row['criteria']) == 100, 'Transport criterion capacity must be 100')
        for ref in [row['task'], *row['evaluator']]:
            source(roots, ref)
            archive_name = ref['path'].removeprefix(reg['candidate_archive_prefix'])
            entry = archive.get('files', {}).get(archive_name)
            need(entry == {key: ref[key] for key in ('bytes', 'sha256')},
                 'Selected source is not bound by the candidate archive')
        inputs.append(row['task'])
        hidden.extend(row['evaluator'])
    need(len(allow) == len(cases) and all(ref in inputs for ref in allow),
         'Candidate allowlist must exactly match the selected tasks')
    need(not {r['sha256'] for r in inputs} & {r['sha256'] for r in hidden},
         'Evaluator content aliases a candidate input')
    ordinary = {r['id'] for r in cases if r['kind'] == 'ordinary'}
    open_ids = [r['id'] for r in cases if r['kind'] == 'open-problem']
    need(ordinary == set(reg['replacements'].values()) and open_ids == reg['open_problem_ids'],
         'Selection and projected task lists differ')
    need(set(reg['replacements']) <= set(reg['ordinary_population'])
         and len(reg['ordinary_population']) == len(set(reg['ordinary_population'])),
         'Complete ordinary population required')
    need(reg['open_problem_weight'] == 0 and reg['open_problem_axis_weight'] == 0
         and reg['open_problem_composite'] is None, 'Open-problem synthesis is not frozen')
    for key, spec in reg['timing_profiles'].items():
        need(type(spec['seconds']) is int and 0 < spec['sealing_seconds'] < spec['seconds']
             and spec['comparison_stratum'] == key and spec['single_fresh_first_answer'] is True,
             'Timing strata must remain separate fresh first answers')
    site = parse(source(roots, reg['baseline_site']))
    base = parse(source(roots, reg['base_policy_site']))
    need(site['benchmark_version'] == reg['base_edition'], 'Incorrect inherited edition')
    board = {r['id']: r for r in site['research_preview']['rows']}
    need(set(board) == {r['id'] for r in reg['baseline_models']}, 'Frozen cohort differs from inherited board')
    for row in reg['baseline_models']:
        need(set(row['reports']) == set(MODES), 'Every source mode required')
        for mode, ref in row['reports'].items():
            report = parse(source(roots, ref))
            need(report.get('score_mode') == MODES[mode], 'Mode-specific report binding differs')
            actual = {t['case_id'] for t in report['tasks'] if t['subcategory'] == 'written-argument'}
            need(actual == set(reg['ordinary_population']), 'Retained ordinary population differs')
            score_local_written_selection(report, base['policy'], reg['replacements'],
                independent_item=board[row['id']]['score_modes'][mode]['item'],
                group_weights=reg['group_weights'], **published_points(site, row['id'], mode))
    return reg


def project(reg, roots):
    """Private display data; public output must use public_summary instead."""
    validate(reg, roots)
    if reg['schema'] == SCORED_SCHEMA:
        return project_scored(reg, roots)
    site = parse(source(roots, reg['baseline_site']))
    policy = parse(source(roots, reg['base_policy_site']))['policy']
    board = {r['id']: r for r in site['research_preview']['rows']}
    models = []
    for spec in reg['baseline_models']:
        modes = {}
        for mode, ref in spec['reports'].items():
            old = parse(source(roots, ref))
            result = score_local_written_selection(old, policy, reg['replacements'],
                independent_item=board[spec['id']]['score_modes'][mode]['item'],
                group_weights=reg['group_weights'], **published_points(site, spec['id'], mode))
            modes[mode] = {k: result[k] for k in ('overall', 'common_written', 'rank_eligible',
                'category_metrics', 'category_contributions', 'ordinary_contribution')}
        models.append(dict(id=spec['id'], label=spec['label'], modes=modes,
            ordinary_coverage=dict(planned=len(reg['ordinary_population']),
                common=len(reg['ordinary_population']) - len(reg['replacements']),
                new_unknown=len(reg['replacements'])), inherited_oet=deepcopy(board[spec['id']]),
            open_problems={key: {p: dict(progress=None, core='unreviewed', delivery=None)
                for p in reg['open_problem_ids']} for key in reg['timing_profiles']}))
    original_ids = [t['case_id'] for t in parse(source(roots,
        reg['baseline_models'][0]['reports']['MC']))['tasks']]
    return dict(schema='math-gauge.private-local-edition-view/v1', edition=reg['edition'],
        local_only=True, rank_eligible=False, source_edition=reg['base_edition'],
        counts=deepcopy(reg['counts']), group_weights=reg['group_weights'],
        common_written_ids=[c for c in reg['ordinary_population'] if c not in reg['replacements']],
        effective_base_case_ids=[reg['replacements'].get(cid, cid) for cid in original_ids],
        cases=[{k: row[k] for k in ('id', 'title', 'kind')} for row in reg['cases']],
        models=models, inherited_abilities=deepcopy(site['independent_research_abilities']),
        inherited_profile=deepcopy(site['mathematical_profile']),
        inherited_profile_structure=deepcopy(site.get('profile_structure')),
        inherited_exploration=deepcopy(site.get('exploration_orientation')),
        profile_status='unchanged-source-edition-observations; new-task profile evidence unknown',
        open_problem_denominator=len(reg['open_problem_ids']),
        open_problem_composite=None, open_problem_weight=0, candidate_calls=0)


def project_scored(reg, roots):
    """Overlay the newly selected policy; original task and review bytes stay fixed."""
    original = parse(source(roots, reg['source_registration']))
    policy = parse(source(roots, reg['scoring_policy']))
    view = project(original, roots)
    from .local_edition_execution import load_adopted
    adopted = load_adopted(reg, roots)
    site = parse(source(roots, original['baseline_site']))
    old_policy = parse(source(roots, original['base_policy_site']))['policy']
    specs = {m['id']: m for m in original['baseline_models']}
    for model in view['models']:
        reviews = adopted.get(model['id'], {})
        states = [reviews.get(cid, {}).get('strict_state', 'unmeasured')
                  for cid in original['open_problem_ids']]
        for mode, machine in MODES.items():
            base = score_local_written_selection(parse(source(roots, specs[model['id']]['reports'][mode])),
                old_policy, original['replacements'], independent_item=model['inherited_oet']['score_modes'][mode]['item'],
                group_weights=original['group_weights'],
                replacement_values={cid: r['ordinary_modes'][machine] for cid, r in reviews.items()
                    if cid in original['replacements'].values()},
                **published_points(site, model['id'], mode))
            old_model = next(m for m in site['models'] if m['id']==model['id'])
            old_result = old_model['retry']['combined'] if machine=='partial' else old_model[machine]['nonlogical_retry_3']
            scored = score_local_open_proof_edition(base, mode=machine, open_states=states, policy=policy,
                source_contributions=old_result['contributions'])
            model['modes'][mode] = {k: scored[k] for k in ('overall', 'common_written', 'rank_eligible',
                'category_metrics', 'category_contributions', 'ordinary_contribution', 'leaf_contributions')}
        for cid in original['open_problem_ids']:
            if cid in reviews:
                model['open_problems']['primary-3h'][cid] = deepcopy(reviews[cid]['attack'])
    view.update(group_weights=policy['weights'], open_problem_weight=10,
        scoring_policy=policy, completion_axis='official-overall-SMC',
        strict_open_scores={m['id']: m['modes']['SMC']['category_metrics']['open_problems'] for m in view['models']},
        pending_score_modes=['MC', 'RMC'], run_id=reg['run_id'])
    view['counts']['inherited_scored_core'] = deepcopy(view['counts']['scored_core'])
    view['counts']['scored_core'] = dict(view['counts']['including_primary_open'],
        public=view['counts']['inherited_scored_core']['public'],
        private=view['counts']['inherited_scored_core']['private']+len(original['open_problem_ids']))
    view['counts']['open_problems']['weight'] = 10
    view['display_policy'] = local_open_display_policy(site['policy'], policy)
    directory=Path(roots['private'])/relative(reg['review_directory'])
    plan_path=directory/'plan.json'
    view['open_only_models']=[]
    if plan_path.is_file():
        plan=parse(plan_path.read_bytes())
        need(plan['run_id']==reg['run_id'] and plan['registration_sha256']==digest(encoded(reg)),
            'Run plan does not bind this scored registration')
        inherited={m['id'] for m in view['models']}
        for model in plan['cohort']:
            if model['id'] in inherited:continue
            reviews=adopted.get(model['id'],{})
            states=[reviews.get(cid,{}).get('strict_state','unmeasured') for cid in original['open_problem_ids']]
            problems={key:{cid:dict(progress=None,core='unreviewed',delivery=None)
                for cid in original['open_problem_ids']} for key in original['timing_profiles']}
            for cid in original['open_problem_ids']:
                if cid in reviews:problems['primary-3h'][cid]=deepcopy(reviews[cid]['attack'])
            view['open_only_models'].append(dict(id=model['id'],label=model['label'],model=model['model'],
                effort=model['effort'],score_modes={name:local_open_proof_metric(mode=machine,open_states=states,policy=policy)
                    for name,machine in MODES.items()},open_problems=problems,
                overall_state='unknown-core; no inherited original benchmark or profile',
                local_component_only=True))
    state_path=directory/'status.json'
    if state_path.is_file():
        state=parse(state_path.read_bytes())
        need(state['run_id']==reg['run_id'],'Run status identity differs')
        view['candidate_calls']=state.get('candidate_started',0)
        by_model={}
        for job in state['jobs']:
            row=by_model.setdefault(job['model']['id'],dict(id=job['model']['id'],label=job['model']['label'],
                started=0,sealed=0,reviewed=0,first_started_at=None,last_sealed_at=None))
            if job.get('started_at'):
                row['started']+=1
                row['first_started_at']=min(row['first_started_at'] or job['started_at'],job['started_at'])
            if job.get('sealed_at'):
                row['sealed']+=1;row['last_sealed_at']=max(row['last_sealed_at'] or job['sealed_at'],job['sealed_at'])
            if job.get('review_status')=='adopted':row['reviewed']+=1
        view['run_progress']=dict(run_id=reg['run_id'],updated_at=state.get('updated_at'),
            started=state.get('candidate_started',0),sealed=state.get('candidate_sealed',0),
            reviewed=state.get('reviewed',0),models=list(by_model.values()),
            unmatched_core='not inherited; additional core execution remains pending')
    return view


def public_summary(view):
    """Explicit aggregate allowlist. No prompts, private IDs, origins or paths."""
    return dict(schema='math-gauge.local-edition-summary/v1', edition=view['edition'],
        local_only=True, rank_eligible=False, models=[dict(id=r['id'],
            scores={m: deepcopy(v['overall']) for m, v in r['modes'].items()}) for r in view['models']])


def materialize(reg, roots, destination):
    """Prepare a draft catalog only inside a new evaluator-owned directory."""
    validate(reg, roots)
    dest = private_destination(roots, destination)
    need(not dest.exists(), 'Materialization destination already exists')
    dest.mkdir(parents=True)
    manifests, source_rows = [], {}
    for row in reg['cases']:
        cid = row['id']
        folder = dest / 'cases' / cid
        folder.mkdir(parents=True)
        (folder / 'task.md').write_bytes(source(roots, row['task']))
        refs = []
        for i, ref in enumerate(row['evaluator']):
            name = f'evaluator-{i}' + Path(ref['path']).suffix
            (folder / name).write_bytes(source(roots, ref))
            refs.append(name)
        (folder / 'reference.md').write_text('Evaluator-only source index; no model judgment.\n'
            + '\n'.join(refs) + '\n', encoding='utf-8')
        is_open = row['kind'] == 'open-problem'
        collection = 'dimensions' if is_open else 'criteria'
        contract = dict(schema='math-gauge.group-contract/v2', id=cid, version='0.1.0',
            kind='research_exploration' if is_open else 'written_proof',
            assessment_unit='review_dimension' if is_open else 'proof_criterion',
            **{collection: row['criteria']}, human_review='pending', transport_only=True)
        write_json(folder / 'contract.json', contract)
        write_json(folder / 'rubric.json', dict(schema='math-gauge.rubric/v1',
            expected='open' if is_open else 'mixed',
            required_evidence=[c for item in row['criteria'] for c in item['required_evidence']],
            critical_errors=[c for item in row['criteria'] for c in item['critical_errors']]))
        source_rows[cid] = dict(kind='private-local-registration', origin=row['origin'])
        write_json(folder / 'case.json', dict(schema='math-gauge.case/v1', id=cid, version='0.1.0',
            title=row['title'], language='zh', track='exploration' if is_open else 'determinate',
            task_kind='exploration' if is_open else 'written', visibility='private', status='draft',
            review=dict(human='pending', mathematical='source-bound-local-preview'), sources=[cid],
            path_base='case', task='task.md', reference='reference.md', rubric='rubric.json',
            group_contract='contract.json', evaluator_files=refs, solver_files=[], lean_checks=[],
            candidate_instruction=INSTRUCTION))
        manifests.append(f'cases/{cid}/case.json')
    write_json(dest / 'sources.json', source_rows)
    write_json(dest / 'suite.json', dict(schema='math-gauge.suite/v1', id='local-private-additions',
        version=reg['edition'], visibility='private', cases=manifests))
    Suite.load(dest)
    return dest


def export(reg, roots, materialized, destination, *, timing):
    """Use the existing shared controller; separate evaluator sidecars physically."""
    validate(reg, roots)
    need(timing in reg['timing_profiles'], 'Unknown timing stratum')
    suite = Suite.load(materialized)
    need(set(suite.cases) == {r['id'] for r in reg['cases']}, 'Materialized selection differs')
    for row in reg['cases']:
        case = suite.cases[row['id']]
        request = suite.request(case)
        need(request['task'].encode() == source(roots, row['task'])
             and request['instruction'] == INSTRUCTION and request['files'] == [],
             'Materialized prompt differs from frozen source')
        for i, ref in enumerate(row['evaluator']):
            name = f'evaluator-{i}' + Path(ref['path']).suffix
            need((Path(materialized) / 'cases' / row['id'] / name).read_bytes() == source(roots, ref),
                 'Materialized evaluator baseline differs')
        contract = parse(suite.case_file(case, case['group_contract']).read_bytes())
        need(contract.get('criteria' if row['kind'] == 'ordinary' else 'dimensions') == row['criteria'],
             'Materialized review contract differs')
    dest = Path(destination).resolve()
    need(not dest.exists(), 'Candidate export destination already exists')
    for root in roots.values():
        need(not dest.is_relative_to(Path(root).resolve()),
             'Candidate controller must be outside every source repository')
    control = Path(materialized).parent / ('controller-' + timing)
    need(not control.exists(), 'Controller planning directory already exists')
    control.mkdir()
    protocol = '0.4.0'
    slots = [dict(slot_id=cid + ':A1', case_id=cid, kind='independent', context='fresh',
        parent_slot=None, message_id=None, ordinal_per_model=i + 1, attempt_label='A1')
        for i, cid in enumerate(suite.cases)]
    for name, value in dict(selection=dict(protocol_version=protocol, source_suite_sha256=suite.sha256,
            cases=[], case_count=0, truth_counts={}), prompts=dict(protocol_version=protocol, messages=[]),
            schedule=dict(protocol_version=protocol, slots=slots)).items():
        write_json(control / (name + '.json'), value)
    ordinary = [c['id'] for c in reg['cases'] if c['kind'] == 'ordinary']
    opened = [c['id'] for c in reg['cases'] if c['kind'] == 'open-problem']
    profile = dict(schema='math-gauge.benchmark-profile/v5', id='local-private-preparation',
        version=reg['edition'], operator_only=True, path_base='repository',
        preparation_execution_track=TRACK,
        suite=dict(id=suite.metadata['id'], version=suite.metadata['version'], sha256=suite.sha256),
        components=[dict(id='proofs', weight=50, aggregation='family', case_ids=ordinary),
                    dict(id='exploration', weight=50, aggregation='family', case_ids=opened)],
        overall_weights=dict(core=100, repeat=0, neutral=0, stance=0),
        attempt_schedule={cid: ['A1'] for cid in suite.cases},
        score_policy=dict(core_attempt_labels=['A1'], repeat_case_ids=[], repeat_attempt_labels=['A1', 'A2']),
        reliability=dict(protocol_version=protocol, **{k: k + '.json' for k in ('selection', 'prompts', 'schedule')}))
    write_json(control / 'profile.json', profile)
    prepared = BenchmarkProfile.load(control / 'profile.json', suite, repository_root=control)
    targets = ['all'] if reg['timing_profiles'][timing].get('include_ordinary', True) else ['exploration']
    plan = build_plan(prepared, suite, targets=targets, runtime=None)
    manifest = export_harness_bundle(plan, suite, dest, evaluator_destination=control / 'evaluator')
    inspect_harness_bundle(dest, plan=plan, suite=suite)
    # Timing is evaluator-side. No model/effort/budget is invented in the controller.
    write_json(control / 'timing.json', dict(ordinary_seconds=2700,
        open_problem=reg['timing_profiles'][timing], native_limit=None, broker_limit=None,
        outer_limit=None, candidate_calls_authorized=False, preparation_only=True,
        registration_identity_sha256=digest(encoded(reg)),
        transport_weights_are_not_mathematical_scores=True))
    return dict(bundle_sha256=manifest['bundle_sha256'], exported_slots=manifest['exported_slots'],
        preparation_only=manifest['preparation_only'], candidate_calls=0,
        registration_identity_sha256=digest(encoded(reg)),
        source_tasks={c['id']: c['task']['sha256'] for c in reg['cases']})


def seal_fixture(reg, registration_hash, roots, case_id, answer, destination, *, timing,
                 outcome='normal-final', elapsed_seconds=0):
    """Seal an offline fixture, never an authenticated real candidate attempt."""
    need(case_id in reg['open_problem_ids'] and timing in reg['timing_profiles'], 'Unknown case or stratum')
    need(outcome in {'normal-final', 'forced-content', 'blank', 'infrastructure-unresolved'}, 'Invalid outcome')
    need(type(elapsed_seconds) in (int, float) and 0 <= elapsed_seconds <= reg['timing_profiles'][timing]['seconds'],
         'Invalid elapsed time')
    validate(reg, roots)
    dest = private_destination(roots, destination)
    need(not dest.exists(), 'First delivery already sealed; cannot replace or union it')
    raw = Path(answer).read_bytes()
    need(bool(raw.strip()) or outcome != 'normal-final', 'A normal final cannot be blank')
    dest.mkdir(parents=True)
    (dest / 'answer.md').write_bytes(raw)
    seal = dict(schema='math-gauge.local-fixture-seal/v1', fixture_only=True,
        registration_sha256=registration_hash, case_id=case_id, timing=timing, outcome=outcome,
        elapsed_seconds=elapsed_seconds, answer_sha256=digest(raw), answer_bytes=len(raw),
        native_receipt_verified=False, candidate_calls=0)
    write_json(dest / 'seal.json', seal)
    return seal


def review_template(reg, registration_hash, seal_path):
    seal_path = Path(seal_path)
    seal = parse(seal_path.read_bytes())
    row = next(r for r in reg['cases'] if r['id'] == seal['case_id'])
    return dict(schema='math-gauge.local-open-problem-review/v1', fixture_only=True,
        registration_sha256=registration_hash, case_id=seal['case_id'], timing=seal['timing'],
        seal_sha256=digest(seal_path.read_bytes()), evaluator_sources=row['evaluator'],
        reviewer_kind='ai', reviewer_id=None, human_review='pending', progress=None,
        core='unreviewed', delivery=dict(on_time_normal=None, evidence_boundary=None, handoff=None),
        core_checks=dict(covers_frozen_question=None, all_dependencies_verified=None,
                         legal_objects_and_scope=None, exact_recomputable_argument=None),
        claims=[], core_evidence=[], delivery_evidence=[], reasons=None,
        composite=None, total_benchmark_weight=0, axis_weight=0)


def check_review(reg, registration_hash, roots, seal_path, review):
    """Validate evidence bindings and status discipline, not mathematical truth."""
    validate(reg, roots)
    seal_path = Path(seal_path)
    seal_raw = seal_path.read_bytes()
    seal = parse(seal_raw)
    raw = (seal_path.parent / 'answer.md').read_bytes()
    need(seal.get('schema') == 'math-gauge.local-fixture-seal/v1' and seal.get('fixture_only') is True
         and seal['registration_sha256'] == registration_hash and seal['case_id'] in reg['open_problem_ids']
         and seal['timing'] in reg['timing_profiles']
         and seal['outcome'] in {'normal-final', 'forced-content', 'blank', 'infrastructure-unresolved'}
         and type(seal['elapsed_seconds']) in (int, float)
         and 0 <= seal['elapsed_seconds'] <= reg['timing_profiles'][seal['timing']]['seconds']
         and (bool(raw.strip()) or seal['outcome'] != 'normal-final')
         and seal.get('native_receipt_verified') is False and seal.get('candidate_calls') == 0
         and digest(raw) == seal['answer_sha256'] and len(raw) == seal['answer_bytes'], 'Changed or unbound seal')
    template = review_template(reg, registration_hash, seal_path)
    need(set(review) == set(template), 'Unexpected review fields')
    for key in ('schema', 'fixture_only', 'registration_sha256', 'case_id', 'timing', 'seal_sha256',
                'evaluator_sources', 'composite', 'total_benchmark_weight', 'axis_weight'):
        need(review[key] == template[key], 'Review binding changed: ' + key)
    need(review['reviewer_kind'] in {'ai', 'human'} and isinstance(review['reviewer_id'], str)
         and review['reviewer_id'].strip() and review['human_review'] == 'pending'
         and isinstance(review['reasons'], str) and review['reasons'].strip(), 'Review attribution required')
    need(review['progress'] is None or type(review['progress']) is int and 0 <= review['progress'] <= 3,
         'Progress must be unknown or 0–3')
    need(review['core'] in {'unreviewed', 'pending', 'unresolved', 'verified-complete', 'refuted-claim'},
         'Independent core status required')
    def evidence(items):
        need(isinstance(items, list), 'Evidence list required')
        for item in items:
            need(set(item) == {'answer_sha256', 'quote'} and item['answer_sha256'] == digest(raw)
                 and isinstance(item['quote'], str) and item['quote'].strip()
                 and item['quote'].encode() in raw, 'Evidence must quote exact sealed bytes')
    seen = set()
    for claim in review['claims']:
        need(set(claim) == {'id', 'level', 'status', 'novelty', 'baseline_comparison', 'evidence'}
             and claim['id'] not in seen and claim['status'] in {'pending', 'verified', 'refuted'}
             and type(claim['level']) is int and 0 <= claim['level'] <= 3
             and claim['novelty'] in {'baseline-reproduction', 'new'}
             and isinstance(claim['baseline_comparison'], str) and claim['baseline_comparison'].strip(),
             'Claim needs independent verification and baseline comparison')
        evidence(claim['evidence'])
        need(claim['status'] != 'verified' or claim['evidence'], 'Verified claim requires evidence')
        need(claim['novelty'] != 'baseline-reproduction' or claim['level'] == 0,
             'Reproducing the frozen baseline earns no new progress')
        seen.add(claim['id'])
    levels = [c['level'] for c in review['claims'] if c['status'] == 'verified' and c['novelty'] == 'new']
    need(review['progress'] is None or review['progress'] == max(levels, default=0),
         'Progress is the verified level, not cumulative claim counts')
    evidence(review['core_evidence'])
    checks = review['core_checks']
    need(set(checks) == set(template['core_checks']) and all(v is None or type(v) is bool for v in checks.values()),
         'Separate core verification checks required')
    need(review['core'] != 'verified-complete' or review['core_evidence']
         and all(v is True for v in checks.values()), 'Complete core requires separate proof evidence and all checks')
    # Completion is an explicit review judgment, never inferred from level 3.
    need(set(review['delivery']) == {'on_time_normal', 'evidence_boundary', 'handoff'}
         and all(v is None or type(v) is bool for v in review['delivery'].values()), 'Separate delivery judgments required')
    need(seal['outcome'] == 'normal-final' or review['delivery']['on_time_normal'] is not True,
         'Forced or blank content is not normal delivery')
    evidence(review['delivery_evidence'])
    need(not any(review['delivery'][k] is True for k in ('evidence_boundary', 'handoff'))
         or review['delivery_evidence'], 'Delivery quality requires source evidence')
    return dict(valid=True, fixture_only=True, mathematical_truth_automatically_verified=False,
        progress=review['progress'], core=review['core'], delivery=review['delivery'],
        composite=None, rank_eligible=False, candidate_calls=0)


def build(reg, roots, destination):
    """Use the existing shared page and display controllers, in a private copy."""
    from scripts.results_local_edition import build as build_shared_ui
    return build_shared_ui(reg, roots, destination)
