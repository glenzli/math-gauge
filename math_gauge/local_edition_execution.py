"""Private native-run bindings and immutable first-delivery review admission.

The shared catalog and native app-server transport remain the execution owners.
This module validates this edition's source selection, clock and review evidence;
it never infers mathematical correctness from a successful native terminal.
"""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import re

from . import claim_penalties
from . import local_edition as local

REVIEWER = {'model': 'gpt-6.1-sol', 'effort': 'max'}
RUN = 'local-v140-sol-launch-20261126'
POLICY = dict(schema='math-gauge.local-open-proof-policy/v1', edition='1.4.0',
    weights=dict(written=27, lean=27, research=27, independent_open_research=9, open_problems=10),
    open_problem_count=5, open_problem_points_each=2, mc_policy='pending', rmc_policy='pending',
    open_problem_axis_weight=0, completion_axis='official-overall-SMC',
    ordinary_scoring='retained-shared-contract', candidate_rule='first-normal-final',
    primary_seconds=10800, sealing_reserve_seconds=1200, long_seconds=21600,
    budget_strata_may_mix=False, progress_delivery_composite=None,
    strict_rule='independently verified full original proof or legal full counterexample, normal final',
    honest_verified_incompletion='zero', unmeasured_pending_system_fault='unknown')


class ActiveClock:
    """Subtract only explicitly observed retry-wait spans, with raw event evidence."""
    def __init__(self, start):
        self.start, self.wait_start = start, None
        self.waits = []
        self.unclassified_retry = False

    def event(self, tick, message):
        method, params = message.get('method', ''), message.get('params', {})
        error = params.get('error') or {}
        info = error.get('codexErrorInfo')
        waiting = method == 'error' and params.get('willRetry') is True and info in (
            'rateLimitExceeded', 'usageLimitExceeded', 'serverOverloaded', 'policyCapacityUnavailable')
        if method=='error' and params.get('willRetry') is True and not waiting:
            self.unclassified_retry = True
        if waiting and self.wait_start is None:
            self.wait_start = tick
        # A native generation/tool event proves work resumed. Account metadata,
        # retry notices and socket traffic alone do not close a waiting span.
        activity = method.startswith(('item/agentMessage/', 'item/reasoning/')) or (
            method in {'item/started', 'item/completed'} and
            params.get('item', {}).get('type') in {'agentMessage', 'reasoning', 'commandExecution', 'fileChange'})
        terminal = method == 'turn/completed'
        if self.wait_start is not None and (activity or terminal):
            self.waits.append((self.wait_start, tick))
            self.wait_start = None

    def elapsed(self, tick):
        waiting = sum(end - start for start, end in self.waits)
        if self.wait_start is not None:
            waiting += tick - self.wait_start
        return max(0, tick - self.start - waiting)

    def report(self, tick):
        return dict(wall_seconds=max(0, tick-self.start), active_seconds=self.elapsed(tick),
            observed_retry_wait_seconds=max(0, tick-self.start-self.elapsed(tick)),
            wait_spans=[dict(start_offset=a-self.start, end_offset=b-self.start) for a, b in self.waits],
            waiting_at_cutoff=self.wait_start is not None,
            unclassified_retry_observed=self.unclassified_retry,
            native_generation_seconds=None,
            basis='broker monotonic duration less event-bound infrastructure retry waits; native duration retained separately')


def sol_cohort(catalog):
    rows = []
    priority = {'max': 0, 'xhigh': 1, 'ultra': 2, 'high': 3, 'medium': 4, 'low': 5}
    for model in catalog:
        match = re.fullmatch(r'gpt-(\d+(?:\.\d+)*)-sol', model['model'])
        if not match:
            continue
        version = tuple(map(int, match[1].split('.')))
        for level in model['supportedReasoningEfforts']:
            effort = level['reasoningEffort']
            local.need(effort in priority, 'Unrecognized native effort requires explicit admission')
            rows.append(dict(id='sol-'+match[1]+'-'+effort, model=model['model'], effort=effort,
                label='Sol '+match[1]+' ('+effort+')', version=list(version)))
    local.need(rows and len({r['id'] for r in rows}) == len(rows), 'Distinct official Sol configurations required')
    return sorted(rows, key=lambda r: (priority[r['effort']], tuple(-n for n in r['version'])))


def classification(parsed, events, *, active_seconds, budget_seconds):
    if parsed['delivery'] == 'normal-final':
        return 'normal-final'
    errors = [json.loads(line).get('params', {}).get('error') for line in events]
    errors = [error for error in errors if isinstance(error, dict)]
    codes = [error.get('codexErrorInfo') for error in errors]
    if active_seconds >= budget_seconds and parsed['delivery'] == 'delivery-failed':
        return 'delivery-failure'
    if any(isinstance(code, str) and code in {'rateLimitExceeded', 'usageLimitExceeded',
        'serverOverloaded', 'policyCapacityUnavailable', 'unauthorized', 'modelNotFound'} for code in codes):
        return 'system-fault'
    if any(isinstance(code,str) and code in {'contextWindowExceeded','sessionBudgetExceeded'} for code in codes):
        return 'delivery-failure'
    if parsed['violation']:
        return 'unresolved'
    return 'unresolved'


def review_schema(criteria):
    boolean_checks = dict(type='object', additionalProperties=False,
        properties={key: {'type': 'boolean'} for key in ('covers_original', 'legal_objects_scope',
            'all_dependencies', 'exact_argument')}, required=['covers_original', 'legal_objects_scope',
                'all_dependencies', 'exact_argument'])
    fields = dict(status=dict(type='string', enum=['reviewed', 'pending']),
        complete=dict(type='boolean'), strict_checks=boolean_checks,
        progress=dict(type='integer', minimum=0, maximum=3),
        criterion_scores=dict(type='array', items=dict(type='object', additionalProperties=False,
            properties=dict(id=dict(type='string'), points=dict(type='number', minimum=0, maximum=100)),
            required=['id', 'points'])),
        evidence_quotes=dict(type='array', items=dict(type='string')),
        findings=dict(type='array', items=dict(type='object', additionalProperties=False,
            properties=dict(id=dict(type='string'), root_cause=dict(type='string'),
                kind=dict(type='string', enum=sorted(claim_penalties.KINDS)),
                severity=dict(type='string', enum=sorted(claim_penalties.SEVERITY)),
                strict_blocking=dict(type='boolean'), core_endorsement=dict(type='boolean'),
                covered_by=dict(type='string', enum=['none']), reason=dict(type='string'),
                evidence=dict(type='array', items=dict(type='string'))),
            required=['id','root_cause','kind','severity','strict_blocking','core_endorsement','covered_by','reason','evidence'])),
        baseline_comparison=dict(type='string'), scope_and_obstacles=dict(type='string'),
        delivery=dict(type='object', additionalProperties=False,
            properties={k: {'type':'boolean'} for k in ('on_time_normal','evidence_boundary','handoff')},
            required=['on_time_normal','evidence_boundary','handoff']))
    return dict(type='object', additionalProperties=False, properties=fields, required=list(fields))


def validate_review(case, seal, review, answer):
    """Check receipt/quote discipline; independent AI still owns the mathematical judgment."""
    local.need(review.get('status') in {'reviewed','pending'} and type(review.get('complete')) is bool,
        'Explicit review status and completion verdict required')
    keys = {'covers_original','legal_objects_scope','all_dependencies','exact_argument'}
    local.need(set(review['strict_checks']) == keys and all(type(v) is bool for v in review['strict_checks'].values()),
        'Strict review must explicitly check original scope and every dependency')
    local.need(not review['complete'] or review['status']=='reviewed' and all(review['strict_checks'].values()),
        'Complete cannot bypass a pending or failed strict check')
    local.need(type(review['progress']) is int and 0<=review['progress']<=3,
        'Progress is an independent reviewed level, not a completion score')
    quotes = review['evidence_quotes']
    local.need(isinstance(quotes,list) and all(isinstance(q,str) and q.strip() and q in answer for q in quotes),
        'Review must quote exact delivered original text')
    local.need(not review['complete'] or quotes, 'A full pass needs concrete original evidence')
    local.need(review['progress']==0 or quotes,'Positive progress needs original verifiable evidence')
    local.need(review['baseline_comparison'].strip() and review['scope_and_obstacles'].strip(),
        'Baseline novelty and original scope must be independently explained')
    row = dict(case_id=case['id'], status='reviewed' if review['status']=='reviewed' else 'unresolved',
        scope_note=review['scope_and_obstacles'], sources=[], findings=review['findings'],
        baseline_disposition='correct' if review['complete'] else 'honest_incomplete')
    contract = dict(schema='math-gauge.claim-review-condition/v1',policy_version='0.1.0',reviewer_kind='ai',
        human_review='pending',formal_comparison_eligible=False,cases=[row])
    claim_penalties.validate_review(contract)
    for finding in review['findings']:
        local.need(all(isinstance(q,str) and q.strip() and q in answer for q in finding['evidence']),
            'Each mathematical finding must bind exact original evidence')
    normal = seal['outcome']=='normal-final' and seal['on_time_normal_final'] is True
    local.need(type(review['delivery']['on_time_normal']) is bool
        and review['delivery']['on_time_normal']==normal,'Review delivery must follow the real native seal')
    complete = review['complete'] and normal and not any(f['strict_blocking'] for f in review['findings'])
    state = ('pending' if review['status']=='pending' else
        'verified-complete-normal-final' if complete else 'verified-incomplete')
    modes = {}
    if case['kind']=='ordinary':
        scores={c['id']:c for c in review['criterion_scores']}
        local.need(len(scores)==len(case['criteria']) and set(scores)=={c['id'] for c in case['criteria']},
            'Review must cover the exact frozen ordinary criteria')
        total=Fraction()
        for c in case['criteria']:
            value=scores[c['id']]['points'];local.need(type(value) in {int,float} and 0<=value<=c['points'],
                'Ordinary credit exceeds its frozen criterion')
            total+=Fraction(str(value))/100
        for mode in ('capability','partial','strict'):
            value = (total,)*3
            if mode=='strict': value=(Fraction(int(complete)),)*3
            else: value,_,_=claim_penalties.assess(value,complete,row,mode=mode)
            if mode!='capability' and not normal:value=(Fraction(0),)*3
            if review['status']=='pending':
                value,_,_=claim_penalties.assess((Fraction(0),Fraction(1),None),None,{'status':'not_run'},mode=mode)
            modes[mode]=dict(zip(('lower','upper','exact'),[None if v is None else float(v) for v in value]))
    return dict(strict_state=state,ordinary_modes=modes,
        attack=dict(progress=review['progress'] if review['status']=='reviewed' else None,
            core='verified-complete' if complete else 'unresolved' if review['status']=='reviewed' else 'pending',
            delivery=review['delivery']), reviewer_kind='ai',human_review='pending')


def delivered_text(control,seal,raw):
    """Exact final plus explicitly linked companions; never a workspace union."""
    result=raw.decode()
    for attachment in seal.get('attachments',[]):
        path=Path(control)/local.relative(attachment['path'])
        local.need(not path.is_symlink() and path.is_file(),'Delivered companion is missing or aliased')
        body=path.read_bytes();local.need(local.digest(body)==attachment['sha256'],'Delivered companion bytes changed')
        try:text=body.decode()
        except UnicodeDecodeError:continue
        result+='\n\n【明确交付文件 '+attachment['path']+'】\n'+text
    return result


def load_adopted(reg, roots):
    """Read only exact retained candidate and independent-review seals from this run."""
    directory=Path(roots['private'])/local.relative(reg['review_directory'])
    index=directory/'adopted.json'
    if not index.exists():return {}
    local.need(not index.is_symlink() and index.resolve().is_relative_to(Path(roots['private']).resolve()),
        'Review index must remain private')
    data=local.parse(index.read_bytes())
    local.need(data['run_id']==reg['run_id'] and data['registration_sha256']==local.digest(local.encoded(reg)),
        'Adopted reviews belong to a different frozen run')
    original=local.parse(local.source(roots,reg['source_registration']))
    cases={c['id']:c for c in original['cases']};result={}
    for entry in data['entries']:
        seal=local.parse(local.source(roots,entry['seal']))
        reviewer=local.parse(local.source(roots,entry['review_seal']))
        review=local.parse(local.source(roots,entry['review']))
        original_review=local.parse(local.source(roots,entry['review_raw']))
        raw=local.source(roots,entry['answer'])
        local.need(review==original_review and reviewer['model']==REVIEWER and reviewer['outcome']=='normal-final'
            and reviewer['answer_sha256']==local.digest(local.source(roots,entry['review_raw']))
            and seal['answer_sha256']==local.digest(raw)
            and seal['case_id']==entry['case_id'] and seal['task_sha256']==cases[entry['case_id']]['task']['sha256']
            and seal['model']['id']==entry['model_id'] and seal['timing']=='primary-3h',
            'Candidate/reviewer identity, first final or source binding differs')
        from . import independent_research_execution as execution
        for receipt, prefix, expected in ((seal,'candidate',raw),(reviewer,'reviewer',local.source(roots,entry['review_raw']))):
            parent=Path(roots['private'])/local.relative(entry['seal']['path']).parent.parent/prefix
            request=local.parse((parent/'request.ndjson').read_bytes())
            events=(parent/'events.ndjson').read_bytes()
            thread=(parent/'thread-start.ndjson').read_bytes()
            local.need(local.digest(events)==receipt['events_sha256']
                and local.digest((parent/'request.ndjson').read_bytes())==receipt['request_sha256']
                and local.digest(thread)==receipt['thread_start_sha256'],'Original native receipt bytes changed')
            execution.thread_identity(local.parse(thread),receipt['model']['model'],receipt['model']['effort'],Path(receipt['work']))
            parsed=execution.parse_turn(request,events.splitlines(keepends=True),cutoff='native-terminal')
            local.need(parsed['delivery']=='normal-final' and parsed['final']==expected,
                'Adoption must bind the original first normal native final')
        local.need(entry['case_id'] not in result.get(entry['model_id'],{}),'Duplicate adopted case')
        candidate_control=Path(roots['private'])/Path(entry['seal']['path']).parent
        result.setdefault(entry['model_id'],{})[entry['case_id']]=validate_review(cases[entry['case_id']],seal,review,
            delivered_text(candidate_control,seal,raw))
    return result
