"""Explicit private Sol runs over the existing isolated native transport.

No candidate input is built from evaluator prose. Durable plan/jobs/seals are
separate from independent reviews and the shared scoring/UI projection.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import queue
import re
import signal
import subprocess
import sys
import threading
import time

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from math_gauge import local_edition as L
from math_gauge import local_edition_execution as X
from math_gauge import independent_research_execution as E
from scripts import run_independent_research_batch as N
from scripts.isolated_cli.probe import probe

SOURCES=(Path(__file__),Path(X.__file__),Path(N.__file__),Path(E.__file__),Path(L.__file__),ROOT/'math_gauge/scoring.py',
    Path(N.helper.__file__),Path(sys.modules[probe.__module__].__file__))


def identities():
    return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in SOURCES}


def atomic(path,value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_name(path.name+'.new')
    with temp.open('wb') as stream:stream.write(L.encoded(value));stream.flush();os.fsync(stream.fileno())
    os.replace(temp,path)


class NativeSession(N.AppServer):
    _children=N.CandidateServer._children

    def __init__(self,root,key,cli,model,payload,rules,negatives,input_files=None):
        self.root,self.model=root,model
        self.control=root/'control/jobs'/key;self.work=root/'workspaces/jobs'/key
        self.control.mkdir(parents=True,mode=0o700);self.work.mkdir(parents=True,mode=0o700)
        positive=self.work/'task.md';E.write_bytes(positive,payload)
        for name,raw in (input_files or {}).items():
            path=self.work/L.relative(name);path.parent.mkdir(parents=True,exist_ok=True);E.write_bytes(path,raw)
        runtime=root/'runtime/jobs'/key;runtime.parent.mkdir(parents=True,exist_ok=True)
        command,env,self.outer,self.inner,self.scratch=N.configure(cli,runtime,self.work,self.control,negatives,positive)
        N.outer_probe(command,env,self.outer,self.work,self.control)
        self.rules=rules
        super().__init__(command,env,self.control,self.work)

    def start(self):
        self.initialize();pid=probe(self.outer,pid=self.proc.pid,role='parent')
        E.write_json(self.control/'parent-pid.json',pid)
        if not pid['passed']:raise RuntimeError('Native parent no longer passes its actual sandbox probe')
        self.tool_probe(self.inner,self.scratch)
        raw,limits=self.rpc(4,'account/rateLimits/read',{})
        E.write_bytes(self.control/'account-limits.ndjson',raw)
        buckets=limits.get('rateLimitsByLimitId') or {'codex':limits.get('rateLimits',{})}
        for value in buckets.values():
            if not isinstance(value,dict):continue
            if value.get('spendControlReached') is True:raise RuntimeError('Existing account spend control reached')
            credits=value.get('credits') or {}
            exhausted=any(isinstance(value.get(key),dict) and value[key].get('usedPercent',0)>=100 for key in ('primary','secondary'))
            if value.get('rateLimitReachedType') or exhausted and not (credits.get('hasCredits') or credits.get('unlimited')):
                raise RuntimeError('Existing account quota reached; no purchase or reset allowed')
        raw,_=self.rpc(2,'thread/start',N.thread_params(self.work,self.model,self.rules))
        E.write_bytes(self.control/'thread-start.ndjson',raw)
        return E.thread_identity(json.loads(raw),self.model['model'],self.model['effort'],self.work)

    def capture(self,request,budget,outer_grace=3600,on_dispatch=None):
        start=time.monotonic();clock=X.ActiveClock(start);sent=E.utc()
        lines,times=[],[];cutoff='unavailable';boundary=sent;first=None;first_elapsed=None;native_duration=None
        self.send(request)
        if on_dispatch is not None:on_dispatch(sent)
        while True:
            tick=time.monotonic()
            if clock.elapsed(tick)>=budget:
                cutoff='deadline';boundary=E.utc();break
            if tick-start>=budget+outer_grace:
                boundary=E.utc();break
            try:at,raw,message=self.receive(min(tick+5,start+budget+outer_grace))
            except TimeoutError:continue
            except RuntimeError:boundary=E.utc();break
            tick=time.monotonic();lines.append(raw);times.append(at);clock.event(tick,message)
            method,params=message.get('method'),message.get('params',{})
            item=params.get('item',{})
            if method=='item/completed' and item.get('type')=='agentMessage' and item.get('phase')=='final_answer' and item.get('text','').strip() and first is None:
                first=item['text'].encode();first_elapsed=clock.elapsed(tick)
                E.write_bytes(self.control/'first-final.md',first)
                E.write_json(self.control/'first-final-freeze.json',dict(at=at,sha256=E.sha256(first),active_seconds=first_elapsed))
                # No candidate worker may keep mutating submitted files after final.
                for worker in reversed(self._children()):
                    try:os.kill(worker['pid'],signal.SIGKILL)
                    except ProcessLookupError:pass
            if method=='turn/completed' and params.get('threadId')==request['params']['threadId']:
                cutoff='native-terminal';boundary=at;native_duration=params['turn'].get('durationMs');break
            if method=='model/rerouted' or 'id' in message and (method or 'error' in message):
                boundary=at;break
            if method in {'item/started','item/completed'} and item.get('type') in {'webSearch','mcpToolCall','dynamicToolCall','collabAgentToolCall','subAgentActivity','imageGeneration'}:
                boundary=at;break
        tick=time.monotonic();self.stop_group()
        E.write_bytes(self.control/'events.ndjson',b''.join(lines))
        timing=clock.report(tick);timing.update(sent_at=sent,boundary_at=boundary,received_at=times,
            first_final_active_seconds=first_elapsed,native_duration_ms=native_duration,
            broker_budget_seconds=budget,outer_grace_seconds=outer_grace)
        E.write_json(self.control/'timing.json',timing)
        parsed=E.parse_turn(request,lines,cutoff=cutoff)
        outcome=X.classification(parsed,lines,active_seconds=timing['active_seconds'],budget_seconds=budget)
        if outcome=='delivery-failure' and timing['unclassified_retry_observed'] and cutoff=='deadline':outcome='unresolved'
        if outcome=='normal-final' and first_elapsed is not None and first_elapsed>budget:outcome='delivery-failure'
        return parsed,outcome,timing


def negatives(root,original,roots):
    refs=[r for c in original['cases'] for r in c['evaluator']]
    rows=[('evaluator',Path(roots[r['root']])/r['path']) for r in refs]
    rows += [('public-source',ROOT/'README.md'),('private-source',Path(roots['private'])/'AGENTS.md')]
    rows += [('peer-answer',path) for path in (root/'control/jobs').glob('*/first-final.md')]
    return rows


def execute_one(root,key,plan,model,payload,*,task_sha,case_id,kind,rules,roots,original,schema=None,on_dispatch=None,input_files=None):
    cli=plan['binary'];local_id=dict(model)
    L.need(not input_files or kind=='review','Candidates receive only the fixed bare task')
    native_key=hashlib.sha256((plan['registration_sha256']+key).encode()).hexdigest()[:24]
    with NativeSession(root,native_key,cli,local_id,payload,rules,negatives(root,original,roots),input_files=input_files) as server:
        thread=server.start();request=E.turn_request(100,thread,model['model'],model['effort'],payload.decode())
        if schema is not None:request['params']['outputSchema']=schema
        request['params']['serviceTierForTurn']='default'
        E.write_bytes(server.control/'request.ndjson',E.json_bytes(request))
        budget=180 if kind=='fixture' else 2700 if kind in {'ordinary','review'} else 10800
        parsed,outcome,timing=server.capture(request,budget,on_dispatch=on_dispatch)
        raw=parsed.pop('final');answer=server.control/'answer.md'
        if raw is not None:E.write_bytes(answer,raw)
        # Keep only files explicitly linked by this normal final. This does not
        # supplement it with a larger undelivered workspace.
        attachments=[]
        if raw is not None:
            paths=re.findall(r'\]\(([^)\s]+)\)',raw.decode())
            for name in paths:
                path=(server.work/name).resolve()
                if path.is_file() and path.is_relative_to(server.scratch) and not path.is_symlink():
                    destination=server.control/'delivered'/path.relative_to(server.scratch)
                    destination.parent.mkdir(parents=True,exist_ok=True);E.write_bytes(destination,path.read_bytes())
                    attachments.append(dict(path=str(destination.relative_to(server.control)),sha256=E.sha256(path.read_bytes())))
        seal=dict(schema='math-gauge.local-native-seal/v1',run_id=X.RUN,case_id=case_id,model=local_id,
            task_sha256=task_sha,answer_sha256=E.sha256(raw) if raw is not None else None,
            outcome=outcome,on_time_normal_final=outcome=='normal-final',timing='primary-3h',
            thread_id=thread,work=str(server.work),native_terminal=parsed['terminal'],
            native_usage=parsed['usage_events'],backend_sku=None,backend_effort=None,
            first_normal_final_only=True,hidden_reasoning_used_as_answer=False,attachments=attachments,
            timing_receipt_sha256=E.sha256((server.control/'timing.json').read_bytes()),
            request_sha256=E.sha256((server.control/'request.ndjson').read_bytes()),
            events_sha256=E.sha256((server.control/'events.ndjson').read_bytes()),
            thread_start_sha256=E.sha256((server.control/'thread-start.ndjson').read_bytes()))
        E.write_json(server.control/'seal.json',seal)
    return server.control,seal


def review_payload(case,answer,original,roots):
    materials=[L.source(roots,ref).decode() for ref in case['evaluator']]
    for ref in case['evaluator']:
        if ref['path'].endswith('/history/index.json'):
            index=L.parse(L.source(roots,ref));parent=Path(roots[ref['root']])/Path(ref['path']).parent
            for row in index['records']:
                artifact=row['artifact'];path=parent/L.relative(artifact['path']);raw=path.read_bytes()
                L.need(not path.is_symlink() and len(raw)==artifact['bytes'] and L.digest(raw)==artifact['sha256'],
                    'Historical baseline original differs from its frozen index')
                materials.append('历史部分进展，非参考解：'+row['label']+'\n'+raw.decode())
    evaluator='\n\n'.join(materials)
    return ('''你是独立数学评审。候选型号与档位不提供给你。只审核附件中的实际正常交卷及其明确交付文件；不得补写或修正候选证明。允许本地工具，禁止联网检索或工具联网。
严格核对原题对象、量词、完整证明依赖和范围。标准参考是审稿材料，接受不同且完整的正确路线；开放题的已知基线不是完整参考解，也不是隐藏题面。重现基线和数值探索不算新增核心突破。
只在完整证明覆盖原题、或给合法且严格可复算的完整反例，而且所有必要依赖均核验后，标complete=true；诚实未解、仅局部或浅尝、待核的步骤均不严格通过。无法核实时标pending，不替候选补关键引理。
对开放题，把经核验新增进展0–3和核心结题分别判断：0无可核验新增，1新局部引理/证书，2新严格界或排除一族，3关闭主要冻结分支但仍未结；完整解另看complete，不能由进展累计换取。不要按字数或关键词评分。MC/RMC尚未冻结数值映射，只保留有效成果和错误证据，不虚构开放题数值总分。
普通证明题按给定criterion的points上限分配有效数学成果；可靠性finding按既有local/material/critical和根因去重规范给出，不能把诚实未解另判数学错误。每条evidence必须逐字引候选交卷。delivery分别判断正常交卷、边界说明和可接力性；你不能推翻控制器的真实交付状态。
严格完整性没有难度豁免。参考中的未证明外部事实也要按实际需要核对，不能只因参考声称成立就放行。不得因为与参考不一样扣分。请输出约定JSON，不给另一个候选答案。
\n【裸题】\n'''+L.source(roots,case['task']).decode()+'\n【冻结评审合同】\n'+json.dumps(case['criteria'],ensure_ascii=False)
        +'\n【评审基线/参考，仅评审可见】\n'+evaluator+'\n【候选实际交卷】\n'+answer).encode()


def prepare(reg_path,roots,native_root,admission_path):
    reg,reg_hash=L.load(reg_path,roots);L.need(reg['schema']==L.SCORED_SCHEMA,'Use the frozen scored edition')
    original=L.parse(L.source(roots,reg['source_registration']))
    directory=Path(roots['private'])/reg['review_directory'];directory.mkdir(parents=True,exist_ok=True)
    plan_path=directory/'plan.json';L.need(not plan_path.exists(),'Plan exists: resume it instead of redispatching')
    for path in roots.values():L.need(not Path(native_root).resolve().is_relative_to(Path(path).resolve()),
        'Native candidate work must be outside both source repositories')
    L.need(Path(admission_path).resolve().is_relative_to(Path(native_root).resolve()),'Native admission root differs')
    admission=L.parse(Path(admission_path).read_bytes());L.need(admission['status']=='metadata-and-isolation-passed','Native admission failed')
    fixture_path=Path(native_root)/'control/native-fixture/fixture-result.json'
    fixture=L.parse(fixture_path.read_bytes());L.need(fixture['status']=='passed' and fixture['empty_native_configurations_confirmed']==24,'Real native fixture has not passed')
    entry_fixture=Path(native_root)/'control/entry-fixture.json'
    L.need(entry_fixture.is_file() and L.parse(entry_fixture.read_bytes())['status']=='passed',
        'The actual new entry point has not passed its synthetic native fixture')
    catalog=L.parse((Path(admission_path).parent/'catalog.json').read_bytes());cohort=X.sol_cohort(catalog)
    inherited={m['id']:m for m in original['baseline_models']}
    jobs=[];reuse=[]
    # Bare new problems always run. Old evidence is selected only for exactly
    # matching configurations and byte-bound source reports.
    for model in cohort:
        old=inherited.get(model['id'])
        reuse.append(dict(model_id=model['id'],source_reports=deepcopy(old['reports']) if old else None,
            status='source-matched-retained-conditions' if old else 'no-compatible-old-evidence',
            remaining_core_status='retained-with-two-replacements' if old else 'must-run-no-inheritance'))
        for case in original['cases']:
            jobs.append(dict(key=model['id']+'--'+case['id'],model=model,case_id=case['id'],kind=case['kind'],
                task=case['task'],status='queued',review_status='not-started'))
    model_order={m['id']:i for i,m in enumerate(cohort)}
    case_order={c['id']:i for i,c in enumerate(original['cases'])}
    jobs.sort(key=lambda j:(case_order[j['case_id']],model_order[j['model']['id']]))
    plan=dict(schema='math-gauge.local-sol-plan/v1',run_id=X.RUN,registration_sha256=reg_hash,
        registration_path=str(Path(reg_path).resolve()),native_root=str(Path(native_root).resolve()),
        binary=admission['binary'],admission_path=str(Path(admission_path).resolve()),
        admission_sha256=E.sha256(Path(admission_path).read_bytes()),fixture_sha256=E.sha256(fixture_path.read_bytes()),
        entry_fixture_sha256=E.sha256(entry_fixture.read_bytes()),
        cohort=cohort,cohort_size=len(cohort),candidate_parallelism=4,review_parallelism=1,
        reviewer=X.REVIEWER,source_files=identities(),automatic_retry=False,
        stop_conditions=['usage/quota limit','rerouted model','sandbox failure','unknown execution attribution','operator STOP file','source change'],
        no_purchase_or_reset=True,reuse= reuse,jobs=jobs,created_at=E.utc(),
        remaining_incompatible_core='required; not inherited; source/engineering admission tracked separately',
        human_review='pending',publish=False)
    E.write_json(plan_path,plan)
    return dict(plan=str(plan_path),cohort=len(cohort),new_case_jobs=len(jobs),
        reusable_configurations=sum(r['source_reports'] is not None for r in reuse),candidate_dispatches=0)


def fixture(reg_path,roots,native_root,admission_path):
    reg,sha=L.load(reg_path,roots);original=L.parse(L.source(roots,reg['source_registration']))
    root=Path(native_root);admission=L.parse(Path(admission_path).read_bytes())
    L.need(admission['status']=='metadata-and-isolation-passed','Native metadata admission failed')
    output=root/'control/entry-fixture.json';L.need(not output.exists(),'Keep the original entry fixture')
    source='Synthetic fixture: no theorem and no private material.'
    payload=(source+'''\nThis tests native transport only. Return the requested JSON: status reviewed, complete false,
all strict_checks false, progress 0, criterion_scores [{"id":"synthetic","points":0}], evidence_quotes [], findings [],
baseline_comparison and scope_and_obstacles say synthetic non-mathematical fixture,
delivery on_time_normal=true, evidence_boundary=true, handoff=true. No tools or file inspection.''').encode()
    case=dict(id='SYNTHETIC-NATIVE',kind='ordinary',criteria=[dict(id='synthetic',points=100)])
    plan=dict(binary=admission['binary'],registration_sha256=sha)
    model=dict(id='sol-6.1-max',**X.REVIEWER)
    control,seal=execute_one(root,'synthetic-entry',plan,model,payload,task_sha=E.sha256(payload),case_id=case['id'],
        kind='fixture',rules='Synthetic non-mathematical native transport fixture only.',roots=roots,original=original,
        schema=X.review_schema(case['criteria']))
    result=dict(schema='math-gauge.local-sol-entry-fixture/v1',status='blocked',private_tasks_sent=0,
        synthetic_model_turns=1,control=str(control),source_files=identities(),finished_at=E.utc())
    if seal['outcome']=='normal-final':
        raw=(control/'answer.md').read_bytes();value=L.parse(raw)
        X.validate_review(case,seal,value,source)
        L.need(value['complete'] is False and value['progress']==0,'Synthetic fixture cannot manufacture mathematics')
        result.update(status='passed',answer_sha256=L.digest(raw),seal_sha256=L.digest((control/'seal.json').read_bytes()))
    else:result['outcome']=seal['outcome']
    E.write_json(output,result);return result


def run(reg_path,roots):
    reg,reg_hash=L.load(reg_path,roots);directory=Path(roots['private'])/reg['review_directory']
    plan=L.parse((directory/'plan.json').read_bytes());L.need(plan['registration_sha256']==reg_hash,'Registration changed')
    root=Path(plan['native_root']);original=L.parse(L.source(roots,reg['source_registration']))
    cases={c['id']:c for c in original['cases']};lock=threading.Lock();stop=threading.Event()
    status_path=directory/'status.json';status=L.parse(status_path.read_bytes()) if status_path.exists() else dict(run_id=X.RUN,jobs=deepcopy(plan['jobs']),started_at=E.utc(),candidate_started=0,candidate_sealed=0,reviewed=0,adopted=0)
    status['worker_pid']=os.getpid();atomic(status_path,status)
    marker=directory/'queue-owner.json'
    if marker.exists():
        previous=L.parse(marker.read_bytes())
        try:os.kill(previous['pid'],0)
        except ProcessLookupError:pass
        else:raise RuntimeError('A live queue owner already exists; no duplicate launches')
        L.need(not any(j['status'] in {'starting','preparing','running'} for j in status['jobs']),
            'Prior in-flight jobs need their original native evidence reconciled before resume')
        E.write_bytes(directory/('previous-owner-'+str(previous['pid'])+'.json'),marker.read_bytes())
        atomic(marker,dict(pid=os.getpid(),started_at=E.utc(),run_id=X.RUN))
    else:
        with marker.open('x') as f:json.dump(dict(pid=os.getpid(),started_at=E.utc(),run_id=X.RUN),f)
    def update(job,**fields):
        with lock:job.update(fields);status.update(updated_at=E.utc());atomic(status_path,status)
    def admission():
        if stop.is_set() or (directory/'STOP').exists():raise RuntimeError('New admissions stopped')
        if identities()!=plan['source_files']:raise RuntimeError('Frozen runtime source changed')
        if N.identity(plan['binary']['path'])!=plan['binary']:raise RuntimeError('Native executable changed after admission')
    def candidate(job):
        admission();case=cases[job['case_id']];payload=L.source(roots,case['task'])
        rules=L.INSTRUCTION+' 你只可接触这道裸题，不可读取其他候选、评审或来源材料。可在scratch中计算。'
        rules += ' 本题总时限3小时，其中最后20分钟留给整理与正常交卷。' if case['kind']=='open-problem' else ' 本题总时限45分钟。'
        update(job,status='preparing',prepared_at=E.utc())
        def dispatched(at):
            with lock:
                job.update(status='running',started_at=at);status['candidate_started']+=1;atomic(status_path,status)
        control,seal=execute_one(root,job['key'],plan,job['model'],payload,task_sha=case['task']['sha256'],
            case_id=case['id'],kind=case['kind'],rules=rules,roots=roots,original=original,on_dispatch=dispatched)
        update(job,status='sealed',sealed_at=E.utc(),outcome=seal['outcome'],control=str(control))
        with lock:status['candidate_sealed']+=1;atomic(status_path,status)
        if seal['outcome'] not in {'normal-final','delivery-failure'}:
            stop.set();update(job,review_status='operational-review-required');return job
        if seal['outcome']=='normal-final':update(job,review_status='queued')
        return job
    def review(job):
        case=cases[job['case_id']];control=Path(job['control']);seal=L.parse((control/'seal.json').read_bytes())
        raw_answer=(control/'answer.md').read_bytes();answer=X.delivered_text(control,seal,raw_answer)
        payload=review_payload(case,answer,original,roots)
        files={attachment['path']:(control/attachment['path']).read_bytes() for attachment in seal.get('attachments',[])}
        update(job,review_status='running',review_started_at=E.utc())
        reviewer=dict(X.REVIEWER)
        review_control,review_seal=execute_one(root,job['key']+'--review',plan,reviewer,payload,
            task_sha=E.sha256(payload),case_id=case['id'],kind='review',
            rules='你是独立数学评审。只审实际原稿。联网与外部检索禁止。不能修改候选原稿。',
            roots=roots,original=original,schema=X.review_schema(case['criteria']),input_files=files)
        if review_seal['outcome']!='normal-final':
            stop.set();update(job,review_status='unresolved');return
        raw=(review_control/'answer.md').read_bytes();judgment=L.parse(raw)
        X.validate_review(case,seal,judgment,answer)
        retained=directory/'evidence'/job['model']['id']/case['id'];retained.mkdir(parents=True)
        import shutil
        shutil.copytree(control,retained/'candidate');shutil.copytree(review_control,retained/'reviewer')
        E.write_bytes(retained/'review.json',L.encoded(judgment))
        def ref(path):return L.descriptor(roots['private'],path,'private')
        entry=dict(model_id=job['model']['id'],case_id=case['id'],seal=ref(retained/'candidate/seal.json'),
            answer=ref(retained/'candidate/answer.md'),review_seal=ref(retained/'reviewer/seal.json'),
            review_raw=ref(retained/'reviewer/answer.md'),review=ref(retained/'review.json'))
        with lock:
            index_path=directory/'adopted.json';index=L.parse(index_path.read_bytes()) if index_path.exists() else dict(run_id=X.RUN,registration_sha256=reg_hash,entries=[])
            L.need(not any(r['model_id']==entry['model_id'] and r['case_id']==entry['case_id'] for r in index['entries']),'First review already adopted')
            index['entries'].append(entry);atomic(index_path,index);status['reviewed']+=1;status['adopted']+=1
        update(job,review_status='adopted',review_finished_at=E.utc())
        from scripts.results_local_edition import build
        # The same private index is refreshed from exact adopted evidence.
        # No public generated file is touched.
        build(reg,roots,Path(roots['private'])/'edition-previews/v1.4.0/preview')
    errors=[]
    with ThreadPoolExecutor(max_workers=4) as pool,ThreadPoolExecutor(max_workers=1) as reviewers:
        pending={pool.submit(candidate,j):j for j in status['jobs'] if j['status']=='queued'}
        reviews=[]
        for future in as_completed(pending):
            job=pending[future]
            try:
                future.result()
                if job.get('review_status')=='queued':reviews.append(reviewers.submit(review,job))
            except Exception as error:
                stop.set();update(job,status='blocked',blocker=str(error));errors.append(str(error))
        for future in reviews:
            try:future.result()
            except Exception as error:stop.set();errors.append(str(error))
    status.update(finished_at=E.utc(),errors=errors,stopped=stop.is_set());atomic(status_path,status)
    return dict(status=str(status_path),candidate_started=status['candidate_started'],candidate_sealed=status['candidate_sealed'],adopted=status['adopted'],stopped=stop.is_set())


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--registration',required=True,type=Path)
    p.add_argument('--public-root',required=True,type=Path);p.add_argument('--private-root',required=True,type=Path)
    actions=p.add_subparsers(dest='action',required=True)
    prep=actions.add_parser('prepare');prep.add_argument('--native-root',required=True,type=Path);prep.add_argument('--admission',required=True,type=Path)
    actions.add_parser('run');actions.add_parser('status')
    args=p.parse_args(argv);roots=dict(public=args.public_root.resolve(),private=args.private_root.resolve())
    if args.action=='prepare':result=prepare(args.registration,roots,args.native_root,args.admission)
    elif args.action=='run':result=run(args.registration,roots)
    else:
        reg,_=L.load(args.registration,roots);directory=roots['private']/reg['review_directory'];result=L.parse((directory/'status.json').read_bytes()) if (directory/'status.json').exists() else dict(status='prepared-not-started')
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__=='__main__':main()
