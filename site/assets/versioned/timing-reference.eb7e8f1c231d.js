/* Descriptive clocks only; mathematical scores and weights stay source-owned. */
(() => {
 'use strict';
 const root=document.getElementById('answer-times');if(!root)return;
 const data=JSON.parse(document.getElementById('timing-reference-data').textContent);
 data.models=data.models.filter(model=>model.presentation_eligibility?.ranked!==false);
 const localTiming=/^1\.4\.[01]$/.test(data.benchmark_version);
 const retestEdition=data.benchmark_version==='1.4.1';
 const deliveryMarks=retestEdition&&typeof window.MG?.markDelivery==='function';
 const grouped=localTiming&&data.resource_groups==='open-directed/v1';
 const retries=window.MGRetryResources;
 retries?.mount(root.querySelector('.timing-head'));
 const keys=grouped?['total','directed','open']:localTiming?['regular','open','lean']:['lean','weighted','median'];
 const validSort=key=>{
  const metric=grouped&&['regular','lean'].includes(key)?'directed':key;
  return keys.includes(metric)?metric:data.default_sort;
 };
 const state={lang:'zh',sort:validSort(new URLSearchParams(location.search).get('sort-time'))};
 const messages={
  title:['答题耗时参考','Answer-time reference'],subtitle:['整章形式化与日常五道典型题的耗时比较。单位：分钟。','Whole-chapter formalization and five shared everyday tasks. Minutes.'],
  sort:['排序','Sort'],weighted:['加权均值','Weighted mean'],median:['中位数','Median'],lean:['整章形式化','Whole-chapter formalization'],leanSort:['整章形式化','Whole chapter'],model:['模型','Model'],unit:['分钟','min'],leanShort:['整章','Chapter'],weightedShort:['均值','Mean'],medianShort:['中位','Median'],everyday:['日常','Everyday'],
  chart:['当前采用答卷的三项耗时比较','Three timing measures for the selected answers'],solid:['实心：正常交卷','Solid: normal delivery'],striped:['斜纹：含未正常交卷','Striped: includes non-delivery'],
  scales:['三项共用分钟刻度，所有模型统一。','All three measures share one time scale across models.'],
  note:['实际运行耗时，含工具和等待；未正常交卷的已知耗时也计入。Harness、网络与硬件各异，仅供参考。','Observed execution time, including tools and waits. Known non-delivery times are included. Harness, network and hardware vary; practical reference only.'],
  method:['典型题、权重与来源','Sample, weights & sources'],selection:['日常五题分别代表书面论证、论证审阅、背景核查、命题拓展和想法手稿化。加权均值沿用五类现有权重 25:10:10:10:10，中位数直接取五题的中位。','Five everyday tasks cover written argument, argument review, background check, theorem extension and manuscript completion. The mean uses their existing 25:10:10:10:10 weights; the median is over the five durations.'],
  missing:['五题计时须齐全才给出汇总，缺少的整章形式化计时留空。自查和额外重试不在本表内。','All five clocks are required for a summary; missing chapter-formalization clocks stay blank. Self-checks and extra retries are separate.'],
  other:['仅比较当前采用答卷，已废弃的重跑不展示、不计入汇总。Gemini 3.8 合计原始运行与同工程续作，两段间等待不计入。','Only selected answers are compared; abandoned reruns are excluded from this display and its summaries. Gemini 3.8 sums its initial run and continuation of the same engineering, excluding the pause between them.'],
  doc:['完整计时说明 ↗','Full timing documentation ↗'],passed:['整题达标','SMC passed'],incomplete:['未完全达标','SMC not met'],delivered:['已交卷','Delivered'],nondelivery:['未正常交卷','No normal final answer'],notrun:['未运行','Not run'],missingClock:['无计时','No timing'],timed:['计时','Timed'],includes:['含','Includes'],
  upperBound:['上界','Upper'],chapterUpperBound:['整章耗时按已知派发时段的上界显示','Whole-chapter time uses the upper bound from the observed dispatch window']
 };
 if(data.benchmark_version==='1.2.0')Object.assign(messages,{
  subtitle:[`各模型共有计时的 ${data.daily_case_ids.length} 道非 Lean 题，另列整章形式化。单位为分钟。`,
            `${data.daily_case_ids.length} shared non-Lean tasks plus a separate whole-chapter run. Times are shown in minutes.`],
  note:['计入有效作答期间的工具与等待，以及有效尝试中未正常交卷的已知耗时。Harness、网络与硬件各异，仅供参考。',
        'Times include tools, waits and known execution time for effective attempts that did not deliver a normal final. Harnesses, networks and hardware vary.'],
  selection:['五类权重为 25:10:10:10:10，同类样本平分该类权重。中位数直接取各题耗时的中位数。',
             'The five groups retain weights of 25:10:10:10:10, split equally within each group. The median is taken over individual task times.'],
  missing:['所有模型使用同一组有原始计时的公开题。整章计时缺失时留空。','Every model uses the same public tasks with observed clocks. Missing whole-chapter timings stay blank.'],
  other:['采纳的续答按实际时间加到对应样本题，直到原生首终态或截止。已确认的系统及网络故障只记在重试附表。',
         'Adopted continuations add their elapsed time through the native terminal or cutoff. Confirmed system and network failures appear in the retry appendix.']
 });
 if(localTiming)Object.assign(messages,{
  subtitle:['常规题平均、开放证明平均、整章形式化。单位为分钟。',
            'Regular-task mean, open-proof mean and whole-chapter formalization. Minutes.'],
  regular:['常规题平均','Regular-task mean'],open:['开放证明平均','Open-proof mean'],
  regularShort:['常规','Regular'],openShort:['开放','Open'],
  chart:['当前版三项耗时比较','Three timing measures for this edition'],
  scales:['三项共用分钟刻度。','All three measures share a minute scale.'],
  partialSample:['{timed}/{planned} 道有计时','{timed}/{planned} timed'],
  dispatchObservation:[
   'Dot 开放证明 {normal}/{planned} 正常交卷。{observed} 道有发题至收卷留存的观察记录，约 {minutes} 分钟。开放平均采用逐题运行计时，当前留空。',
   'Dot delivered normal finals for {normal}/{planned} open proofs. {observed} have dispatch-to-capture observations of about {minutes} minutes. The open-proof mean uses execution clocks and is currently blank.'],
  dotPaired:['Dot 补测的八题和原两道 45 分钟证明均采用对应答卷从发题至封卷的墙钟。',
             'Dot uses candidate wall time from task release to sealing for the eight retakes and two original 45-minute proofs.'],
  method:['样本与计时口径','Time samples and method'],
  selection:[
   `常规题平均取 ${data.sample_counts.regular} 道固定样本，包括 ${data.sample_counts.common} 道共有样本和五道替换证明。开放证明另取 ${data.sample_counts.open} 道。两组均为逐题算术平均，整章形式化单列首答用时。`,
   `The regular mean uses ${data.sample_counts.regular} fixed tasks: ${data.sample_counts.common} shared tasks and five replacement proofs. The open mean covers ${data.sample_counts.open} open proofs separately. Each mean weights tasks equally. The chapter uses the first-answer time.`],
  missing:['覆盖未齐时显示已计时题数和对应均值，排序在完整样本之后。缺失时钟留空。',
           'Partial means show their timed coverage and sort after complete samples. Missing clocks stay blank.'],
  other:['共有样本含已采纳续答。Opus 5.5 Max 两道外部复测按实际作答时长，超时题按 3 小时计。独立开放研究、评审、并行批次跨度与已确认系统故障另计。',
         'Shared samples include adopted continuations. Two Opus 5.5 Max external retests use actual active time, and the timed-out proof uses its three-hour limit. Independent open research, reviewing, parallel batch span and confirmed system failures are separate.']
 });
 if(grouped)Object.assign(messages,{
  subtitle:['全部、定向任务与开放任务的平均耗时。单位为分钟。','Mean time for all, directed and open tasks. Minutes.'],
  total:['全部均时','All tasks'],directed:['定向任务均时','Directed tasks'],open:['开放任务均时','Open tasks'],
  totalShort:['全部','All'],directedShort:['定向','Directed'],openShort:['开放','Open'],
  chart:['全部、定向任务与开放任务均时','Mean time for all, directed and open tasks'],
  selection:[
   '全部均时按 '+data.sample_counts.total+' 个固定样本等权计算。定向 '+data.sample_counts.directed+' 个，含 '+data.sample_counts.regular+' 个常规样本和整章 Lean 首答。开放 '+data.sample_counts.open+' 个，含 '+data.sample_counts.open_proofs+' 道开放证明和独立开放研究。独立开放研究三轮合计，占一个样本。',
   'The overall mean weights '+data.sample_counts.total+' fixed samples equally. The '+data.sample_counts.directed+' directed samples include '+data.sample_counts.regular+' regular samples and the whole-chapter Lean first answer. The '+data.sample_counts.open+' open samples include '+data.sample_counts.open_proofs+' open proofs and independent open research. Its three rounds are summed as one sample.'],
  missing:['缺少计时的分组留空。','Groups with missing timings are left blank.'],
  other:['共有样本计入已采纳续答。Opus 5.5 Max 两道外部复测采用实际耗时，超时题按 3 小时计。计时基于记录的有效作答区间。',
         'Shared samples include adopted continuations. Two Opus 5.5 Max external retests use measured durations, and the timed-out proof uses its three-hour limit. Clocks use the recorded effective answer intervals.'],
  noSamples:['暂无计时齐全的任务组。','No task group has complete timing yet.']
 });
 if(retries)Object.assign(messages,{
  other:['规则内收卷计入所属作答。含重试时加计账本纳入的前次有效作答。','Eligible collections are part of their attempts. The retry view adds preceding effective attempts retained in the ledger.'],
  retryKey:['虚线：重试增量','Dashed: retry increment'],
  retryMissing:['重试计时有缺口，显示已知耗时。','Retry clocks are incomplete. Shows recorded time.']
 });
 const el=id=>document.getElementById(id),t=key=>messages[key][state.lang==='en'?1:0];
 const node=(tag,text,cls)=>{const n=document.createElement(tag);if(text!=null)n.textContent=text;if(cls)n.className=cls;return n};
 if(retestEdition)root.querySelector('.timing-scales-note')?.remove();
 if(deliveryMarks){
  messages.solid=['实心：已交齐','Solid: all submissions received'];
  messages.striped=['斜纹：有未交卷','Striped: missing submissions'];
  root.querySelector('.timing-chart-key')?.setAttribute('data-delivery-pattern','');
 }
 if(localTiming){
  root.style.setProperty('--timing-readout-width','126px');
  if(grouped)root.style.setProperty('--chart-readout-width','126px');
  el('timing-sort').replaceChildren(...keys.map(key=>{
   const button=node('button');button.type='button';button.dataset.timingSort=key;
   button.dataset.timingT=key==='lean'?'leanSort':key;return button;
  }));
  el('timing-doc').parentElement.replaceChildren(el('timing-json'));
 }
 const number=(value,digits=1)=>value.toLocaleString(state.lang==='en'?'en-US':'zh-CN',{minimumFractionDigits:digits,maximumFractionDigits:digits});
 const duration=seconds=>seconds==null?'—':number(seconds/60);
 function chapterTime(model){
  return localTiming?model.summaries.lean.mean_seconds:model.summaries['MG-C003'].median_seconds;
 }
 function chapterUpperBound(model){return chapterTime(model)==null?model.chapter_bounds_seconds?.[1]:undefined}
 function value(model,key){
  if(key==='lean')return chapterTime(model)??chapterUpperBound(model);
  if(localTiming)return model.summaries[key].mean_seconds;
  return model.summaries.daily[key==='weighted'?'weighted_mean_seconds':'median_seconds'];
 }
 function scale(values){
  const maximum=Math.max(1,...values.filter(v=>v!=null).map(v=>v/60)),rough=maximum/4,power=10**Math.floor(Math.log10(rough));
  const step=([1,2,2.5,5,10].find(v=>v*power>=rough)||10)*power;
  const limit=Math.ceil(maximum/step)*step;
  return {maximum:limit,step,ticks:Array.from({length:Math.round(limit/step)+1},(_,i)=>i*step)};
 }
 function axis(axis){
  const ticks=node('div',null,'timing-axis');ticks.setAttribute('aria-hidden','true');
  axis.ticks.forEach(v=>{const tick=node('span',v.toLocaleString(state.lang==='en'?'en-US':'zh-CN',{maximumFractionDigits:2}));tick.style.left=(v/axis.maximum*100)+'%';ticks.append(tick)});
  return ticks;
 }
 function status(model,key,seconds){
  if(grouped)return {text:'',failed:seconds!=null&&model.summaries[key].nondelivery>0};
  if(key!=='lean'){
   const daily=localTiming?model.summaries[key]:model.summaries.daily;
   if(seconds==null)return {text:t('timed')+' '+daily.timed+'/'+daily.planned,failed:false};
   return {text:daily.nondelivery?t('includes')+' '+daily.nondelivery+'/'+daily.planned+' '+t('nondelivery'):'',failed:daily.nondelivery>0};
  }
  const row=model.rows.find(r=>r.case_id==='MG-C003');
  if(row.delivery_status==='not_run')return {text:t('notrun'),failed:false};
  if(row.delivery_status==='delivery_failed')return {text:t('nondelivery'),failed:true};
  if(seconds==null)return {text:t('missingClock'),failed:false};
  return {text:row.strict_pass===true?t('passed'):row.strict_pass===false?t('incomplete'):t('delivered'),failed:false,passed:row.strict_pass===true};
 }
 function render(){
  const params=new URLSearchParams(location.search);state.lang=params.get('lang')==='en'?'en':'zh';state.sort=validSort(params.get('sort-time'));
  root.querySelectorAll('[data-timing-t]').forEach(n=>n.textContent=t(n.dataset.timingT));
  if(grouped&&retries){
   const {total,directed,open}=data.sample_counts;
   const sample=state.lang==='en'?`${total} fixed samples (${directed} directed, ${open} open), weighted equally`:
    `${total} 个固定样本等权平均（定向 ${directed}，开放 ${open}）`;
   root.querySelector('[data-timing-t="subtitle"]').textContent=sample+' · '+retries.basis();
  }
  document.querySelectorAll('[data-timing-language]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.timingLanguage===state.lang)));
  if(document.body.classList.contains('timing-page')){document.documentElement.lang=state.lang==='en'?'en':'zh-CN';document.title=t('title')+' · Math Gauge'}
  el('timing-sort').setAttribute('aria-label',t('title')+' · '+t('sort'));
  root.querySelectorAll('[data-timing-sort]').forEach(button=>button.setAttribute('aria-pressed',String(button.dataset.timingSort===state.sort)));
  const models=data.models.filter(model=>window.MG?.modelVisible?.(model.id)!==false);
  const selected=models.map(model=>retries?.timing(model)??model);
  const adopted=new Map(models.map(model=>[model.id,retries?.timing(model,false)??model]));
  const shared=scale(models.flatMap(model=>keys.map(key=>value(retries?.timing(model,true)??model,key))));
  const modelOrder=(a,b)=>window.MG?.compareModelOrder?.(a.id,b.id)??a.id.localeCompare(b.id);
  const coverageOrder=model=>localTiming&&!grouped&&state.sort!=='lean'&&model.summaries[state.sort].complete_mean_seconds==null?1:0;
  const ordered=selected.filter(m=>!grouped||keys.some(key=>value(m,key)!=null)).sort((a,b)=>{const x=value(a,state.sort),y=value(b,state.sort);return coverageOrder(a)-coverageOrder(b)||(x==null?(y==null?modelOrder(a,b):1):y==null?-1:x-y||modelOrder(a,b))});
  const chart=el('timing-chart');chart.setAttribute('aria-label',t('chart'));
  const caption=node('div',null,'timing-chart-caption'),legend=node('div',null,'timing-series-legend');
  const seriesTone={total:'median',directed:'weighted',open:'lean'};
  const openTone='color-mix(in srgb,var(--timing-brand) 73%,white)';
  keys.forEach(key=>{
   const item=node('span'),swatch=node('i',null,'timing-tone-swatch '+(grouped?seriesTone[key]:key));
   if(localTiming&&!grouped&&key==='open')swatch.style.backgroundColor=openTone.replace('var(--timing-brand)','#586174');
   swatch.setAttribute('aria-hidden','true');item.append(swatch,node('span',t(key)));legend.append(item)
  });
  caption.append(node('span',t('unit')),legend);
  if(retries?.enabled())legend.append(node('span',t('retryKey')));
  const sharedAxis=axis(shared),body=node('div',null,'timing-chart-body');
  ordered.forEach((model,index)=>{
   const row=node('div',null,'timing-row');
   if(index===0&&coverageOrder(model)===0&&value(model,state.sort)!=null)row.classList.add('rank-leader');
   row.dataset.timingModel=model.id;
   row.dataset.provider=model.logo.label;
   row.style.setProperty('--timing-brand',model.theme.color);
   row.style.setProperty('--model-ink',model.theme.ink);
   row.setAttribute('role','group');row.setAttribute('aria-label',model.label);
   const identity=node('div',null,'timing-model'),img=node('img');img.src=model.logo.data_url;img.alt=model.logo.label;
   const name=node('div'),link=node('a',window.MG?.compactModelLabel?.(model)??model.label);const modelPath=data.link_prefix+'models/'+encodeURIComponent(model.id)+'/index.html?lang='+state.lang+'&score=partial';link.href=window.MG?MG.href(modelPath):modelPath;
   window.MG?.appendModelSnapshot?.(link,model);
   name.append(link,node('span',model.harness,'timing-harness'));
   const notes=node('div',null,'timing-run-notes');
   if(!grouped){
    const meanKey=localTiming?'regular':'weighted';
    const chapterStatus=status(model,'lean',value(model,'lean')),dailyStatus=status(model,meanKey,value(model,meanKey));
    notes.append(node('span',t('leanShort')+' · '+chapterStatus.text,chapterStatus.failed?'fail':chapterStatus.passed?'pass':''));
    if(dailyStatus.text)notes.append(node('span',t('everyday')+' · '+dailyStatus.text,dailyStatus.failed?'fail':''));
   }
   const description=[model.harness,...[...notes.children].map(n=>n.textContent)].join('\n');
   identity.title=(window.MG?.fullModelLabel?.(model)??model.label)+'\n'+description;link.title=identity.title;row.setAttribute('aria-description',description);
   if(deliveryMarks)window.MG.markDelivery(row,model.id);
   if(!grouped)name.append(notes);
   identity.append(img,name);row.append(identity);
   const bars=node('div',null,'timing-bars');
   keys.forEach(key=>{
    const seconds=value(model,key),unfinished=!deliveryMarks&&status(model,key,seconds).failed;
    const tone=grouped?seriesTone[key]:localTiming&&key!=='lean'?'weighted':key;
    const cell=node('div',null,'timing-cell timing-'+tone+(key===state.sort?' timing-primary':'')+(unfinished?' timing-unfinished':''));
    if(localTiming&&!grouped&&key==='open')cell.style.setProperty('--timing-series-color',openTone);
    cell.dataset.metric=key;cell.dataset.scaleMax=String(shared.maximum);cell.dataset.seconds=seconds==null?'':String(seconds);cell.setAttribute('role','group');cell.setAttribute('aria-label',t(key));
    const track=node('div',null,'timing-track');track.style.setProperty('--timing-grid-step',(shared.step/shared.maximum*100)+'%');track.setAttribute('aria-hidden','true');
    const base=value(adopted.get(model.id),key);
    if(base!=null){const fill=node('div',null,'timing-fill');fill.style.width=(base/60/shared.maximum*100)+'%';track.append(fill)}
    if(retries?.enabled())retries.extend(track,base,seconds,shared.maximum*60);
    const usesUpperBound=key==='lean'&&chapterUpperBound(model)!=null;
    const readout=node('span',null,'timing-readout'),short=t(usesUpperBound?'upperBound':key+'Short');
    const samples=localTiming?model.summaries[key]:null;
    const coverage=!grouped&&samples&&key!=='lean'&&samples.timed!==samples.planned?` ${samples.timed}/${samples.planned}`:'';
    if(localTiming)readout.style.gridTemplateColumns=(grouped?'44px':'70px')+' minmax(0,1fr)';
    if(coverage){
     const label=t('partialSample').replace('{timed}',samples.timed).replace('{planned}',samples.planned);
     cell.setAttribute('aria-label',t(key)+' · '+label);
     readout.title=label;
    }
    const missing=samples?.retry_clock_complete===false;
    const summary=retries?.describe(base,seconds,v=>duration(v)+' '+t('unit'),missing);
    if(summary)readout.title=summary;
    if(missing)cell.setAttribute('aria-description',t('retryMissing'));
    readout.append(node('small',short+coverage),node('span',(missing&&seconds!=null?'≈ ':'')+duration(seconds),'timing-number'));
    if(usesUpperBound){readout.title=t('chapterUpperBound');cell.setAttribute('aria-label',t('chapterUpperBound'))}
    cell.append(track,readout);bars.append(cell);
   });row.append(bars);body.append(row);
  });chart.replaceChildren(caption,sharedAxis,body);
  if(grouped&&!ordered.length)body.append(node('p',t('noSamples'),'timing-foot'));
  if(localTiming){
   const observation=data.dispatch_observation;
   const paired=data.dot_clock_basis==='paired-candidate-wall-time';
   const windows=observation?.dispatch_to_capture_windows_seconds;
   let note=el('timing-dispatch-observation');
   if(paired?!retestEdition:windows?.length){
    if(!note){note=node('p',null,'timing-foot');note.id='timing-dispatch-observation';chart.after(note)}
    note.textContent=paired?t('dotPaired'):t('dispatchObservation').replace('{normal}',observation.normal_finals)
     .replace('{planned}',observation.planned).replace('{observed}',windows.length)
     .replace('{minutes}',windows.map(seconds=>duration(seconds)).join(state.lang==='en'?', ':'、'));
   }else note?.remove();
   el('timing-sample-list').replaceChildren(...data.cases.map(c=>node('li',c.id+' · '+c.title[state.lang])));
  }else{
   const weightSum=Object.values(data.daily_weights).reduce((a,b)=>a+b,0);
   el('timing-sample-list').replaceChildren(...data.cases.filter(c=>data.daily_case_ids.includes(c.id)).map(c=>node('li',c.id+' · '+c.title[state.lang]+' · '+(data.daily_weights[c.id]/weightSum*100).toFixed(1)+'%')));
   el('timing-doc').href=data.link_prefix+'../docs/answer-timings.md';
  }
  el('timing-json').href=data.data_link;
 }
 root.querySelectorAll('[data-timing-sort]').forEach(button=>button.addEventListener('click',()=>{const u=new URL(location.href);u.searchParams.set('sort-time',button.dataset.timingSort);history.replaceState(null,'',u);render()}));
 document.querySelectorAll('[data-timing-language]').forEach(b=>b.onclick=()=>{const u=new URL(location.href);u.searchParams.set('lang',b.dataset.timingLanguage);history.replaceState(null,'',u);render()});
 if(retries)window.addEventListener(retries.event,render);
 window.addEventListener('mg:updated',render);window.addEventListener('popstate',render);render();
})();
