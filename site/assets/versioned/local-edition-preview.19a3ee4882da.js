/* Private opt-in data, mounted into the existing category/profile components. */
(() => {
 'use strict';
 const M=window.MG,p=M?.d.local_edition_preview;
 if(!p)return;
 const additionalCharts=document.getElementById('local-added-chart-rows');
 if(/^1\.4\.[01]$/.test(M.d.benchmark_version)&&additionalCharts){
  for(const template of additionalCharts.content.children){
   const chart=document.getElementById(template.dataset.chart);
   if(!chart)continue;
   const existing=new Set([...chart.children].map(row=>row.dataset.model));
   for(const row of template.content.children){
    if(existing.has(row.dataset.model))continue;
    chart.append(row.cloneNode(true));
    existing.add(row.dataset.model);
   }
  }
 }
 const {d,state,node,table,f}=M,english=()=>state.lang==='en',text=(zh,en)=>english()?en:zh,progress=d.active_score;
 const localRows=new Map(p.models.map(row=>[row.id,row]));
 const leaderboard=document.getElementById('leaderboard');
 const gap=document.getElementById('gap-diagnostics');
 if(leaderboard&&gap){
  gap.classList.remove('panel','subboard');
  gap.classList.add('category-subcategories');
  gap.querySelector('summary small')?.remove();
  leaderboard.insertBefore(gap,leaderboard.querySelector(':scope > .run-conditions'));
 }
 const source=document.getElementById('category-panel-written'),tabs=document.querySelector('.category-tabs');
 const id='open_problems',scored=p.open_problem_weight>0;
 const template=document.getElementById('local-open-category-template');
 const [tab,panel]=scored?template.content.cloneNode(true).children:[node('button','开放无参考证明'),source.cloneNode(true)];
 if(!scored){
  panel.id='category-panel-'+id;panel.dataset.board=id;panel.hidden=true;panel.setAttribute('aria-labelledby','category-tab-'+id);
  tab.id='category-tab-'+id;tab.type='button';tab.setAttribute('role','tab');tab.setAttribute('aria-controls',panel.id);
  tab.setAttribute('aria-selected','false');tab.tabIndex=-1;
  const head=panel.querySelector('.panel-head');head.querySelector('h3').textContent='开放无参考证明排行榜';
  const toolbar=head.querySelector('.board-toolbar');
  [...toolbar.children].filter(child=>!child.classList.contains('board-view')).forEach(child=>child.remove());
  panel.querySelectorAll('.category-subcategories').forEach(child=>child.remove());
 }
 tabs.append(tab);
 panel.id='category-panel-'+id;
 source.parentElement.insertBefore(panel,source.parentElement.querySelector('.panel-foot'));
 const head=panel.querySelector('.panel-head');
 function mountOpenDetails(){
  const options=node('div',null,'board-toolbar'),problem=node('select'),stratum=node('select');
  problem.id='local-open-problem';problem.setAttribute('aria-label','开放无参考题');
  p.cases.filter(c=>c.kind==='open-problem').forEach(c=>{const o=node('option',c.title);o.value=c.id;problem.append(o)});
  stratum.id='local-open-stratum';stratum.setAttribute('aria-label','作答时限分档');
  for(const [key,label]of [['primary-3h','3小时首档'],['long-6h','6小时长档']]){const o=node('option',label);o.value=key;stratum.append(o)}
  for(const [control,label]of [[problem,'题目'],[stratum,'时限']]){const wrap=node('label',null,'mp-rank-axis-label');wrap.append(node('span',label),control);options.append(wrap)}
  const openTable=scored?node('table',null,'compact subcategory-table'):panel.querySelector('table');
  openTable.id='local-open-table';
  let groups;
  if(scored){
   const details=node('details',null,'category-subcategories'),summary=node('summary','逐题进展与交付');
   summary.id='local-open-detail-label';
   const wrap=node('div',null,'table-wrap');wrap.append(openTable);details.append(summary,options,wrap);panel.append(details);
  }else{
   head.after(options);
   const figure=panel.querySelector('figure');groups=figure.querySelector('.chart-groups');groups.id='local-open-chart';
   figure.setAttribute('aria-label','开放无参考证明的已核进展');
   figure.querySelector('figcaption').replaceChildren(node('span','已核新增进展 · 0–3'));
   const axis=figure.querySelector('.score-x-axis');
   axis.parentElement.style.setProperty('--score-grid-step',(100/3)+'%');
   axis.replaceChildren(...[0,1,2,3].map(value=>{const n=node('span',String(value));n.style.left=value/3*100+'%';return n}));
   [...groups.children].forEach(group=>{
    const bars=group.querySelector('.metric-bars');[...bars.children].slice(1).forEach(child=>child.remove());
    group.removeAttribute('aria-label');group.removeAttribute('data-score-scope');
    group.querySelectorAll('[id]').forEach(child=>child.removeAttribute('id'));
    group.querySelectorAll('[data-display-mode]').forEach(child=>child.removeAttribute('data-display-mode'));
    group.querySelectorAll('[data-score-scope]').forEach(child=>child.removeAttribute('data-score-scope'));
    group.querySelector('small').textContent='进展';
   });
  }
  function renderOpen(){
   const key=problem.value,timing=stratum.value;
   const labels={unreviewed:'',unresolved:'未结',pending:'待核','verified-complete':'已核完整','refuted-claim':'已驳回主张'};
   table(openTable.id,[text('模型','Model'),text('已核新增 0–3','Verified progress 0–3'),text('核心结题','Core'),text('按时正常交卷','Normal delivery'),text('证据边界','Evidence boundaries'),text('可接力性','Handoff')],[...d.models,...(d.local_open_models||[])].filter(m=>M.modelVisible(m.id)).map(m=>{
    const value=localRows.get(m.id).open_problems[timing][key];
    return [m.label,value.progress==null?'':String(value.progress),labels[value.core]||'',
     value.delivery?.on_time_normal==null?'':String(value.delivery.on_time_normal),value.delivery?.evidence_boundary==null?'':String(value.delivery.evidence_boundary),value.delivery?.handoff==null?'':String(value.delivery.handoff)];
   }));
   if(!groups)return;
   [...groups.children].forEach(group=>{
    const value=localRows.get(group.dataset.model)?.open_problems[timing][key]?.progress;
    const bar=group.querySelector('.score-bar');bar.style.width=value==null?'0%':value/3*100+'%';bar.style.left='0%';bar.dataset.score=value??'';
    const readout=group.querySelector('.chart-value');readout.textContent=value==null?'—':String(value);readout.removeAttribute('title');
   });
  }
  problem.addEventListener('change',renderOpen);stratum.addEventListener('change',renderOpen);
  return renderOpen;
 }
 const renderOpen=p.reclassification?null:mountOpenDetails();

 function notes(){
  const ownGuide=/^1\.4\.[01]$/.test(d.benchmark_version)&&progress&&p.reclassification;
  const core=progress?.active_counts||p.counts.scored_core,guide=ownGuide?null:document.querySelector('[data-assessment-guide]');
  const openScoring=p.formal_policy?text('三口径均按冻结量规核验','Frozen MC/RMC/SMC scoring'):
   text('SMC 已定义，MC／RMC 待定','SMC defined, MC/RMC pending');
  if(guide){
   const capacity=progress?.active_capacity??100;
   Object.assign(guide.dataset,{tasks:String(core.tasks),public:String(core.public),private:String(core.private),families:String(core.families),total:String(capacity)});
   const scope=guide.querySelector('.guide-scope');if(scope)scope.textContent=text(`${core.tasks}项计分任务（公开${core.public}／私有${core.private}） · ${core.families}个数学家族 · 本期${capacity}分`,`${core.tasks} scored tasks (${core.public} public / ${core.private} private) · ${core.families} families · ${capacity} active points`);
   const total=[...guide.querySelectorAll('h3')].find(n=>n.textContent==='1.3总分'||n.textContent==='1.3 overall scores');if(total)total.textContent=text('1.4总分','1.4 overall scores');
   if(!scored&&!guide.querySelector('[data-local-scope]')){
    const block=node('section',null,'guide-section');block.dataset.localScope='';
    block.append(node('h3',text('本版题目选择与独立分支','Current selection and separate branch')),
     node('p',text(`普通书面论证仍为12个家族：公开6、私有6；其中十个共同家族沿用原证据，两道替换题留空，不继承被替换题的成绩。另列${p.counts.open_problems.tasks}道开放无参考证明，0%计入总榜与画像。`,`Ordinary written arguments retain 12 families: 6 public and 6 private. Ten common families retain their source evidence; the two replacement tasks remain unmeasured. ${p.counts.open_problems.tasks} open problems form a separate branch with zero overall/profile weight.`)),
     node('p',text('开放题将新增进展、核心结题与交付分别审查；3小时首档（末20分钟封卷）与6小时长档单列。不合成70／30总分，未评保持空白。既有基线不计新增，完整结题须覆盖冻结核心。','Progress, core resolution and delivery are reviewed separately. The 3-hour track reserves the last 20 minutes for submission; the 6-hour track is separate. No 70/30 composite is applied. Unreviewed fields remain blank; baseline reproduction is not new progress.')));
    guide.querySelector('.assessment-guide-body')?.append(block);
   }
   if(scored){
    const weights=Object.fromEntries(d.policy.groups.map(group=>[group.id,group.weight]));
    const deliveries=[...guide.querySelectorAll('p')].find(n=>/^(固定交付共|45 fixed deliveries:)/.test(n.textContent));
    if(deliveries)deliveries.textContent=text(
     `固定交付共${core.deliveries}次：39项基础首答＋3轮Lean自查＋3轮独立开放研究＋5道开放证明。中性续答仍按各模型自己的失分集合选取，保留原规则与单独交付明细。`,
     `${core.deliveries} fixed deliveries: 39 base answers, 3 Lean self-checks, 3 independent-research rounds and 5 open proofs. Neutral continuations retain each model’s selected loss set, original rules and separate delivery evidence.`);
    const row=guide.querySelector('.guide-table tbody tr:last-child');
    if(row)row.cells[2].textContent=weights.independent_open_research+' / '+weights.independent_open_research+'%';
    const openRow=[...guide.querySelectorAll('.guide-table tbody tr')].find(r=>!r.cells[0].textContent);
    if(openRow){
     openRow.cells[0].textContent=text('开放证明','Open proofs');
     openRow.cells[1].textContent=text('5道等权','5 equal tasks');
     openRow.cells[2].textContent=String(weights.open_problems);
     openRow.cells[3].textContent=openScoring;
    }
    const oldSummary=guide.querySelector('.guide-summary-text span');
    if(oldSummary)oldSummary.textContent=text(
     `书面${weights.written}／Lean${weights.lean}／辅助研究${weights.research}／独立开放研究${weights.independent_open_research}／开放证明${weights.open_problems} · 满分100`,
     `Written ${weights.written} / Lean ${weights.lean} / Supporting ${weights.research} / Independent ${weights.independent_open_research} / Open proofs ${weights.open_problems} · 100 points`);
   }
   const totalBlock=total?.parentElement?.querySelector('p');if(totalBlock&&!scored)totalBlock.textContent=text('书面、Lean、辅助研究各30%，独立开放研究10%。沿用原有MC／RMC／SMC及固定分母；两道替换题未知，完整总分和总榜名次留空。十道共同题可在书面分类中单独对照。','Written, Lean and supporting research contribute 30% each; independent open research contributes 10%. Existing MC/RMC/SMC rules and fixed denominators remain. Two replacement tasks are unknown, so complete totals and overall ranks remain blank. The ten common written tasks have a separate comparison.');
   if(totalBlock&&scored)totalBlock.textContent=text(
    '开放证明五项等权，未核项保留未知区间。SMC 须按时正常交卷并完整解决核心。','The five open proofs have equal weights. Pending cases retain unknown intervals. SMC requires a timely normal final and a verified full solution.');
   if(scored&&!guide.querySelector('[data-local-scope]')){
    const block=node('section',null,'guide-section');block.dataset.localScope='';
    block.append(node('h3',text('开放证明的严格验收与交付','Strict open-proof review and delivery')),
     node('p',text('五题各占总榜2分。完整证明或合法完整反例须经独立核验且按时正常交卷；已评且核验未完成为0，不因难度豁免。未测、待核及系统故障保持未知，不按已测覆盖重新归一化。','Each task contributes two overall points. Full original proof or a legal full counterexample requires independent verification and timely normal delivery. Verified incompletion earns zero without difficulty exemptions. Unmeasured, pending and system-fault states retain fixed denominators.')),
     node('p',text('3 小时主档，末 20 分钟整理封卷，6 小时长档另列。攻坚进展、核心结题与交付分别显示。严格完成度轴直接读取本版 SMC。','The three-hour track reserves the final 20 minutes for submission. Six-hour runs remain separate. Progress, core resolution and delivery are reported independently. The completion axis reads this edition’s official SMC.')));
    if(p.formal_policy)block.append(node('p',text(
     '开放证明 MC 按经核验的 0／20／50／80／100 进展档计分，RMC 使用承诺扣罚。经确认未正常交卷时，RMC／SMC 为 0，MC 按合规截止前材料另审。系统故障保留未知。',
     'Open-proof MC uses verified progress levels of 0/20/50/80/100 and RMC applies supported claim penalties. Confirmed nondelivery gives zero RMC/SMC. MC requires admissible cutoff evidence. System failures remain unknown.')));
    guide.querySelector('.assessment-guide-body')?.append(block);
   }
  }
  panel.querySelector('.panel-desc').textContent=scored?
   text(`五题等权 · 总榜权重${p.open_problem_weight}% · ${openScoring}`,
    `Five equal tasks · ${p.open_problem_weight}% overall weight · ${openScoring}`):
   text('五题单列 · 总榜与画像权重0% · 未评留空','Five separate tasks · 0% overall/profile weight · unreviewed fields blank');
  if(scored){
   tab.textContent=text('开放证明','Open proofs');
   head.querySelector('h3').textContent=text('开放证明排行榜','Open proof leaderboard');
   const detailLabel=panel.querySelector('#local-open-detail-label');
   if(detailLabel)detailLabel.textContent=text('逐题进展与交付','Per-problem progress and delivery');
   renderOpen?.();
   if(!p.reclassification&&p.run_progress&&!document.getElementById('local-run-progress')){
    const details=node('details',null,'category-subcategories');details.id='local-run-progress';
    details.append(node('summary',text(p.run_progress.label||'Sol运行账本',p.run_progress.label?'Astra run ledger':'Sol run ledger')),
     node('p',text('仅显示真实发出、封卷及评审数量；没有相容旧证据的配置仍须补跑原核心，不继承旧总分。','Actual dispatch, sealing and review counts. Configurations without compatible prior evidence still require the original core; no inherited total.'),'panel-desc'));
    const wrap=node('div',null,'table-wrap'),t=node('table',null,'compact');t.id='local-run-progress-table';wrap.append(t);details.append(wrap);panel.append(details);
    table(t.id,[text('配置','Configuration'),text('已发卷','Dispatched'),text('已封卷','Sealed'),text('已审','Reviewed'),text('首次开始（新加坡）','First start (Singapore)')],p.run_progress.models.map(m=>[m.label,String(m.started),String(m.sealed),String(m.reviewed),m.first_started_at?new Date(m.first_started_at).toLocaleString('zh-CN',{timeZone:'Asia/Singapore'}):'']));
   }
  }
  const description=document.getElementById('leaderboard-desc');
  if(description)description.textContent=p.public_release?text('已结算配置 · 满分100','Settled configurations · 100-point scale'):progress?
   text(`1.4 本地预览 · 满分${progress.full_capacity} · 按已审贡献排序，各模型覆盖不同`,`1.4 local preview · ${progress.full_capacity}-point scale · Ordered by confirmed credit, with differing coverage`):scored?
   text('1.4 本地预览 · 未定总分留空 · 满分100','1.4 local preview · unresolved totals blank · 100 points'):
   text('公开＋私有 · 两道替换题未测，完整总分留空 · 满分100','Public + private · two replacements unmeasured; complete totals blank · 100 points');
  const profileProject=window.MGMathematicalProfile?.controller?.project();
  const profile=(!profileProject||profileProject==='overview')?document.getElementById('mathematical-profile-description'):null;
  if(profile&&!profile.textContent.includes('1.3'))profile.append(document.createTextNode(text(' · 沿用1.3已审证据，新题待补',' · retained 1.3 evidence; new-task evidence pending')));
  if(p.reclassification){
   const n=p.counts.open_problems.tasks;
   if(d.local_profile_axes&&profile){
    const link=node('a',text('查看开放证明分榜 →','Open-proof results →'));
    const url=new URL(location.href);url.searchParams.set('category','open_problems');
    url.searchParams.set('view-open_problems','table');url.hash='category-leaderboards';link.href=url.href;
    profile.replaceChildren(document.createTextNode(text(
     '开放证明占论证、原题忠实、数学深度、成果自足的 10%，占结论判断的 8%。',
     'Open proofs supply 10% of reasoning, fidelity, depth and self-contained results, and 8% of conclusion judgment.')),
     document.createTextNode(' '),link);
    const scope=document.getElementById('mathematical-profile-meanings-scope');
    if(scope&&d.local_profile_axes.conclusion_judgment){
     scope.textContent=text('论证、原题忠实、数学深度和成果自足采用90%更新后的原来源与10%开放证明。结论判断按72%基础题、8%开放证明、20%独立研究三稿合成。主动拓展保持28次机会。形式化、研究展开和数学品味维持各自分母。严格完成直接读取本版 SMC。','Reasoning, fidelity, depth and self-contained results use 90% updated baseline evidence and 10% open proofs. Conclusion judgment uses 72% baseline tasks, 8% open proofs and 20% independent research across three manuscripts. Initiative retains 28 opportunities. Formalization, open research and taste use their own denominators. Strict completion uses this edition’s SMC.');
    }else if(scope)scope.textContent=text('论证、忠实、深度、闭合采用90%更新后的原来源＋10%五题开放证明。审辨保留OET品味RMC的20%子层，其余80%内再作90/10。主动性保持28机会；形式化、开放研究能力与数学品味不添加开放证明。严格完成度直接取本版SMC。','Reasoning, fidelity, depth and closure use90% updated source plus10% five-open-proof evidence. Discernment keeps20% OET taste RMC and applies90/10 within its remaining80%. Initiative retains28 opportunities. Formalization, open capability and taste gain no open-proof weight. Completion reads official SMC.');
    const coverage=document.getElementById('mathematical-profile-coverage-note');
    if(coverage)coverage.textContent=text('各轴固定分母分别保留：原能力35家族、深度28家族/69机会权重、主动性28机会；开放块5题等权。表内覆盖数只说明已评槽位，实际权重按各轴层次计算。未测和待审核不是0，不按已测重归一化。','Fixed denominators:35 baseline families,28 depth families/69 opportunity weight,28 initiative opportunities, and5 equal open proofs. Coverage counts reviewed slots; weights follow each axis layer. Unknowns are not zero or renormalized.');
   }
   panel.querySelector('.panel-desc').textContent=text(
    `${n}题固定等权 · 总榜权重${p.open_problem_weight}% · 未测项留空`,
    `${n} fixed equal tasks · ${p.open_problem_weight}% overall · Unmeasured tasks blank`);
   if(guide){
    const totalHeading=[...guide.querySelectorAll('h3')].find(el=>el.textContent==='1.4总分'||el.textContent==='1.4 overall scores');
    const totalBlock=totalHeading?.parentElement?.querySelector('p');
    if(totalBlock)totalBlock.textContent=text('书面30／Lean25／辅助研究25／独立开放研究10／开放证明10。开放证明固定5题，每题占总榜2分。按各配置的实际已审证据计入总榜，未审和未测保留区间。','Written 30 / Lean 25 / Supporting 25 / Independent 10 / Open proofs 10. Five fixed open tasks contribute two points each. The board uses confirmed evidence for each configuration and retains bounds for pending and unmeasured slots.');
    if(!guide.querySelector('[data-reclassification-scope]')){
     const section=node('section',null,'guide-section');section.dataset.reclassificationScope='';
     section.append(node('h3','本版证明分组与时限'),node('p','有参考解的证明仍为12个家族，原权重不变；三道新迁入题各自限时3小时，其他题原预算不变。三题候选仅见原题，参考解和评审留在编审侧。四档Sol的12份原3小时首答按实际来源承接，不重测；Sol 6.1 Max三切分保留原耗时2:35:14。'),node('p','这三道3小时证明题的新执行口径：中性时间提醒，超时只收卷一次，不再给额外整理时段，不重试。实收答卷独立评MC／RMC，超时SMC为0。开放证明不重试。已在运行的原生会话保留各自真实旧条件，不热改、不重开；新提醒与收卷配置另行记录其生效范围。'),node('p','开放证明含GHZ、幺半群、CAT、四色词容量和双点外代数融合五题，每题占总榜2分。幺半群已有经核验完整答卷。参考状态逐题列示，正式覆盖按各配置实际已审记录更新。'));
     guide.querySelector('.assessment-guide-body')?.append(section);
    }
   }
  }
  if(progress){
   const figure=document.getElementById('chart-groups')?.closest('figure');
   const caption=figure?.querySelector('.chart-caption > span');
   if(caption)caption.textContent=text(`已审贡献 · 0–${progress.full_capacity}分`,`Confirmed credit · 0–${progress.full_capacity} points`);
   const chartNote=figure?.querySelector('.chart-note');if(chartNote)chartNote.textContent=text('未测项保留区间。','Unmeasured items retain their intervals.');
   document.querySelector('#chart-groups')?.closest('.horizontal-chart')?.setAttribute('aria-label',
    text(`已审贡献，总分刻度0至${progress.full_capacity}分`,`Confirmed credit, overall scale 0 to ${progress.full_capacity} points`));
  }
  const runHistory=document.querySelector('#execution-anomalies .run-history-body');
  const attempts=d.models.flatMap(model=>(model.retry?.combined?.local_open_attempts||[])
   .map(attempt=>({model,attempt})));
  if(runHistory&&attempts.length){
   let saved=runHistory.querySelector('[data-local-open-attempts]');
   if(!saved){saved=node('div');saved.dataset.localOpenAttempts='';runHistory.prepend(saved)}
   saved.replaceChildren(...attempts.map(({model,attempt})=>node('p',text(
    `${model.label} · 开放证明 ${attempt.case_id} · 尝试 ${attempt.attempts} 次 · 重试 ${attempt.retries} 次 · 采用第 ${attempt.selected_attempt} 次`,
    `${model.label} · Open proof ${attempt.case_id} · ${attempt.attempts} attempts · ${attempt.retries} retries · Attempt ${attempt.selected_attempt} adopted`),'panel-foot')));
  }
  document.querySelectorAll('a[href]').forEach(link=>{
   const url=new URL(link.href,document.baseURI);
   if(!document.querySelector('meta[name="math-gauge-model-details"]')&&url.origin===location.origin&&/(?:^|\/)models\/[^/]+\/(?:index\.html)?$/.test(url.pathname)&&url.searchParams.get('edition')===d.benchmark_version){url.searchParams.set('edition',p.source_edition);link.href=url.href;link.dataset.fixedEdition=p.source_edition;link.title=text('查看1.3来源版详情','View source-edition 1.3 details')}
   if(url.origin===location.origin&&url.pathname.endsWith('/method.html')&&url.searchParams.get('edition')===d.benchmark_version){link.href='#assessment-guide';link.dataset.fixedEdition=d.benchmark_version}
  });
 }
 if(!p.reclassification){
  const common=node('details',null,'category-subcategories');common.id='local-common-written';
  const commonCount=p.counts.ordinary?.common_families??10;
  common.append(node('summary',commonCount===10?'共同十题对照':`共同${commonCount}题对照`),node('p',`固定${commonCount}个共同家族，独立分母；不是完整总分。`,'panel-desc'));
  const commonWrap=node('div',null,'table-wrap'),commonTable=node('table',null,'compact subcategory-table');commonTable.id='local-common-written-table';
  commonWrap.append(commonTable);common.append(commonWrap);source.append(common);
  table(commonTable.id,[text('模型','Model'),'SMC','RMC','MC'],d.models.map(m=>[m.label,...['SMC','RMC','MC'].map(mode=>f(localRows.get(m.id).common_written[mode].exact))]));
 }
 renderOpen?.();
 window.addEventListener('mg:updated',()=>queueMicrotask(notes));
 window.addEventListener('mg:edition-ready',notes);
})();
