/* Private opt-in data, mounted into the existing category/profile components. */
(() => {
 'use strict';
 const M=window.MG,p=M?.d.local_edition_preview;
 if(!p)return;
 const {d,state,node,table,f}=M,english=()=>state.lang==='en',text=(zh,en)=>english()?en:zh;
 const localRows=new Map(p.models.map(row=>[row.id,row]));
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
 const common=node('details',null,'category-subcategories');common.id='local-common-written';
 common.append(node('summary','共同十题对照'),node('p','固定十个共同家族，独立分母；不是完整总分。','panel-desc'));
 const commonWrap=node('div',null,'table-wrap'),commonTable=node('table',null,'compact subcategory-table');commonTable.id='local-common-written-table';
 commonWrap.append(commonTable);common.append(commonWrap);source.append(common);
 function renderOpen(){
  const key=problem.value,timing=stratum.value;
  const labels={unreviewed:'',unresolved:'未结',pending:'待核','verified-complete':'已核完整','refuted-claim':'已驳回主张'};
  table(openTable.id,[text('模型','Model'),text('已核新增 0–3','Verified progress 0–3'),text('核心结题','Core'),text('按时正常交卷','Normal delivery'),text('证据边界','Evidence boundaries'),text('可接力性','Handoff')],[...d.models,...(d.local_open_models||[])].map(m=>{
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
 function notes(){
  const core=p.counts.scored_core,guide=document.querySelector('[data-assessment-guide]');
  if(guide){
   Object.assign(guide.dataset,{tasks:String(core.tasks),public:String(core.public),private:String(core.private),families:String(core.families)});
   const scope=guide.querySelector('.guide-scope');if(scope)scope.textContent=text(`${core.tasks}项计分任务（公开${core.public}／私有${core.private}） · ${core.families}个数学家族 · 总分100`,`${core.tasks} scored tasks (${core.public} public / ${core.private} private) · ${core.families} families · 100 points`);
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
     openRow.cells[3].textContent=text('SMC核验；MC／RMC口径待定','SMC assessment; MC/RMC scoring pending');
    }
    const oldSummary=guide.querySelector('.guide-summary-text span');
    if(oldSummary)oldSummary.textContent=text(
     `书面${weights.written}／Lean${weights.lean}／辅助研究${weights.research}／独立开放研究${weights.independent_open_research}／开放证明${weights.open_problems} · 满分100`,
     `Written ${weights.written} / Lean ${weights.lean} / Supporting ${weights.research} / Independent ${weights.independent_open_research} / Open proofs ${weights.open_problems} · 100 points`);
   }
   const totalBlock=total?.parentElement?.querySelector('p');if(totalBlock&&!scored)totalBlock.textContent=text('书面、Lean、辅助研究各30%，独立开放研究10%。沿用原有MC／RMC／SMC及固定分母；两道替换题未知，完整总分和总榜名次留空。十道共同题可在书面分类中单独对照。','Written, Lean and supporting research contribute 30% each; independent open research contributes 10%. Existing MC/RMC/SMC rules and fixed denominators remain. Two replacement tasks are unknown, so complete totals and overall ranks remain blank. The ten common written tasks have a separate comparison.');
   if(totalBlock&&scored)totalBlock.textContent=text('开放证明的SMC按五项等权核验。须正常交卷并完整解决核心才通过。未核项保留未知区间。MC／RMC计分口径待定。','Open proof SMC uses five equally weighted tasks. A pass requires normal delivery and verified full resolution of the core. Unreviewed items retain unknown intervals. MC/RMC scoring policies are pending.');
   if(scored&&!guide.querySelector('[data-local-scope]')){
    const block=node('section',null,'guide-section');block.dataset.localScope='';
    block.append(node('h3',text('开放证明的严格验收与交付','Strict open-proof review and delivery')),
     node('p',text('五题各占总榜2分。完整证明或合法完整反例须经独立核验且按时正常交卷；已评且核验未完成为0，不因难度豁免。未测、待核及系统故障保持未知，不按已测覆盖重新归一化。','Each task contributes two overall points. Full original proof or a legal full counterexample requires independent verification and timely normal delivery. Verified incompletion earns zero without difficulty exemptions. Unmeasured, pending and system-fault states remain unknown with fixed denominators.')),
     node('p',text('3小时主档，最后20分钟整理封卷；6小时长档另列。攻坚进展0–3、核心结题与交付分别显示，进展不能累积换完整解。MC／RMC数值档、扣分和70／30组内组合尚未确认，只保留评审证据与待决状态。严格完成度轴直接读取本版SMC，不再重复混合。','The primary track is three hours, reserving the last 20 minutes for submission; six-hour runs remain separate. Progress, core resolution and delivery are distinct. MC/RMC brackets, deductions and a 70/30 blend are unconfirmed; evidence and pending states are retained. The completion axis directly reads this edition’s SMC.')));
    guide.querySelector('.assessment-guide-body')?.append(block);
   }
  }
  panel.querySelector('.panel-desc').textContent=scored?
   text(`五题等权 · 总榜权重${p.open_problem_weight}% · MC／RMC口径待定`,
    `Five equal tasks · ${p.open_problem_weight}% overall weight · MC/RMC scoring pending`):
   text('五题单列 · 总榜与画像权重0% · 未评留空','Five separate tasks · 0% overall/profile weight · unreviewed fields blank');
  if(scored){
   tab.textContent=text('开放证明','Open proofs');
   head.querySelector('h3').textContent=text('开放证明排行榜','Open proof leaderboard');
   panel.querySelector('#local-open-detail-label').textContent=text('逐题进展与交付','Per-problem progress and delivery');
   renderOpen();
   if(p.run_progress&&!document.getElementById('local-run-progress')){
    const details=node('details',null,'category-subcategories');details.id='local-run-progress';
    details.append(node('summary',text('Sol运行账本','Sol run ledger')),
     node('p',text('仅显示真实发出、封卷及评审数量；没有相容旧证据的配置仍须补跑原核心，不继承旧总分。','Actual dispatch, sealing and review counts. Configurations without compatible prior evidence still require the original core; no inherited total.'),'panel-desc'));
    const wrap=node('div',null,'table-wrap'),t=node('table',null,'compact');t.id='local-run-progress-table';wrap.append(t);details.append(wrap);panel.append(details);
    table(t.id,[text('配置','Configuration'),text('已发卷','Dispatched'),text('已封卷','Sealed'),text('已审','Reviewed'),text('首次开始（新加坡）','First start (Singapore)')],p.run_progress.models.map(m=>[m.label,String(m.started),String(m.sealed),String(m.reviewed),m.first_started_at?new Date(m.first_started_at).toLocaleString('zh-CN',{timeZone:'Asia/Singapore'}):'']));
   }
  }
  const description=document.getElementById('leaderboard-desc');
  if(description)description.textContent=scored?
   text('1.4 本地预览 · 未定总分留空 · 满分100','1.4 local preview · unresolved totals blank · 100 points'):
   text('公开＋私有 · 两道替换题未测，完整总分留空 · 满分100','Public + private · two replacements unmeasured; complete totals blank · 100 points');
  const profile=document.getElementById('mathematical-profile-description');if(profile&&!profile.textContent.includes('1.3'))profile.append(document.createTextNode(text(' · 沿用1.3已审证据，新题待补',' · retained 1.3 evidence; new-task evidence pending')));
  for(const id of ['answer-times','cost-reference','cost-frontier','gap-diagnostics']){
   const section=document.getElementById(id);if(!section||section.querySelector('[data-local-source]'))continue;
   const note=node('p',text('沿用1.3来源快照；本版新题运行和资源用量另记于私有运行账本。','Retained 1.3 snapshot; new-task execution and resource use are recorded separately in the private ledger.'),'panel-desc');note.dataset.localSource='';section.querySelector('.panel-head')?.after(note);
  }
  document.querySelectorAll('a[href]').forEach(link=>{
   const url=new URL(link.href,document.baseURI);
   if(url.origin===location.origin&&/(?:^|\/)models\/[^/]+\/(?:index\.html)?$/.test(url.pathname)&&url.searchParams.get('edition')===d.benchmark_version){url.searchParams.set('edition',p.source_edition);link.href=url.href;link.dataset.fixedEdition=p.source_edition;link.title=text('查看1.3来源版详情','View source-edition 1.3 details')}
   if(url.origin===location.origin&&url.pathname.endsWith('/method.html')&&url.searchParams.get('edition')===d.benchmark_version){link.href='#assessment-guide';link.dataset.fixedEdition=d.benchmark_version}
  });
 }
 table(commonTable.id,[text('模型','Model'),'SMC','RMC','MC'],d.models.map(m=>[m.label,...['SMC','RMC','MC'].map(mode=>f(localRows.get(m.id).common_written[mode].exact))]));
 renderOpen();
 window.addEventListener('mg:updated',()=>queueMicrotask(notes));
 window.addEventListener('mg:edition-ready',notes);
})();
