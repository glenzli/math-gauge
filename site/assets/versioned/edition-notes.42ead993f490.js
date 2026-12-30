/* Version and publication notes consume saved values, never mathematical weights. */
(() => {
 'use strict';
 const {d,state,node,result,f}=MG,main=document.querySelector('main');if(!main)return;
 const isIndependent=(d.ui_base_edition||d.benchmark_version)==='1.3.0'&&!!d.research_preview;
 const retestEdition=window.MGEdition?.selected==='1.4.1';
 const currentGuide=(d.benchmark_version==='1.4.0'||retestEdition)&&d.active_score&&d.local_edition_preview?.reclassification;
 const retainedV7=d.benchmark_version==='1.3.0'&&d.research_preview?.schema==='math-gauge.research-board-preview/v7'
  &&d.score_construct==='independent-research-item-weights-v0.1.0'&&!!d.research_preview.item_weights;
 const strictCredit=isIndependent&&(['math-gauge.research-board-preview/v4','math-gauge.research-board-preview/v5','math-gauge.research-board-preview/v6'].includes(d.research_preview.schema)||retainedV7||d.benchmark_version==='1.4.0'&&!!d.local_edition_preview?.reclassification&&['math-gauge.research-board-preview/v7','math-gauge.research-board-preview/v8'].includes(d.research_preview.schema));
 const opportunityInitiative=isIndependent&&!!d.research_initiative;
 const valueRevision=strictCredit||isIndependent&&d.research_preview.schema==='math-gauge.research-board-preview/v3';
 const isRevision=d.benchmark_version==='1.2.0'||isIndependent,english=()=>state.lang==='en';
 const text=(zh,en)=>english()?en:zh;
 const section=(id,title,collapsible=false)=>{
  let panel=document.getElementById(id);
  if(!panel){
   const board=document.getElementById('leaderboard'),isContinuation=id==='revision-score-change';
   const insideBoard=isContinuation&&currentGuide&&board;
   const classes=insideBoard?'category-subcategories revision-disclosure':
    'panel '+(collapsible?'subboard revision-disclosure':'edition-notes-panel');
   panel=node(collapsible?'details':'section',null,classes);
   panel.id=id;panel.setAttribute('data-original','');
   if(insideBoard)board.insertBefore(panel,board.querySelector(':scope > .run-conditions'));
   else{
    let anchor=board||main.querySelector('.context-panel')||main.querySelector('section');
    if(isContinuation&&board)anchor=board.nextElementSibling;
    if(id==='partial-tests')anchor=main.querySelector('.footer');
    main.insertBefore(panel,anchor);
   }
  }
  const heading=node(collapsible?'summary':'h2');
  if(collapsible)heading.append(node('strong',title));else heading.textContent=title;
  panel.replaceChildren(heading);return panel;
 };
 function oldLink(label,mid,edition='1.1.0'){
  const page=window.MGEdition?.page||'index.html',depth=page.split('/').length-1;
  const url=new URL('../'.repeat(depth)+(mid?'models/'+encodeURIComponent(mid)+'/index.html':'index.html'),location.href);
  url.searchParams.set('edition',edition);url.searchParams.set('lang',state.lang);url.searchParams.set('score','partial');
  const link=node('a',label);link.href=url.href;link.setAttribute('data-fixed-edition',edition);return link;
 }
 const signed=value=>{if(value==null)return '—';const rounded=value.toFixed(2);return Number(rounded)===0?'0.00':(value>0?'+':'')+rounded;};
 const fullRate=value=>{
  if(!value||!value.selected)return '—';
  const rate=value.full_rate,count=value.full_count,percent=v=>(v*100).toFixed(1).replace(/\.0$/,'')+'%';
  if(!rate||!count||rate.lower==null||rate.upper==null)return '—';
  const label=rate.exact==null?percent(rate.lower)+'–'+percent(rate.upper):percent(rate.exact);
  return label+' ('+(count.exact==null?count.lower+'–'+count.upper:count.exact)+'/'+value.selected+')';
 };
 const completionFor=model=>model.neutral_revision_completion?.settled?model.neutral_revision_completion:null;
 const compareKnown=(left,right,direction)=>{
  const a=Number.isFinite(left),b=Number.isFinite(right);
  return a&&b?direction*(left-right):a?-1:b?1:0;
 };
 function compareContinuation(a,b){
  const ac=completionFor(a),bc=completionFor(b);
  return compareKnown(ac?.selected>0?ac.full_rate?.exact:null,bc?.selected>0?bc.full_rate?.exact:null,-1)
   ||compareKnown(ac?.selected,bc?.selected,1)
   ||compareKnown(a.neutral_revision_delta?.strict,b.neutral_revision_delta?.strict,-1)
   ||compareKnown(a.neutral_revision_delta?.partial,b.neutral_revision_delta?.partial,-1)
   ||compareKnown(a.neutral_revision_delta?.capability,b.neutral_revision_delta?.capability,-1)
   ||MG.compareModelOrder(a,b);
 }
 function table(panel,headers,rows){const wrap=node('div',null,'table-wrap'),table=node('table',null,'compact'),head=table.createTHead().insertRow(),body=table.createTBody();headers.forEach(title=>head.append(node('th',title)));rows.forEach(values=>{const row=body.insertRow();values.forEach(value=>{const cell=row.insertCell();typeof value==='string'?cell.textContent=value:cell.append(value)})});wrap.append(table);panel.append(wrap)}
 function revisionDetails(panel){
  const pending=d.pending_models,details=node('details',null,'guide-details');
  const adoptedResearch=(d.research_preview?.rows??[]).filter(row=>row.coverage?.reviewed===1).length;
  details.append(node('summary',pending?(isIndependent?text('首答诊断与来源版记录（'+pending.length+'）','First-answer diagnostics and source-edition records ('+pending.length+')'):text('首答诊断与待续答模型（'+pending.length+'）','First-answer diagnostics and pending models ('+pending.length+')')):text('首答诊断与评审详情','First-answer diagnostics and review details')));
  if(d.models&&pending)details.append(node('p',isIndependent?text('本版已采用'+adoptedResearch+'个模型的独立研究；另有'+pending.length+'条既有成绩未纳入本版，仍可在来源版查看。','Independent-research results are adopted for '+adoptedResearch+' models; '+pending.length+' existing records are not included in this edition and remain available in their source edition.'):text('本版已有'+d.models.length+'个模型完成；其余'+pending.length+'个待续答，不继承新成绩。','This edition has '+d.models.length+' completed models; '+pending.length+' remain pending and do not inherit new scores.')));
  details.append(node('p',isIndependent?text('两率、额外研究观察与原错误明细仍是首答诊断；当前数学画像采用含已接纳续答的能力阶段。','Content rates, extra-research observations and original error details remain first-answer diagnostics; the current mathematical profile includes adopted continuations.'):text('两率、额外研究观察与原错误明细仍是首答诊断；数学画像可独立切换首答和含续答。','Content rates, extra-research observations and original error details remain first-answer diagnostics; mathematical profiles have a separate first-answer / with-continuation selector.')));
  const reviewers=d.model?.neutral_revision?.reviewer_ids;
  if(reviewers?.length)details.append(node('p',text('续答审核者（公开原评记录）：','Continuation reviewers (public source reviews): ')+reviewers.join(' · ')));
  details.append(oldLink(text('查看1.1首答成绩与诊断 →','View 1.1 first-answer results and diagnostics →')));
  if(pending){const list=node('ul',null,'neutral-pending-list');pending.forEach(model=>{const li=node('li');li.append(oldLink(model.label+' · 1.1',model.id));list.append(li)});details.append(list)}
  panel.append(details);
  return details;
 }
 function assessmentGuideV140(shell){
  const {active_weights:weights,active_counts:active,full_capacity:full}=d.active_score;
  const {ordinary,open_problems:open}=d.local_edition_preview.counts;
  const {taste,capacity:researchCapacity}=d.research_preview.item_weights;
  const researchPoints=retestEdition&&d.active_score.supporting_research_points;
  const researchWeights=researchPoints?text(
   `4 项背景核查、5 项想法手稿化、6 项命题拓展，分别占总分 ${researchPoints['background-check']}、${researchPoints['manuscript-completion']}、${researchPoints['theorem-extension']} 分。`,
   `Four background checks, five idea-to-manuscript tasks and six theorem extensions contribute ${researchPoints['background-check']}, ${researchPoints['manuscript-completion']} and ${researchPoints['theorem-extension']} points to the overall score.`):text(
   '4 项背景核查、5 项想法手稿化、6 项命题拓展，三个子类等权。',
   'Four background checks, five idea-to-manuscript tasks and six theorem extensions. The three subcategories are equally weighted.');
  const common=ordinary.common_families,advanced=ordinary.families-common;
  const title=retestEdition?text('1.4.1 评测指南','1.4.1 assessment guide'):text('1.4 评测指南','1.4 assessment guide');
  Object.assign(shell.dataset,{tasks:String(active.tasks),public:String(active.public),
   private:String(active.private),families:String(active.families),total:String(full)});
  const summary=node('summary'),brief=node('span',null,'guide-summary-text');
  brief.append(node('strong',title),node('span',text(
   `书面证明 ${weights.written}／Lean ${weights.lean}／辅助研究 ${weights.research}／独立开放研究 ${weights.independent_open_research}／开放证明 ${weights.open_problems} · 满分 ${full}`,
   `Written proofs ${weights.written} / Lean ${weights.lean} / Supporting research ${weights.research} / Independent open research ${weights.independent_open_research} / Open proofs ${weights.open_problems} · ${full} points`)),
   node('small',text('展开查看题目构成、计分与作答规则','Expand for task composition, scoring and delivery rules')));
  summary.append(brief);
  const guide=node('div',null,'assessment-guide-body'),head=node('div',null,'guide-head');
  Object.assign(guide.dataset,shell.dataset);
  shell.replaceChildren(summary,guide);
  shell.setAttribute('aria-label',title);
  head.append(node('h3',text('题库范围','Task scope')));
  guide.append(head,node('p',text(
    `本期 ${active.tasks} 项任务（公开 ${active.public}／非公开 ${active.private}），${active.families} 个数学家族，${active.deliveries} 次规定交付，其中包括 ${open.tasks} 道开放证明。中性续答另计。`,
    `${active.tasks} tasks (${active.public} public, ${active.private} nonpublic), ${active.families} mathematical families and ${active.deliveries} prescribed deliveries, including ${open.tasks} open proofs. Neutral continuations are counted separately.`),'guide-scope'));
  const taxonomy=node('table',null,'guide-table'),header=taxonomy.createTHead().insertRow();
  [text('题型','Category'),text('任务范围','Tasks'),text('分值','Points'),text('组成与权重','Composition and weights')].forEach(label=>{
   const cell=node('th',label);cell.scope='col';header.append(cell);
  });
  const groups=[
   [text('书面证明','Written proofs'),text(`${ordinary.families} 个书面论证家族＋4 项论证审阅`,`${ordinary.families} written argument families and 4 argument reviews`),String(weights.written),
    text(`基础证明 ${common} 个家族（公开 ${ordinary.public}、非公开 ${common-ordinary.public}）＋高难度非公开证明 ${advanced} 个家族。书面论证与论证审阅按 25∶10 分配。`,
      `${common} foundational proof families (${ordinary.public} public and ${common-ordinary.public} nonpublic) and ${advanced} high-difficulty nonpublic proof families. Written arguments and reviews are weighted 25:10.`)],
   ['Lean',text('8 项首答＋整章 3 轮自查','8 first answers and 3 chapter self-check rounds'),String(weights.lean),
    text('4 项语义审计、4 项形式化及固定三轮对齐自查，按 10∶15∶10 分配。','Four semantic audits, four formalizations and three fixed alignment self-checks, weighted 10:15:10.')],
   [text('辅助研究','Supporting research'),text('15 项首答','15 first answers'),String(weights.research),
    researchWeights],
   [text('独立开放研究','Independent open research'),text('1 题，连续 3 稿','1 task, 3 consecutive manuscripts'),String(weights.independent_open_research),
    text(`数学品味与研究能力按 ${taste}∶${researchCapacity} 合成题分。`,`Mathematical taste and research capacity are combined at ${taste}:${researchCapacity}.`)],
   [text('开放证明','Open proofs'),text(`${open.tasks} 道独立首答`,`${open.tasks} independent first answers`),String(weights.open_problems),
    text('五题等权，每题 2 分，审阅和交付单列。','Five equal tasks at two points each, with review and delivery reported separately.')]
  ];
  const body=taxonomy.createTBody();
  groups.forEach(([name,tasks,points,composition])=>{
   const row=body.insertRow(),label=node('th',name);label.scope='row';row.append(label);
   [[tasks,'guide-category-tasks'],[points,'guide-category-share'],[composition,'guide-category-parts']].forEach(([value,cls])=>{
    const cell=row.insertCell();cell.className=cls;cell.textContent=value;
   });
  });
  guide.append(taxonomy,node('p',text(
   '高难度非公开证明的设计思路来自近期 RH、VNP 等证明手稿。考生只接收题面和允许的材料，参考解与评审标准由编审保管。',
   'High-difficulty nonpublic proofs draw design ideas from recent proof manuscripts, including RH and VNP. Candidates receive the task and permitted materials. References and review criteria remain with the evaluators.'),'guide-scope'));
  const explain=(heading,content)=>{
   const block=node('section',null,'guide-section');
   block.append(node('h3',heading),node('p',content));guide.append(block);return block;
  };
  const scores=explain(text('总分怎么算','How totals are calculated'),text(
   `每种口径先按任务验收并合并同家族的变体。书面证明、Lean、辅助研究、独立开放研究、开放证明的百分制分数依次乘以 ${weights.written}%／${weights.lean}%／${weights.research}%／${weights.independent_open_research}%／${weights.open_problems}% 后相加。总分刻度为 0–${full}。`,
   `For each score mode, assess the tasks and combine variants within families. Add the written, Lean, supporting research, independent open research and open proof percentages weighted at ${weights.written}% / ${weights.lean}% / ${weights.research}% / ${weights.independent_open_research}% / ${weights.open_problems}%. The overall scale is 0–${full}.`));
  scores.append(node('p',text(
   '总榜按已审贡献排序。未测、待核和未决系统问题保留固定分母与区间，无证据的分项留空，已核的零分照实显示。替换题仅采用本题已核答卷。严格完成度直接读取本期 SMC。',
   'The leaderboard orders confirmed credit. Untested work, pending review and unresolved system issues keep their fixed denominators and intervals. Unmeasured entries stay blank and adjudicated zeros are shown. Replacement slots use verified answers to their own tasks. The completion axis reads the current leaderboard SMC.')));
  const flow=explain(text('作答、时限与封卷','Answering, deadlines and submission'),text(
   '每项首答在独立上下文中作答，可用本地工具和预置公共依赖，禁止外部检索与工具联网。按各题限时捕获首次正常交卷。原稿、明确交付的文件与实际运行条件分别留档。',
   'First answers use independent contexts. Local tools and installed public dependencies are allowed. External retrieval and tool networking are prohibited. The first normal final is captured within the task’s time limit. Original answers, explicitly delivered files and actual run conditions are preserved.'));
  if(retestEdition){
   flow.append(node('p',text(
    '执行政策 v4 的新施考中，开放证明超时直接收卷，其余交付首次超时可同条件重试一次。每次确认单次生成触顶后，只要原会话可接续且当前阶段还有时间，就继续同一次作答或收卷。整题累计输出和续接预留不设上限，各段用量均留档。正式时限内收到首份有效终稿，三分按原量规评。',
    'Under execution policy v4, open proofs enter collection on timeout. Other deliveries may retry once on the same terms. After each verified native per-generation output cap, continue the same attempt if the session can resume and the current phase has time remaining. There is no aggregate output or continuation-reserve limit. All segment usage is recorded. The first valid final within the formal deadline is scored under the original rubric.')),
    node('p',text(
     '开放证明超时、其他交付重试仍超时时，在同一会话开启一次 15 分钟收卷窗。有效补交稿按原量规评 MC、RMC，SMC 为 0。收卷窗结束仍无有效终稿，MC、RMC、SMC 全部为 0。历史答卷保留其实际冻结的执行条件。',
     'An open-proof timeout or a second timeout for other deliveries opens one 15-minute collection window in the same session. A valid submission in that window is scored for MC and RMC under the original rubric, with zero SMC. If the window closes without a valid final, all three scores are zero. Historical deliveries retain their actual execution conditions.')));
   const policy=node('a',text('1.4.1 新施考执行政策','1.4.1 policy for new exams'));
   policy.href='versions/1.4.1/exam-execution-policy.json';
   flow.append(policy);
  }else flow.append(node('p',text(
   '三道新增高难度证明各限 3 小时，最后 20 分钟在时限内整理交卷。新执行协议发中性时间提醒，超时只强制收卷一次，无额外 10 分钟整理时段，也不重试。实收答卷独立评 MC／RMC，超时 SMC 为 0。开放证明的首答也各限 3 小时，且不重试。',
   'The three new three-hour proofs each reserve the final 20 minutes within the limit for preparation and submission. The new execution protocol gives neutral time notices and collects the answer once on timeout, with no extra 10-minute preparation window or retry. The collected answer is independently assessed for MC/RMC. A timeout gives SMC of zero. Open proofs also have one three-hour first answer and no retries.')));
  flow.append(node('p',text(
   '整章 Lean 在首答后固定作三轮对齐自查。独立开放研究在同一求解会话内依次交付探索、推进、自审核定稿三稿，每轮先封卷再下发下一轮；无方向反馈或额外续答。',
   'Whole-chapter Lean uses three fixed alignment self-checks after the first answer. Independent open research delivers exploration, development and a self-audited manuscript in one solving session. Each round is sealed before the next prompt, without directional feedback or an additional continuation.')));
  flow.append(node('p',text(
   '背景核查区分原始判断与下游计算；命题拓展分别核验基线判断和新增研究，完成给定基线本身不自动获得拓展分；想法手稿化要求完成指定数学目标、必要依赖与表示之间的桥梁。篇幅、关键词和工具次数不代替成果。',
   'Background checks separate the initial judgment from downstream computation. Theorem extension reviews the baseline judgment and additional research separately; solving the baseline alone does not earn extension credit. Idea-to-manuscript tasks require the requested mathematical goals, dependencies and representation bridges. Length, keywords and tool counts do not replace results.')));
  const review=explain(text('评审与三种指标','Review and the three scores'),text(
   '评审核对原稿的主张、证明、假设和适用范围，接受独立有效的等价路线。三道新增三小时证明如主张完整，须独立复核。AI 评审与人工批准分开记录。',
   'Reviews check the claims, proofs, assumptions and scope of the original submission. Valid alternative routes are accepted. Claims of complete solutions on the three new three-hour proofs require a separate verification. AI reviews and human approval are recorded separately.'));
  const definitions=node('dl',null,'guide-metrics');
  [['MC',text('计算经核验的有效数学成果，包括成立的部分进展。','Credits verified mathematical results, including valid partial progress.')],
   ['RMC',text('在有效成果上按有据的错误、越界主张及误报扣分。','Credits valid work after supported deductions for errors, scope overreach and false claims.')],
   ['SMC',text('默认排序指标。书面证明及审阅按整题验收，Lean 自查按完整三轮轨迹验收。独立开放研究保留通过检查对应的净信用。','The default sort. Written proofs and reviews use whole-task acceptance and Lean self-checks use the full three-round trajectory. Independent open research retains the net credit of passed checks.')]].forEach(([name,meaning])=>{
   const entry=node('div');entry.append(node('dt',name),node('dd',meaning));definitions.append(entry);
  });
  review.append(definitions,node('p',text(
   '开放证明的 MC 采用 0／20／50／80／100 的核验进展档，RMC 扣除有据的数学错误。SMC 须按时正常交卷，并经独立核验完整证明或合法完整反例。未解决仍可有经核实的进展。参考状态逐题记录。',
   'Open-proof MC uses verified progress levels of 0/20/50/80/100 and RMC applies supported claim deductions. SMC requires timely normal submission and independent verification of a full proof or valid full counterexample. Verified progress can receive credit on unresolved problems. Reference status is recorded per task.')));
  review.append(node('h4',text('独立开放研究怎样审','How independent open research is reviewed')),
   node('p',text(
    '三轮全部参与评审。数学品味既看是否借给定结构得到有价值的数学内容，也看前两稿的研究主线、终稿的核查和取舍；仅保持结构或堆积平凡结论不足以高分，有价值且边界明确的具体模型也可获得正面评价。研究能力按预设范围逐方向核实成果深度、条件、证明和边界，只提到方向或浅尝几步不算充分完成。有效早期成果可作为证据，后轮推翻或收窄必须照实处理，重复成果不重复计分。',
    'All three rounds are reviewed. Taste considers valuable mathematics obtained from the supplied structure, the first two manuscripts’ research direction, and the final manuscript’s verification and selection. Merely retaining the structure or accumulating trivial results is insufficient. Valuable concrete models with explicit boundaries can earn positive credit. Capacity verifies depth, assumptions, proofs and limits direction by direction within the defined scope; naming a direction or taking a few preliminary steps is insufficient. Valid earlier results remain evidence, later refutations and restrictions are respected, and repetitions are not counted twice.')),
   node('p',text(
    '研究主动性另按超出必做题面的可核验成果进入数学画像，不再作为这道题的第三个计分分量。本轮新增证明答卷固定由 Sol 6.1 Max 独立评审；主审判完整时，再由新上下文复核完整性。画像各轴依各自证据判断，不能直接用题分或耗时替代。',
    'Research initiative enters the mathematical profile through verified work beyond the required task, rather than as a third score component here. New proof answers in this wave are independently reviewed by Sol 6.1 Max; primary judgments of completeness receive a fresh-context completeness check. Profile axes use their own evidence rather than task scores or elapsed time as proxies.')));
  const continuation=explain(text('中性续答怎样折算','How neutral continuations are blended'),text(
   '符合续答规则的既有非 Lean 题，若首答任一口径确认未满，可作一次中性续答。它只见原题、自己的首答和通用邀请。三种口径分别先判首答与续答再折算。新增长时限证明、开放证明、Lean 与独立开放研究各依本版规定交付。',
   'A retained non-Lean task covered by the continuation rule may receive one neutral continuation if its first answer is confirmed short of full credit in any mode. It receives the original task, its own first answer and a generic invitation. Review both answers separately before blending each mode. New long proofs, open proofs, Lean and independent open research use their prescribed deliveries.'));
  continuation.append(node('p',text('80% × 首答 ＋ 20% × 续答','80% × first answer + 20% × continuation'),'neutral-revision-formula'));
  const provenance=node('details',null,'guide-details');
  provenance.append(node('summary',text('历史答卷与实际运行条件','Retained answers and actual run conditions')),
   node('p',text(
    '相容的历史答卷沿用其原评、时限和运行证据。早已发出的原生会话按各自既定协议封卷，外部复测保留分段及时间提示记录。新提醒和收卷规则的生效范围按每次实际记录标注。',
    'Compatible retained answers keep their original reviews, time limits and run evidence. Already-dispatched native sessions keep their own submission protocols. External retests retain their segmented execution and time notices. Each run records which notice and collection rules actually applied.')));
  guide.append(provenance);
  return true;
 }
 function assessmentGuide(){
  const shell=document.querySelector('[data-assessment-guide]');if(!shell)return false;
  if(currentGuide)return assessmentGuideV140(shell);
  if(isIndependent)Object.assign(shell.dataset,{tasks:'40',public:'25',private:'15',families:'36',total:'100'});
  const expanded=shell.querySelector('.guide-details')?.open,guide=node('div',null,'assessment-guide-body');Object.assign(guide.dataset,shell.dataset);
  const summary=node('summary'),brief=node('span',null,'guide-summary-text');
  brief.append(node('strong',retainedV7?text('1.3 评测指南','1.3 assessment guide'):text('评测指南','Assessment guide')),
   node('span',isIndependent?text('40题 · 45次规定交付 · 书面30／Lean30／辅助研究30／独立开放研究10 · 满分100','40 tasks · 45 prescribed deliveries · Written30 / Lean30 / Supporting30 / Independent10 · 100 points'):text(shell.dataset.tasks+'题 · 书面35／Lean35／研究30 · 满分'+shell.dataset.total,shell.dataset.tasks+' tasks · Written35 / Lean35 / Research30 · '+shell.dataset.total+' points')),
   node('small',text('展开查看题型、计算方法、作答流程与三种指标','Expand for task categories, scoring, process and the three measures')));
  summary.append(brief);shell.replaceChildren(summary,guide);shell.setAttribute('aria-label',text('评测指南','Assessment guide'));
  const head=node('div',null,'guide-head'),title=node('h3',text('题库范围','Task scope')),catalog=node('a',text('题目目录 ↗','Task catalog ↗'));
  catalog.href='../cases/README.md';head.append(title,catalog);guide.append(head);
  guide.append(node('p',text(guide.dataset.tasks+'项首答（公开'+guide.dataset.public+'／私有'+guide.dataset.private+'） · '+guide.dataset.families+'个数学家族 · 总分'+guide.dataset.total,
   guide.dataset.tasks+' initial tasks ('+guide.dataset.public+' public / '+guide.dataset.private+' private) · '+guide.dataset.families+' mathematical families · '+guide.dataset.total+' total points'),'guide-scope'));
  if(isIndependent)guide.append(node('p',text(retainedV7?'固定交付共45次：39项基础首答＋3轮Lean自查＋3轮独立开放研究。中性续答按各模型自己的失分集合选取，按本版下述规则折算，并保留单独交付明细。':'固定交付共45次：39项原初答＋3轮Lean自查＋新题3轮。中性续答按各模型自己的失分集合选取，保留原1.2规则及单独的交付明细，不混为相同任务集。','45 fixed deliveries: 39 original answers, 3 Lean self-checks and 3 independent-research rounds. Neutral continuations retain each model’s own selected loss set and separate delivery evidence.')));
  const names={written:text('书面证明','Written proofs'),lean:'Lean',research:text(isIndependent?'辅助研究':'数学研究',isIndependent?'Supporting research':'Mathematical research'),
   'written-argument':text('书面论证','Written arguments'),'argument-review':text('论证审阅','Argument review'),'lean-audit':text('语义审计','Semantic audit'),'lean-formalization':text('形式化','Formalization'),'lean-selfcheck':text('对齐自查','Alignment self-check'),
   'background-check':text('背景核查','Background check'),'manuscript-completion':text('想法手稿化','Idea-to-manuscript'),'theorem-extension':text('命题拓展','Theorem extension')};
  const tasks={written:text('16项首答','16 initial tasks'),lean:text('8项首答＋3轮固定自查','8 initial tasks + 3 fixed self-checks'),research:text('15项首答','15 initial tasks')};
  const taxonomy=node('table',null,'guide-table'),row=taxonomy.createTHead().insertRow();
  [text('题型','Category'),text('任务范围','Tasks'),text('分值 · 占比','Points · share'),text('子类组成（分）','Components (points)')].forEach(label=>row.append(node('th',label)));
  const body=taxonomy.createTBody();
  d.policy.groups.filter(group=>!isIndependent||group.id!=='independent_open_research').forEach(group=>{const r=body.insertRow(),label=node('th',names[group.id]);label.scope='row';r.append(label);
   const count=r.insertCell();count.className='guide-category-tasks';count.textContent=tasks[group.id];
   const share=r.insertCell();share.className='guide-category-share';share.textContent=text(group.weight+'分 · '+group.weight+'%',group.weight+' points · '+group.weight+'%');
   const parts=r.insertCell();parts.className='guide-category-parts';parts.textContent=group.children.map(id=>{const part=d.policy.subcategories.find(item=>item.id===id);return names[id]+' '+(isIndependent?Number(part.weight.toFixed(2)):part.weight)}).join(' · ');
  });
  if(isIndependent){const r=body.insertRow();r.append(node('th',text('独立开放研究','Independent open research')));r.insertCell().textContent=text('1题，固定3轮','1 task, 3 fixed rounds');r.insertCell().textContent='10 / 10%';
   const weights=d.research_preview.item_weights;
   r.insertCell().textContent=valueRevision?text(`数学品味 ${weights.taste} · 研究能力 ${weights.capacity}（相对权重）`,
    `Relative weights: Taste ${weights.taste} · Capacity ${weights.capacity}`):text('研究自主25% · 数学品味25% · 研究能力50%','Autonomy25% · Taste25% · Capacity50%');}
  guide.append(taxonomy);
  const explain=(heading,content,cls='')=>{const block=node('section',null,'guide-section '+cls);block.append(node('h3',heading),node('p',content));guide.append(block);return block};
  explain(text('汇总方法','How scores are combined'),text('逐题审核，相关变体先在同一数学家族内合并，再按固定权重汇总。未测保持未知，不把已测部分重新放大到100分。','Each task is reviewed; related variants are combined within their mathematical family, then aggregated with fixed weights. Unrun work stays unknown; measured coverage is never rescaled to 100.'));
  if(isIndependent){
   const overall=explain(text('1.3总分','1.3 overall scores'),valueRevision?text(
    'MC、RMC、SMC 各自汇总同口径分数。书面、Lean、辅助研究各占30%，独立开放研究题占10%。数学品味与研究能力按表中相对权重汇成一道题。MC 采用经核实的正面信用，RMC 计入有据的可靠性损失。未测分数留空，柱图显示已确认贡献，完整分保留未知区间。',
    'MC, RMC and SMC each aggregate their own mode. Written proofs, Lean and supporting research contribute 30% each, and independent open research contributes 10%. Taste and capacity form one task with the relative weights shown above. MC uses verified positive credit. RMC accounts for supported reliability deductions. Unmeasured fields remain blank, and charts show confirmed contributions with unresolved intervals retained.'):text(
    'MC、RMC、SMC 各自汇总同口径分数。书面、Lean、辅助研究各占30%，独立开放研究题占10%。每种口径按25／25／50将 A／T／C 汇成一道题。MC 取独立补审的有效成果分，RMC 取连续可靠性评审分。未测分数留空，主榜柱图显示已确认贡献，完整分保留未知区间。',
    'MC, RMC and SMC each use scores from their own mode. Written proofs, Lean and supporting research contribute 30% each, and independent open research contributes 10%. Each mode combines A, T and C at 25/25/50 into one task. MC uses an independent review of valid results. RMC uses continuous reliability grades. Unmeasured fields remain blank, and the main chart shows confirmed credit with unresolved intervals retained.'));
   overall.append(node('p',strictCredit?(text(
    '独立开放研究 SMC 只保留已通过检查部分的净信用。全部通过时保留该项实际 RMC，部分通过时按原成果与扣分归属保留通过部分的净信用。检查结论保留在评审记录中，未定证据保留固定区间。',
    'Independent open research SMC retains the net credit of passed checks. All checks passed preserves that component’s RMC. For mixed outcomes, the retained credit and original deductions are allocated to the respective checks. Checkpoint verdicts remain in the review records. Unresolved evidence retains fixed bounds.')+' '+(opportunityInitiative?text('研究主动性另按28个共同机会独立审核，不由旧自主拓展档位换算。','Research initiative is independently reviewed over 28 common opportunities, without converting legacy extension levels.'):text('自主拓展档位只折算研究主动性。','Autonomous extension contributes only to research initiative.'))):valueRevision?text(
    '独立开放研究 SMC 按检查点给分。数学品味的3项检查和研究能力的5项检查各自在分项内等权。全项通过另列为检查状态，未定检查点保留固定分母。自主拓展档位只折算数学画像的研究主动性。',
    'Independent open research SMC gives equal credit per check within each component, with three taste checks and five capacity checks. The all-checks flag is reported separately. Unresolved checks retain fixed denominators. The autonomous extension level contributes only to research initiative in the profile.'):text(
    '独立开放研究 SMC 按检查点给分。A 的2个门槛、T 的3个方面、C 的5个硬方向各自在项内等权。全项通过另列为检查状态。例如 C 通过4／5时，该项 SMC 为80，状态为「未全项通过」。未定检查点保留固定分母。',
    'Independent open research SMC awards credit by checkpoint, equally within each component: 2 autonomy, 3 taste and 5 required capacity checks. All-checks status is shown separately. Passing 4 of 5 capacity checks gives capacity SMC of 80 even though not all checks passed. Unresolved checks keep their fixed denominator.')));
   overall.append(node('h4',text('研究能力的覆盖与深度','Research capacity: coverage and depth')),
    node('p',text('研究能力按预设研究范围逐方向核验，既看覆盖，也看成果深度。每个方向须有可核实、有价值的结论，明确的条件、实质推导或证明及适用边界；仅提到方向或浅尝几步不构成充分完成，单一强项不能补齐缺失方向。参考研究只用于校准丰富度与深度，接受不同路线和真正新增的成果，不要求复现指定结论。',
     'Capacity is reviewed direction by direction against a defined research scope, considering both coverage and depth. Each direction needs verifiable, valuable results, explicit conditions, substantive derivations or proofs, and clear limits. Merely naming a direction or taking a few preliminary steps is insufficient; strength in one direction cannot replace missing work in another. Reference research calibrates breadth and depth, while different routes and genuinely new results are accepted without requiring predetermined conclusions.')));
  }
  const flow=explain(text('作答流程','Answering process'),text('39项首答任务分别交付，按规定的有效尝试规则选卷。','The 39 initial tasks are delivered separately and selected under the prescribed effective-attempt rule.'));
  const branches=node('div',null,'guide-flow-branches');
  branches.append(node('p',text('整章Lean（MG-C003）→ 固定3轮自查','Whole-chapter Lean (MG-C003) → 3 fixed self-checks')));
  if(isRevision)branches.append(node('p',text('非Lean已知失分题 → 1次中性续答；首答三项全满免跑','Non-Lean tasks with known loss → 1 neutral continuation; first answers full in all three modes are exempt')));
  else branches.append(node('p',text('其余任务 → 按本版规则选定的首答计分','Other tasks → score the first-answer delivery selected by this edition')));
  if(isIndependent)branches.append(node('p',text('独立开放研究：同一全新求解会话，R1研究→冻结→R2独立推进→冻结→R3自审定稿；无方向反馈、无第四轮neutral continuation。只用固定材料、本地工具和预置依赖，禁外部检索；隔离与运行证据分别核验。','Independent research: one fresh solving session; freeze R1, continue independently in R2, freeze again, then self-audit and finalize R3. No directional feedback or fourth neutral round; fixed local materials only, with operational isolation verified separately.')));
  if(isIndependent)branches.append(node('p',valueRevision?text(
   '数学品味考察 R1／R2 的研究主线和 R3 的价值判断、结构判断与成果取舍。研究能力核验三轮实际成果。早期有效成果继续作为证据，后轮推翻或收窄按实际真值和范围处理，重复成果只计一次。',
   'Mathematical taste examines the research direction in R1 and R2 and the final manuscript’s judgments of value, structure and selection in R3. Capacity verifies actual results across all rounds. Earlier valid results remain evidence, subject to later refutations and scope restrictions. Repeated results receive credit once.'):text(
   '三轮均参与评审、各有侧重：研究自主重点看R1/R2的自主形成与推进；数学品味贯穿三轮、重点看R3核查取舍；研究能力核验R1成果、R2深化修正与R3自审闭合。早期正确成果不因R3未重交而排除；后轮推翻或收窄按实际真值与范围处理，重复成果不重复计分。',
   'All three rounds are assessed with distinct emphases: autonomy focuses on formulation and independent progress in R1/R2; taste spans all rounds and emphasizes R3 selection; capacity examines R1 results, R2 advances and corrections, and R3 verification and closure. Valid earlier results need not be resubmitted in R3; later refutations and restrictions are respected, and repeated results are not counted again.')));
  flow.append(branches);
  const metrics=node('section',null,'guide-section');metrics.append(node('h3',text('三种指标','Three score concepts')));
  const definitions=node('dl',null,'guide-metrics');
  const strictDefinition=strictCredit?text(
   '默认排序指标。既有任务沿用整题与整章自查验收。独立开放研究保留通过检查的净信用。',
   'The default sorting measure. Existing tasks retain their whole-task and chapter self-check rules. Independent open research keeps the net credit of passed checks.'):isIndependent?text(
   '默认排序指标。既有任务保留整题通过／不通过的验收规则，整章自查按完整三轮轨迹验收。独立开放研究使用分点 SMC。',
   'The default sorting measure. Existing tasks retain their whole-task pass/fail rules, including the complete three-round chapter self-check. Independent open research uses checkpoint-based SMC.'):
   text('默认排序指标。每份交付按整题通过／不通过验收；整章自查按完整三轮轨迹验收。','The default sorting measure. Each delivery passes or fails the whole task; chapter self-checks use the entire three-round trajectory.');
  [['MC',text('经核实的有效数学成果，包括有效部分进展。','Verified useful mathematics, including valid partial progress.')],['RMC',text('可靠性分；在有效成果上扣除有据的错误、回退与误报损失。','Reliability-adjusted credit: valid work less supported penalties for errors, regressions and false claims.')],['SMC',strictDefinition]].forEach(([name,meaning])=>{const entry=node('div');entry.append(node('dt',name),node('dd',meaning));definitions.append(entry)});
  metrics.append(definitions);guide.append(metrics);
  if(isRevision){
   const revision=explain(text('续答如何算分','How continuation credit is blended'),text('MC、RMC、SMC都逐题折算，再沿用原家族权重；续答不是额外增加20分。','MC, RMC and SMC are blended per task, retaining the original family weights; continuations do not add a separate 20 points.'),'guide-revision');
   revision.append(node('p',text('80% × 首答 ＋ 20% × 续答','80% × first answer + 20% × continuation'),'neutral-revision-formula'));
   revision.append(node('p',text('例：某题MC或RMC首答80、续答100，最终计84。SMC先分别判定两次交付是否整题通过，再按80/20折算；Lean与原三轮自查不变。','Example: a task with first-answer MC or RMC of 80 and continuation credit of 100 yields 84. SMC first judges each delivery separately, then applies the 80/20 blend. Lean and its three self-check rounds are unchanged.')));
   const details=revisionDetails(guide);if(expanded)details.open=true;
  }
  if(!retainedV7){
   const method=node('a',isIndependent?text('1.2基底执行与原答规则 →','1.2 baseline execution and source-answer rules →'):text('详细执行与评审规则 →','Detailed execution and review rules →'),'guide-method-link');
   method.href=MG.href('method.html');guide.append(method);
  }
  if(isIndependent){const current=node('a',text('1.3完整评分与十轴规则 →','Full 1.3 scoring and ten-axis rules →'),'guide-method-link');current.href='https://github.com/glenzli/math-gauge/blob/main/docs/scoring-guide.md';guide.append(current);}
  return true;
 }
 function header(){
  const navigation={ranking:text('排行榜','Rankings'),categories:text('分项成绩','Category scores'),revision:text('续答增量','Continuation gains'),method:text('方法与数据','Method & data'),'method-short':text('方法','Method'),library:text('题库','Task library'),release:text('1.0.0 分发说明','1.0.0 distribution'),guide:text('其他 Harness 运行指南','External harness guide')};
  document.querySelectorAll('[data-header-label]').forEach(label=>label.textContent=navigation[label.dataset.headerLabel]);
  if(currentGuide||retainedV7){
   document.querySelectorAll('a[data-nav-method],a[data-context-link]').forEach(link=>{
    const url=new URL(link.href,document.baseURI);
    if(url.origin!==location.origin||!url.pathname.endsWith('/method.html')||!['','#review-process','#review-process-en'].includes(url.hash))return;
    link.href='#assessment-guide';link.removeAttribute('data-context-link');link.dataset.fixedEdition=d.benchmark_version;
    link.onclick=()=>{const guide=document.getElementById('assessment-guide');if(guide)guide.open=true};
   });
  }

  const note=document.querySelector('.category-ranking-note');
  if(note){let link=note.querySelector('[data-header-contribution]');if(!link){link=node('a');link.setAttribute('data-header-contribution','');note.append(' ',link)}link.href='#assessment-guide';link.textContent=text('权重与计分方法 →','Weights and scoring →');link.onclick=()=>{const guide=document.getElementById('assessment-guide');if(guide)guide.open=true};}
 }
 function leaderboardTestNotes(){
  const board=document.getElementById('leaderboard');
  if(!board)return;
  const notes=[
   ['deepseek-v4.1-flash-1214','DeepSeek v4.1 Flash · 1214',text(
    '参考 DeepSeek 官方编程代理评测，本次采用 Claude Code。与 Codex CLI 抽样对比，Lean 审计表现接近。',
    'Math Gauge used Claude Code, following DeepSeek’s coding-agent evaluations. The two harnesses performed similarly on sampled Lean audits.')],
   ['deepseek-v4.1-flash-1017','DeepSeek v4.1 Flash · 1017',text(
    '在 DSH 上多次未交卷，换用 Pi Agent 后交卷率无明显改善。总榜采用 Codex 成绩。',
    'Several DeepSeek Harness (DSH) runs ended without a submission. Pi Agent showed no clear improvement in the submission rate, so the leaderboard uses Codex results.')],
   ['minimax-m4-max','MiniMax M4',text(
    '抽样中，xHigh 与 Max 的交卷率无明显差异，完整评测采用 Max。',
    'Sampled runs showed similar submission rates at xHigh and Max. The full evaluation used Max.')],
   ['glm-5.4-max','GLM 5.4',text(
    '抽样中，High 与 Max 的交卷率无明显差异，完整评测采用 Max。',
    'Sampled runs showed similar submission rates at High and Max. The full evaluation used Max.')],
  ].filter(([id])=>MG.modelVisible(id)&&d.models.some(model=>model.id===id&&model.presentation_eligibility?.ranked!==false));
  let panel=document.getElementById('leaderboard-test-notes');
  if(!panel){
   panel=node('aside',null,'panel-foot');panel.id='leaderboard-test-notes';panel.dataset.original='';
   board.querySelector(':scope > .table-wrap').after(panel);
  }
  panel.hidden=!notes.length;
  panel.replaceChildren(...notes.map(([id,name,copy])=>{
   const row=d.models.find(model=>model.id===id);
   const note=node('p'),model=node('strong',row?.snapshot?MG.compactModelLabel(row):name);
   MG.appendModelSnapshot?.(model,row);
   note.append(model,' · ',copy);return note;
  }));
 }
 function render(){
  header();
  const hasGuide=assessmentGuide();
  if(retestEdition){
   leaderboardTestNotes();
   const chartNote=document.querySelector('#leaderboard .score-figure .chart-note');
   if(chartNote)chartNote.hidden=true;
   const scoreExplanation=document.getElementById('score-explanation');
   if(scoreExplanation)scoreExplanation.hidden=state.score==='strict';
   const deliveryNote=document.querySelector('.delivery-explanation');
   if(deliveryNote)deliveryNote.textContent=text(
    '交付列依次为主动交卷、强收有内容、规定交付数。补交单独留档，计分见本版评测指南。',
    'The delivery column shows normal finals, cutoff content and prescribed deliveries. Late submissions are recorded separately and scored under the assessment guide.');
  }
  if(isRevision){
   if(!hasGuide){const panel=section('neutral-revision-note',text('1.2 · 续答如何计分','1.2 · How continuations are scored'));panel.append(node('p',text('续答题：80% × 首答 ＋ 20% × 续答；SMC先分别判定两份交付，再折算。','Continued tasks: 80% × first answer + 20% × continuation; SMC judges the two deliveries separately before blending.'),'neutral-revision-formula'));revisionDetails(panel);}
   document.querySelectorAll('#content-rates').forEach(element=>element.hidden=true);
   const observations=document.getElementById('research-initiative');
   if(observations){
    observations.hidden=false;
    const meta=observations.querySelector('.initiative-meta');
    if(meta)meta.textContent=text('五道手稿题（公1／私4） · 仅首答A1，不含中性续答','Five manuscript tasks (1 public / 4 private) · first answers only; neutral continuations excluded');
    observations.querySelectorAll('[data-context-link]').forEach(link=>{
     const edition=d.diagnostic_source_edition||'1.1.0',url=new URL(link.href,location.href);
     url.searchParams.set('edition',edition);url.searchParams.set('lang',state.lang);
     link.href=url.href;link.setAttribute('data-fixed-edition',edition);
    });
   }
   if(d.models?.some(model=>model.neutral_revision_delta)){
    const delta=section('revision-score-change',currentGuide?text('中性续答结果','Neutral continuation results'):retainedV7?text('中性续答来源对照','Neutral continuation source comparison'):isIndependent?text('1.2基底续答增量','Continuation gains · 1.2 baseline'):text('续答增量','Continuation gains'),true),content=node('div',null,'revision-gains-body');
    table(content,[text('模型','Model'),text('续答题数','Continued tasks'),text('满分率','Full-score rate'),'ΔSMC','ΔRMC','ΔMC'],[...d.models].sort(compareContinuation).map(model=>{
     const completion=completionFor(model),full=completion?.selected>0&&completion.full_rate?.exact===1&&completion.full_count?.exact===completion.selected;
     const name=node('span',MG.compactModelLabel?.(model)??model.label);
     MG.appendModelSnapshot?.(name,model);
     return [name,completion?String(completion.selected):'—',node('span',fullRate(completion),full?'revision-full-rate':''),...['strict','partial','capability'].map(mode=>signed(model.neutral_revision_delta?.[mode]))];
    }));
    content.append(node('p',retestEdition?text(
     '1.4.1 新测配置的增量按本版权重计算，继承的续答档案保留原评分权重。满分率以续答自身三项未舍入分数为准，分母包含全部入选续答。各模型的入选题集合由自己的首答失分决定。',
     'Gains for configurations tested in 1.4.1 use this edition’s weights. Inherited continuation records retain their original weights. Full-score rate uses each continuation’s own unrounded scores and includes every selected task. Each model’s selection follows its own first-answer losses.'): (currentGuide||retainedV7)?text(
     `此处显示原续答档案中的增量，沿用来源的35／35／30框架。满分率以续答自身三项未舍入分数为准，分母涵盖应跑的续答。${d.benchmark_version.replace(/\.0$/,'')} 总分按本版规则汇总。`,
     `This shows gains from the source continuation records in their original 35/35/30 frame. Full-score rate uses each continuation’s own unrounded scores and covers all required continuations. The ${d.benchmark_version} total uses this edition’s aggregation.`):isIndependent?text('增量保留1.2基底的35／35／30框架，相对1.1首答按20%计入；不是1.3总分增量。满分率须续答自身三项未舍入分数全满，分母含未交卷、不含免测首答。','Gains retain the 1.2 baseline 35/35/30 frame, relative to 1.1 first answers and weighted at 20%; they are not 1.3 overall-score gains. Full-score rate requires all three own unrounded revision scores to be full, includes failed deliveries and excludes exempt first answers.'):text('相对1.1首答、按20%计入总分的增量，可为负。满分率须续答三项未舍入分数全满；分母含未交卷，不含首答免测题。','Gains over 1.1 first answers, weighted at 20%; decreases remain. Full-score rate requires all three unrounded continuation scores to be full, includes failed deliveries, and excludes exempt first answers.')));
    delta.append(content);
   }
  }
  const partial=d.partial_models||d.models?.filter(model=>model.presentation_eligibility?.ranked===false)||(d.model?.presentation_eligibility?.ranked===false?[d.model]:[]);
  if(partial.length){const panel=section('partial-tests',text('部分测试','Partial tests'));
   panel.append(node('p',text('规定流程未完成、交付覆盖不足，保留部分成绩与原始档案，不参加排行。','The prescribed evaluation is incomplete with insufficient delivery coverage; partial results and the original archive remain available, outside the rankings.')));
   table(panel,[text('模型','Model'),'SMC','RMC','MC',text('主动／强收／初答','Normal / forced / initial'),text('档案','Archive')],[...partial].sort(MG.compareModelOrder).map(model=>{const values=model.score_values||Object.fromEntries(['capability','partial','strict'].map(mode=>[mode,result(model,'nonlogical_retry_3',mode).metrics.earned.confirmed]));const delivery=model.answer_delivery;return [oldLink(model.label,model.id,isRevision?'1.1.0':d.benchmark_version),...['strict','partial','capability'].map(mode=>f(values[mode])),delivery?.active_final==null?'—':delivery.active_final+' / '+delivery.forced_content+' / '+delivery.planned,oldLink(text('详情 →','Details →'),model.id,isRevision?'1.1.0':d.benchmark_version)]}));
  }
 }
 window.addEventListener('mg:updated',render);render();
})();
