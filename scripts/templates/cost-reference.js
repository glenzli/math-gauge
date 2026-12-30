/* Retained candidate resource observations and edition-owned scores. */
(() => {
 'use strict';
 const {formatTokens,formatTokenUsage,formatTokenNote}=typeof module!=='undefined'&&module.exports
  ?require('./token-format.js'):globalThis.MathGaugeTokenFormat;
 function scoreDomain(values, scoped=false){
  const known=values.filter(Number.isFinite),minimum=known.length?Math.min(...known):0;
  const floor=Math.floor(minimum/20)*20;
  const lower=Math.min(80,scoped?floor:Math.max(0,floor));
  return {lower,upper:100,ticks:Array.from({length:(100-lower)/20+1},(_,i)=>lower+i*20)};
 }
 function referenceCostAmount(cost){
  return cost?.total_usd??(cost?.status==='partial'?cost.known_usd:null);
 }
 function referenceCostOrder(models,metric,tiebreak){
  const unranked=cost=>cost?.total_usd==null&&!(cost?.display_recorded_total&&Number.isFinite(referenceCostAmount(cost)));
  return models.map(model=>({model,cost:metric==='total'?model:model.cost_breakdown?.[metric]}))
   .sort((a,b)=>Number(unranked(a.cost))-Number(unranked(b.cost))
    ||(referenceCostAmount(a.cost)??Infinity)-(referenceCostAmount(b.cost)??Infinity)
    ||tiebreak(a.model,b.model));
 }
 function rankableTokenUsage(usage){
  return Number.isFinite(usage?.total_tokens)&&(usage.complete===true||usage.display_recorded_total===true);
 }
 function referenceTokenOrder(models,usage,metric,tiebreak){
  return models.filter(model=>usage[model.model_id])
   .map(model=>({model,observation:usage[model.model_id][metric]}))
   .sort((a,b)=>Number(rankableTokenUsage(b.observation))-Number(rankableTokenUsage(a.observation))
    ||(a.observation?.total_tokens??Infinity)-(b.observation?.total_tokens??Infinity)
    ||tiebreak(a.model,b.model));
 }
 const compactFootnotes=[
  {modelIds:['dot-20261125'],marker:'¹',
   text:{zh:'Dot 按 OpenAI 当前规则免费。',en:'Dot is free for this run under OpenAI’s current rules.'}},
  {modelIds:['kimi-3.1-pro-max','gemini-4-carbon-medium'],marker:'²',
   text:{zh:'Kimi 和 Carbon 有少量中断或尾部用量未计入。',en:'A small amount of interrupted or tail usage is excluded for Kimi and Carbon.'}}
 ];
 function referenceCostNote(model,compact){
  if(compact)return compactFootnotes.find(row=>row.modelIds.includes(model.model_id));
  return model.cost_note?.marker==='*'?model.cost_note:undefined;
 }
 function formatReferenceCost(model,language='zh',compact=false,marker){
  const value=referenceCostAmount(model);
  if(value==null)return '—';
  const qualifier=model.display_recorded_total?'':model.status==='partial'?'≥ ':!compact&&model.status==='estimated'?'≈ ':'';
  const footnote=marker??(model.status==='partial'&&model.display_recorded_total?'*':referenceCostNote(model,compact)?.marker??'');
  return qualifier+'$'+value.toLocaleString(language==='en'?'en-US':'zh-CN',{minimumFractionDigits:2,maximumFractionDigits:2})+footnote;
 }
 function costNoteRows(models,language='zh',compact=false){
  if(compact)return compactFootnotes.flatMap(row=>{
   const present=row.modelIds.filter(id=>models.some(model=>model.model_id===id));
   if(!present.length)return [];
   let text=row.text[language];
   if(row.marker==='²'&&present.length===1){
    const label=present[0]==='kimi-3.1-pro-max'?'Kimi':'Carbon';
    text=language==='en'?'A small amount of interrupted or tail usage is excluded for '+label+'.':label+' 有少量中断或尾部用量未计入。';
   }
   return [{model_id:present[0],marker:row.marker,text}];
  });
  return models.filter(model=>model.cost_note?.marker==='*'&&typeof model.cost_note.text?.[language]==='string')
   .map(model=>({model_id:model.model_id,label:model.label,marker:'*',text:model.cost_note.text[language]}));
 }
 function measuredFrontier(rows,mode,measure){
  const points=rows.filter(model=>model.presentation_eligibility?.ranked!==false&&model.scores[mode].complete&&
   Number.isFinite(model.scores[mode].value))
   .map(model=>({id:model.model_id,amount:measure(model),score:model.scores[mode].value}))
   .filter(point=>Number.isFinite(point.amount));
  return points.sort((left,right)=>left.amount-right.amount||right.score-left.score||left.id.localeCompare(right.id))
   .filter(point=>!points.some(other=>other.amount<=point.amount&&other.score>=point.score&&
    (other.amount<point.amount||other.score>point.score))).map(point=>point.id);
 }
 function tokenFrontier(rows,usage,scope,mode){
  return measuredFrontier(rows,mode,model=>{
   const record=usage[model.model_id]?.[scope];
   return record?.complete?record.total_tokens:null;
  });
 }
 if(typeof module!=='undefined'&&module.exports)module.exports={scoreDomain,formatReferenceCost,formatTokenUsage,costNoteRows,referenceCostOrder,referenceTokenOrder,tokenFrontier};
 if(typeof document==='undefined')return;
 const source=document.getElementById('cost-reference-data');if(!source)return;
 const data=JSON.parse(source.textContent),board=document.getElementById('cost-board'),plot=document.getElementById('cost-plot');
 const retries=window.MGRetryResources;
 const sharedReceiptNote=retries?.receiptNote;
 const compactCosts=/^1\.4\.[01]$/.test(data.benchmark_version);
 const activeModels=new Map((window.MG?.d.models??[]).map(model=>[model.id,model]));
 const allModels=data.models.filter(model=>model.presentation_eligibility?.ranked!==false&&
  (!compactCosts||activeModels.get(model.model_id)?.ranking_complete===true));
 const grouped=compactCosts&&allModels.some(model=>model.cost_breakdown);
 if(compactCosts){
  const notes=document.getElementById('cost-reference-notes');
  notes.className='cost-scope';
  document.getElementById('cost-notes').replaceWith(notes);
 }
 const currentGroups=grouped&&data.resource_groups==='open-directed/v1';
 const tokenReference=currentGroups&&data.token_reference?.schema==='math-gauge.local-token-reference/v1'&&
  data.token_reference.edition===data.benchmark_version?data.token_reference:null;
 let viewUsage=tokenReference?.models;
 const ns='http://www.w3.org/2000/svg',modes=['strict','partial','capability'];
 const tokenModels=tokenReference?allModels.flatMap(row=>{
  const model=activeModels.get(row.model_id);
  if(!model||!tokenReference.models[row.model_id])return [];
  const scores=Object.fromEntries(modes.map(mode=>{
   const result=MG.result(model,MG.d.default_attempt_condition,mode);
   const {lower,upper}=result.metrics.earned;
   return [mode,{value:MG.headline(result),lower,upper,complete:model.ranking_complete_modes.includes(mode)}];
  }));
  const delivery=model.answer_delivery;
  return [{...row,scores,answer_delivery:{...delivery,complete:delivery.active_final===delivery.planned}}];
 }):[];
 const labels={
  title:['总成本参考','Total cost reference'],subtitle:['当前留档答卷 · 美元','Retained attempts · USD'],
  method:['计算口径 ↗','Method ↗'],scope:['每题只计留档采用的一次作答；全部未交卷时取最后留档尝试。三轮固定自查各计一次，其余重试不计。','One retained attempt per task; if none delivered, use the last retained failed attempt. Each prescribed self-check round is included once. Other retries are excluded.'],
  priceNote:['Dot 使用2026-11-08测试时订阅附赠的独立额度，额外费用 $0；有可核实单价的型号按公开 API 价格折算并计缓存优惠。DeepSeek 统一采用官方峰价，保留缓存优惠。','Dot used a separate subscription-bundled allowance on 2026-11-08, with $0 additional cost; models with verified tariffs use public API reference prices with cache discounts. DeepSeek uses uniform official peak rates, retaining cache discounts.'],
  argonPriceLabel:['Argon 限时五折：','Argon introductory 50% discount: '],
  argonPriceNote:['当前 {current} 按截至2026-11-30的优惠价计算；2026-12-01起单价翻倍，同一用量约 {regular}。','The {current} total uses the introductory rates through November 30, 2026. Unit prices double from December 1; the same usage would cost about {regular}.'],
  officialPrice:['官方定价 ↗','Official pricing ↗'],
  costSubtitle:['横轴为总成本（美元，从0开始的线性刻度），纵轴为{score}。越靠左上越好。','X: total cost in USD (linear scale starting at zero); Y: {score}. Upper left is better.'],
  timeSubtitle:['横轴为日常五题加权耗时（分钟），纵轴为{score}。越靠左上越好。','X: weighted time for the five everyday tasks (minutes); Y: {score}. Upper left is better.'],
  costAxisButton:['成本—成绩','Cost vs score'],timeAxisButton:['耗时—成绩','Time vs score'],estimated:['估算','Estimated'],frontier:['完整数据的 Pareto 前沿','Pareto frontier of complete data'],
  fullSubmission:['完整交卷（39/39）','All 39 answers delivered normally'],partialSubmission:['未完整交卷','Incomplete normal submission'],normalSubmissions:['正常交卷','Normal submissions'],
  submissionNote:['实心表示39题均正常交卷，空心表示正常交卷不足39题；强制收取的内容不计为正常交卷。','Solid points mean all 39 tasks have normal final submissions. Hollow points have fewer than 39; forcibly collected content is excluded.'],
  notes:['费用口径与备注','Cost method and notes'],chartData:['图表数据与说明','Chart data and notes'],model:['模型','Model'],total:['总成本','Total cost'],timeLabel:['典型题耗时 / 分钟','Typical time / min'],unknown:['未取得成本','Cost unavailable'],partial:['用量不齐','Usage incomplete'],estimatedNote:['含用量估算','Includes imputed usage'],
  costAxis:['总成本 / 美元（线性刻度）','Total cost / USD (linear scale)'],timeAxis:['典型题耗时 / 分钟','Typical task time / min'],
  range:['估算范围','Scenario range'],minutes:['分钟','min'],
  costNote:['虚线连接费用已核对且具有完整成绩的 Pareto 前沿模型。','The dashed line connects Pareto-frontier models with verified costs and complete evaluations.'],
  timeNote:['虚线标出用同一组日常五题的已记录加权耗时与完整数学成绩计算的前沿。耗时包含工具和等待。','The dashed frontier uses recorded weighted time for the same five everyday tasks and completed mathematical evaluations. Time includes tools and waiting.'],
  noData:['没有足够的数据绘图。','Insufficient data to plot.'],score:['成绩','Score'],lowerBound:['仅有成本下限','Cost lower bound only'],confirmed:['已确认','Confirmed'],
  reviewCost:['独立评审费用','Independent review cost'],reviewCostUnknown:['未知（缺少原生用量）','Unknown (native usage unavailable)'],reviewSeparate:['单列，不计入候选成本','Separate; excluded from candidate costs'],
  highlight:['高亮','Highlight'],
  clearSelection:['清除高亮','Clear highlights'],pinLabel:['固定高亮','Pin highlight'],unpinLabel:['取消高亮','Unpin highlight'],
  selectionCount:['已固定 {count} 个','{count} pinned'],
  interactionHint:['悬停查看详情，点击点或名称可固定高亮。','Hover for details; click a point or name to pin its highlight.']
 };
 if(['1.2.0','1.3.0'].includes(data.benchmark_version))Object.assign(labels,{
  subtitle:['首答＋采纳续答 · 美元','First answers + adopted continuations · USD'],
  scope:['计入首答、三轮规定自查及采纳续答的有效尝试开销，复用试答只计一次。已确认的系统及网络故障只记在重试附表。',
         'Includes effective attempts for first answers, the three prescribed self-checks and adopted continuations. Each reused trial is counted once. Confirmed system and network failures appear in the retry appendix.'],
  timeSubtitle:[`横轴为 ${data.time_sample_count} 道共有样本题的加权耗时（分钟），纵轴为{score}。越靠左上越好。`,
                `Weighted time in minutes for ${data.time_sample_count} shared tasks on the horizontal axis and {score} on the vertical axis. Upper left is better.`],
  timeNote:['虚线标出用共有样本题的加权耗时与完整数学成绩计算的 Pareto 前沿。','The dashed Pareto frontier uses weighted time for the shared tasks and complete mathematical scores.'],
  priceNote:['沿用原公开API参考价与缓存口径；原费用估算仍标估算，未知后端身份保持未知。判卷、其他提示分支和打包等待不计入候选成本。','Original public API reference prices and cache treatment are retained. Existing estimates remain estimates; unknown backend identity stays unknown. Reviews, other feedback branches and packaging waits are excluded.']
 });
 if(data.benchmark_version==='1.3.0')Object.assign(labels,{
  subtitle:['首答＋采纳续答＋独立开放研究 · 美元','First answers + adopted continuations + independent open research · USD'],
  scope:['在原采用作答的完整费用上，计入独立开放研究三轮的有效作答开销。跨轮累计用量去重，不按题目评分权重折算费用。未测或用量缺失保留未知及已知成本下限；评审费用单列，不计入候选成本。',
   'Adds the effective cost of all three independent-research rounds to the retained attempts. Cumulative usage across rounds is deduplicated; score weights never discount cost. Unrun work or missing usage retains unknown totals and known cost lower bounds. Review costs are separate from candidate costs.'],
  timeNote:['耗时仅比较共有样本题，不包含独立开放研究。纵轴为当前版本成绩；虚线前沿只使用该口径下资源与成绩均完整的数据。',
   'Timing compares the shared sample tasks and excludes independent open research. Scores use the current edition; the dashed frontier requires complete resources and scores for the selected mode.'],
  costNote:['纵轴为当前版本成绩；未完成成绩显示已确认贡献并保留完整区间。虚线前沿只使用候选成本与该口径成绩均完整的数据。',
   'Scores use the current edition. Incomplete scores show confirmed contributions with their full intervals retained. The dashed frontier requires complete candidate costs and complete scores for the selected mode.']
 });
 if(/^1\.4\.[01]$/.test(data.benchmark_version))Object.assign(labels,{
  subtitle:['API 等效价 · 美元','API-equivalent cost · USD'],
  scope:['开放证明成本计五道开放证明。其余题目成本包含原核心评测、五道替换证明及独立开放研究。每次有效作答计一次。进行中或用量待核时显示已知下限，尚无费用记录用横线表示。成本下限和无记录的项目排在有名次的项目之后。',
         'Open-proof cost covers the five open proofs. Other tasks include the core benchmark, the five replacement proofs and independent open research. Each effective attempt counts once. Active runs or unreconciled usage show a known lower bound. A dash marks no cost record. Lower bounds and missing costs appear after the ranked rows.'],
  priceNote:['按已冻结的 API 参考价折算原生用量，保留缓存优惠与原估算标记。订阅用量的参考价与实际扣款口径各自独立。',
             'Native usage uses the retained API reference prices, cache discounts and existing estimate labels. Subscription reference values and actual billing are separate.'],
  timeSubtitle:[`横轴为 ${data.time_sample_count} 道常规样本题的平均耗时（分钟），纵轴为{score}。`,
                `X: mean time for the ${data.time_sample_count} regular sampled tasks (minutes). Y: {score}.`],
  timeLabel:['常规题平均 / 分钟','Regular-task mean / min'],timeAxis:['常规题平均 / 分钟','Regular-task mean / min'],
  fullSubmission:['完整交卷（50/50）','All 50 deliveries have normal finals'],
  submissionNote:['实心表示 50 次规定交付均正常交卷，空心表示正常交卷数未齐。','Solid points mark all 50 required normal final submissions. Hollow points have incomplete normal submissions.'],
  costNote:['纵轴为本版已确认成绩。虚线前沿使用候选成本及该口径成绩均完整的数据。',
            'The vertical axis shows this edition’s confirmed scores. The dashed frontier uses complete candidate costs and scores for the selected mode.'],
  timeNote:['虚线前沿使用常规样本计时及该口径成绩均完整的数据。',
            'The dashed frontier requires complete regular-task timing and scores for the selected mode.'],
  openProofs:['开放证明成本','Open-proof cost'],otherTasks:['其余题目成本','Other-task cost'],
  costSort:['成本排序','Sort costs'],sort:['排序','Sort'],
  openSort:['开放证明','Open proofs'],otherSort:['其余题目','Other tasks'],
  costRanking:['{metric}排名','{metric} ranking'],
  pendingCost:['{count} 题进行中','{count} runs in progress']
 });
 if(currentGroups)Object.assign(labels,{
  subtitle:data.benchmark_version==='1.4.1'?
   ['按 API 等效价折算（美元）。本轮补测计入各次有效作答和续接的已记录用量。',
    'API-equivalent prices in USD. Retests include recorded usage from effective attempts and continuations.']:
   ['按 API 等效价折算（美元）。仅计采用作答，系统故障和其余重试不计。',
            'API-equivalent cost in USD for retained attempts. System failures and other retries are excluded.'],
  scope:data.benchmark_version==='1.4.1'?
   ['定向任务含书面证明、Lean 和辅助研究。开放任务含五道开放证明和独立开放研究三轮。采用作答含规定自查、采纳的中性续答和规则内收卷。开启含重试后，加计账本纳入的前次有效作答。',
    'Directed tasks cover written proofs, Lean and supporting research. Open tasks cover five open proofs and all three independent-research rounds. Adopted attempts include prescribed self-checks, adopted neutral continuations and eligible collections. The retry view adds preceding effective attempts retained in the ledger.']:
   ['每题只计一次采用作答。规定的 Lean 自查、采纳的中性续答和独立开放研究按轮计入。系统故障和其余重试的费用不计入。开放任务包括五道开放证明与独立开放研究三轮。定向任务包括书面证明、Lean 和辅助研究，费用沿用原基准并计入五道替换证明。费用齐全的分组才显示数值，两组齐全才显示总成本。',
         'Each task contributes one retained attempt. Prescribed Lean self-checks, adopted neutral continuations and independent research are counted round by round. Costs of system failures and other retries are excluded. Open tasks include the five open proofs and all three independent-research rounds. Directed tasks include written proofs, Lean and assisted research, using the inherited baseline costs plus the five replacement proofs. Only complete groups show costs. Both groups must be complete to show the total.'],
  openTasks:['开放任务','Open tasks'],directedTasks:['定向任务','Directed tasks'],
  timeSubtitle:['横轴为全部 '+data.time_sample_count+' 个固定样本的平均耗时（分钟），纵轴为{score}。',
                'X: mean time across all '+data.time_sample_count+' fixed samples (minutes). Y: {score}.'],
  timeLabel:['全部均时 / 分钟','All-task mean / min'],timeAxis:['全部均时 / 分钟','All-task mean / min'],
  timeNote:['虚线前沿采用所选范围耗时与对应成绩齐全的配置。',
            'The dashed frontier uses configurations with complete times for the selected scope and complete scores.'],
  resourceScope:['资源范围','Resource scope'],
  currency:['美元','USD'],
  totalTime:['全部均时','All-task mean'],openTime:['开放任务均时','Open-task mean'],
  directedTime:['定向任务均时','Directed-task mean'],
  openCost:['开放任务成本','Open-task cost'],directedCost:['定向任务成本','Directed-task cost'],
  tokenAxisButton:['Token—成绩','Tokens vs score'],
  resourceDisplay:['用量展示','Resource display'],priceView:['价格','Price'],tokenView:['Token','Token'],
  tokenBoardTitle:['Token 用量参考','Token usage reference'],
  tokenBoardSubtitle:['输入含缓存，输出含推理。','Input includes cache and output includes reasoning.'],
  tokenUnit:['Token','tokens'],tokenTotalShort:['总量','Total'],tokenSort:['Token 排序','Sort token usage'],
  tokenBoardLowerBound:['按已记录用量展示。≥ 标明用量缺口。','Shows recorded usage. ≥ marks a gap in usage.'],
  totalTokens:['总 token','Total tokens'],openTokens:['开放任务 token','Open-task tokens'],
  directedTokens:['定向任务 token','Directed-task tokens'],
  tokenSubtitle:['横轴为{metric}，纵轴为{score}。','X: {metric}. Y: {score}.'],
  tokenNote:['范围与费用图一致。输入含缓存，输出含推理。≥ 表示已记录用量下限。虚线采用用量及对应成绩齐全的配置。',
             'Uses the same task scope as the cost chart. Input includes cache and output includes reasoning. ≥ marks a recorded lower bound. The frontier uses complete usage and scores.'],
  tokenFrontierNote:['虚线采用用量及成绩齐全的配置。','The frontier uses complete usage and scores.'],
  tokenInput:['输入','Input'],tokenOutput:['输出','Output'],tokenReasoning:['其中推理','Reasoning within output'],
  tokenCacheRead:['缓存读取','Cache read'],tokenCacheWrite:['缓存写入','Cache write'],
  tokenLowerBound:['已记录用量下限','Recorded usage lower bound'],
  tokenRecordedTotal:['少量未返回的用量未计入。','A small amount of unreported usage is omitted.'],
  sharedReceiptNote:['少量用量回执缺失。用量与参考成本按已记录值展示和排序。',
   'A small share of usage receipts is missing. Usage and reference costs are shown and ranked using recorded values.'],
  totalShort:['总成本','Total'],openShort:['开放','Open'],directedShort:['定向','Directed'],
  overallScore:['总榜','Overall'],
  scopedCostSubtitle:['横轴为{metric}（美元），纵轴为{score}。',
                      'X: {metric} (USD). Y: {score}.'],
  scopedTimeSubtitle:['横轴为{metric}（{count} 个固定样本，分钟），纵轴为{score}。',
                      'X: {metric} ({count} fixed samples, minutes). Y: {score}.'],
  noCosts:['暂无费用齐全的任务组。','No task group has complete cost data yet.']
 });
 const node=(tag,text,cls)=>{const n=document.createElement(tag);if(text!=null)n.textContent=text;if(cls)n.className=cls;return n};
 const svg=(tag,attrs={},text)=>{const n=document.createElementNS(ns,tag);Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,String(v)));if(text!=null)n.textContent=text;return n};
 let lang='zh',axis='cost',mode='strict',scope='total',boardMode='cost',selected=new Set();
 const scopes=['total','open','directed'];
 const scopedScore=()=>Boolean(data.score_groups?.[scope]);
 const scoreLabel=(includeOverall=false)=>{
  const metric=({capability:'MC',partial:'RMC',strict:'SMC'})[mode];
  if(scopedScore())return t(scope==='open'?'openTasks':'directedTasks')+' '+metric;
  return includeOverall&&currentGroups?t('overallScore')+' '+metric:metric;
 };
 if(retries)Object.assign(labels,{
  subtitle:['参考成本按留档费率折算。','Reference cost uses the retained tariffs.'],
  scope:['默认每题计采用作答。开启含重试后，定向题最多加计一次前次有效作答。开放题采用作答和该次规则内收卷合计。','Each task uses its adopted attempt by default. The retry view adds at most one preceding effective attempt per directed task. Open tasks use their adopted attempt and its eligible collection.'],
  allResourceTasks:['全套评测','Full benchmark'],
  apiReference:['按 API 参考价折算（美元）','API reference pricing in USD'],
  timedSampleCount:['计时覆盖 {count}','{count} samples timed'],
  partialSampleNote:['标注样本数的点显示有计时样本的均值。','Points with a sample count show the mean of recorded samples.'],
  retryKey:['虚线：重试增量','Dashed: retry increment'],
  tokenRecordedTotal:['按已记录用量近似。','Approximate, from recorded usage.'],
  recordedCostNote:['部分用量回执缺失，参考成本按已记录用量折算。','Some usage receipts are missing. Reference costs use recorded usage.']
 });
 retries?.mount(document.querySelector('#cost-frontier .panel-head'));
 const costLabels={total:'total',open:'openCost',directed:'directedCost'};
 const timeLabels={total:'totalTime',open:'openTime',directed:'directedTime'};
 const tokenLabels={total:'totalTokens',open:'openTokens',directed:'directedTokens'};
 const axisLabels={cost:costLabels,time:timeLabels,tokens:tokenLabels};
 const axisTitles={cost:'costAxisButton',time:'timeAxisButton',tokens:'tokenAxisButton'};
 const axisNotes={cost:'costNote',time:'timeNote',tokens:'tokenNote'};
 const t=key=>labels[key][lang==='en'?1:0],locale=()=>lang==='en'?'en-US':'zh-CN';
 const recordedUsageNote={marker:'²',id:'cost-recorded-usage-note',label:'recordedCostNote'};
 const modelUsageNotes=new Map(Object.entries(sharedReceiptNote?{}:tokenReference?.notes??{}).flatMap(([model_id,note])=>
  note.marker?[[model_id,{...note,model_id,id:'cost-usage-note-'+model_id}]]:[]));
 const money=v=>'$'+v.toLocaleString(locale(),{minimumFractionDigits:2,maximumFractionDigits:2});
 const amount=cost=>currentGroups&&cost?.display_known_subtotal!==true&&cost?.display_recorded_total!==true?
  (cost?.total_usd??null):referenceCostAmount(cost);
 const costText=(cost,footnote)=>{
  if(amount(cost)==null)return '—';
  const marker=referenceCostNote(cost,compactCosts)?.marker;
  return formatReferenceCost(cost,lang,compactCosts,footnote?.marker??(retries&&marker==='²'?'':marker));
 };
 const costResource=(m,key)=>key==='total'?m:m.cost_breakdown?.[key];
 const timeResource=(m,key)=>key==='total'?m:m.time_breakdown?.[key];
 const timeValue=(m,key)=>timeResource(m,key)?.seconds??null;
 const timeCoverage=(m,key)=>{
  const time=timeResource(m,key);
  return time?.seconds!=null&&time.timed>0&&time.timed<time.planned?time.timed+'/'+time.planned:'';
 };
 const timingCoverageLabel=count=>t('timedSampleCount').replace('{count}',count);
 const tokenResource=(m,key=scope)=>viewUsage?.[m.model_id]?.[key];
 function usageFootnote(model,key='total'){
  if(sharedReceiptNote){
   const usage=tokenResource(model,key);
   return usage?.complete===false&&usage.display_recorded_total&&Number.isFinite(usage.total_tokens)?sharedReceiptNote:null;
  }
  if(!retries||tokenResource(model,'total')?.complete!==false)return null;
  return modelUsageNotes.get(model.model_id)??(model.total_usd==null?null:recordedUsageNote);
 }
 function costFootnote(model,key){
  const cost=costResource(model,key);
  if(sharedReceiptNote&&cost?.status==='partial'&&cost.display_recorded_total)return sharedReceiptNote;
  return key==='total'?usageFootnote(model):null;
 }
 const usageAt=(m,key,include)=>{
  const base=tokenReference?.models[m.model_id];
  return (retries?.usage(m.model_id,base,include)??base)?.[key];
 };
 const costAt=(m,include)=>retries?.cost(m,include)??m;
 const tokenNumber=value=>formatTokens(value,lang);
 const tokenLabel=value=>tokenNumber(value)+' '+t('tokenUnit');
 const tokenText=(m,key=scope)=>formatTokenUsage(tokenResource(m,key),lang);
 const tokenNote=m=>formatTokenNote(tokenReference?.notes[m.model_id]?.[lang],lang);
 function tokenDetails(m){
  const usage=tokenResource(m);
  const input=usage.uncached_input_tokens+usage.cached_input_tokens+usage.cache_write_input_tokens;
  return [
   t(tokenLabels[scope])+' '+tokenText(m),
   t('tokenInput')+' '+tokenNumber(input),
   t('tokenCacheRead')+' '+tokenNumber(usage.cached_input_tokens),
   t('tokenCacheWrite')+' '+tokenNumber(usage.cache_write_input_tokens),
   t('tokenOutput')+' '+tokenNumber(usage.output_tokens),
   usage.reasoning_output_tokens==null?null:t('tokenReasoning')+' '+tokenNumber(usage.reasoning_output_tokens),
   sharedReceiptNote?null:formatTokenNote(modelUsageNotes.get(m.model_id)?.[lang],lang)??(usage.display_recorded_total?t('tokenRecordedTotal'):
    tokenNote(m)??(usage.complete?null:t('tokenLowerBound')))
  ].filter(Boolean).join('\n');
 }
 const timeText=(m,key)=>{
  const seconds=timeValue(m,key);
  if(seconds==null)return '—';
  const approximate=retries&&timeResource(m,key)?.complete===false;
  return (approximate?'≈ ':'')+(seconds/60).toFixed(1);
 };
 function linearScale(highest){
  const high=Math.max(1,highest),base=10**Math.floor(Math.log10(high/5));
  const step=[1,2,5,10].find(n=>n*base>=high/5)*base;
  const limit=Math.ceil(high/step)*step;
  return {limit,ticks:Array.from({length:Math.round(limit/step)+1},(_,i)=>i*step)};
 }
 const scoreText=m=>{
  const score=m.scores[mode],value=score.value.toFixed(2);
  if(score.complete)return value;
  const range=Number.isFinite(score.lower)&&Number.isFinite(score.upper)?' ('+score.lower.toFixed(2)+'–'+score.upper.toFixed(2)+')':'';
  return t('confirmed')+' '+value+range;
 };
 const brand=m=>m.theme.color||m.theme.ink||'#556f98';
 const modelOrder=(a,b)=>window.MG?.compareModelOrder?.(a.model_id,b.model_id)??a.model_id.localeCompare(b.model_id);
 function link(m){
  const a=node('a',window.MG?.compactModelLabel?.(m)??m.label);a.title=m.label;
  window.MG?.appendModelSnapshot?.(a,m);
  const target='models/'+encodeURIComponent(m.model_id)+'/index.html?lang='+lang+'&score='+mode;
  const url=new URL(window.MG?MG.href(target):target,document.baseURI);
  url.searchParams.set('score',mode);a.href=url.href;return a;
 }
 function icon(m){const img=node('img');img.src=m.logo.data_url;img.alt='';return img}
 const costColumns=currentGroups?{total:['total','total'],open:['openTasks','openTasks'],directed:['directedTasks','directedTasks']}
  :{total:['total','total'],open_proofs:['openSort','openProofs'],other_tasks:['otherSort','otherTasks']};
 let costSort,boardToggle;
 if(grouped){
  const panel=document.getElementById('cost-reference');
  const method=panel.querySelector('[data-cost-t="method"]');
  const actions=node('div',null,'cost-sort-actions'),sort=node('div',null,'board-sort');
  if(tokenReference){
   boardToggle=node('div',null,'segmented cost-buttons');boardToggle.setAttribute('role','group');
   for(const [key,name] of [['cost','priceView'],['tokens','tokenView']]){
    const button=node('button');button.type='button';button.dataset.costView=key;button.dataset.costT=name;
    button.addEventListener('click',()=>{
     const url=new URL(location.href);
     if(key==='cost')url.searchParams.delete('cost-view');else url.searchParams.set('cost-view',key);
     history.replaceState(null,'',url);render();
    });
    boardToggle.append(button);
   }
   actions.append(boardToggle);
  }
  const label=node('span',null,'board-sort-label');label.dataset.costT='sort';
  costSort=node('div',null,'segmented cost-buttons');costSort.id='cost-sort';costSort.setAttribute('role','group');
  for(const [key,[name]] of Object.entries(costColumns)){
   const button=node('button');button.type='button';button.dataset.costSort=key;button.dataset.costT=name;
   button.addEventListener('click',()=>{
    const url=new URL(location.href);url.searchParams.set('sort-cost',key);
    history.replaceState(null,'',url);renderGroupedBoard();
   });
   costSort.append(button);
  }
  sort.append(label,costSort);method.before(actions);actions.append(sort,method);
  retries?.mount(panel.querySelector('.panel-head'));
  panel.classList.add('cost-with-sort');
  const style=node('style');
  style.textContent=`
   .cost-board.cost-grouped .cost-row{grid-template-columns:minmax(155px,1.25fr) minmax(30px,1fr) 84px 96px 96px;gap:12px}
   .cost-grouped .cost-split-heading{font-size:11px;color:var(--cost-muted);text-align:right}
   .cost-grouped .cost-split-heading :first-child{text-align:left}
   .cost-grouped .cost-split-heading span{white-space:normal}
   .cost-grouped .cost-split-status{display:block;font:10px/1.3 system-ui,sans-serif;color:var(--cost-muted);padding-top:3px}
   .cost-with-sort .panel-head:not(.retry-resource-head),.cost-sort-actions{display:flex;align-items:center;flex-wrap:wrap;gap:12px}
   .cost-sort-actions>a{font-size:11px;white-space:nowrap}
   .cost-sort-actions .board-sort{min-width:0;max-width:100%}
   .cost-sort-actions .cost-buttons button{white-space:nowrap}
   .cost-grouped [data-cost-active]{font-weight:650;color:var(--ink);background:var(--canvas,#f0f3fa);border-radius:4px;padding-block:3px}
   @media(max-width:700px){.cost-board.cost-grouped .cost-row{grid-template-columns:minmax(0,1fr) repeat(3,minmax(0,4.4em));gap:8px}
   .cost-grouped .cost-track,.cost-grouped .cost-split-spacer{display:none}.cost-grouped .cost-split-heading{line-height:1.25}
   .cost-grouped .cost-rank{display:inline-block;width:15px}.cost-sort-actions .board-sort-label{display:none}}
   @media(max-width:390px){.cost-board.cost-grouped .cost-row{gap:6px}.cost-grouped .cost-split-heading{font-size:10px}.cost-grouped .cost-readout{font-size:10px}}
  `;
  if(currentGroups){
   style.textContent+='\n'+[
    '.cost-bands {--chart-readout-width:126px}',
    '.cost-bands .score-readout {grid-template-columns:2.8em minmax(0,1fr)}',
    '.cost-bands .cost-readout {white-space:nowrap;color:var(--muted)}',
    '.cost-bands [data-cost-active] {font-weight:650;color:var(--ink)}',
    '.cost-bands .chart-caption {margin-bottom:4px}',
    '.cost-bands .score-bar {border-radius:0}',
    '.cost-chart-controls .cost-resource-scope {flex-wrap:wrap;max-width:100%}'
   ].join('\n');
   board.classList.add('cost-bands','horizontal-score-chart');
  }else board.classList.add('cost-grouped');
  board.before(style);
  const missing=document.getElementById('cost-unavailable');missing.style.display='none';
 }
 function moneyCell(model,key,metric){
  const item=costResource(model,key);
  const footnote=amount(item)!=null?costFootnote(model,key):null;
  const cell=node('span',item?costText(item,footnote):'—','cost-readout');
  cell.dataset.costColumn='cost-'+key.replaceAll('_','-');
  cell.toggleAttribute('data-cost-active',key===metric);
  cell.setAttribute('aria-label',t(costColumns[key][1])+' '+cell.textContent);
  if(footnote)cell.setAttribute('aria-describedby',footnote.id);
  return cell;
 }
 function tokenCell(model,key,metric){
  const usage=tokenResource(model,key);
  const footnote=usage?.complete===false?usageFootnote(model,key):null;
  const marker=footnote?.marker??'';
  const quantity=tokenText(model,key);
  const cell=node('span',quantity+marker,'cost-readout');
  cell.dataset.costColumn='tokens-'+key;
  cell.toggleAttribute('data-cost-active',key===metric);
  cell.setAttribute('aria-label',t(tokenLabels[key])+' '+quantity+' '+t('tokenUnit'));
  if(footnote)cell.setAttribute('aria-describedby',footnote.id);
  if(usage)cell.title=quantity+' '+t('tokenUnit')+(!sharedReceiptNote&&usage.display_recorded_total?'\n'+t('tokenRecordedTotal'):'');
  return cell;
 }
 function renderResourceBands(rows,metric){
  const tokens=boardMode==='tokens';
  const tone={total:'strict',open:'capability',directed:'partial'};
  const swatch={total:'smc',open:'mc',directed:'rmc'};
  const legend=node('div',null,'chart-legend');
  for(const key of scopes){
   const item=node('span'),sample=node('i',null,'legend-swatch '+swatch[key]);
   sample.setAttribute('aria-hidden','true');
   item.append(sample,node('span',t(tokens&&key==='total'?'totalTokens':costColumns[key][1])));legend.append(item);
  }
  const caption=node('div',null,'chart-caption');caption.append(node('span',t(tokens?'tokenUnit':'currency')),legend);
  const value=(model,key)=>tokens?(tokenResource(model,key)?.total_tokens??0):amount(costResource(model,key));
  const at=(model,key,include)=>tokens?(usageAt(model,key,include)?.total_tokens??0):
   amount(costResource(costAt(model,include),key));
  const highest=Math.max(0,...rows.flatMap(({model})=>scopes.map(key=>at(model,key,true)??0)));
  if(retries?.enabled())legend.append(node('span',t('retryKey')));
  const {limit,ticks}=linearScale(highest),scale=node('div',null,'score-x-axis');
  scale.setAttribute('aria-hidden','true');
  for(const value of ticks){
   const tick=node('span',tokens?tokenNumber(value):'$'+value.toLocaleString(locale()));tick.style.left=(value/limit*100)+'%';scale.append(tick);
  }
  board.style.setProperty('--score-grid-step',100/(ticks.length-1)+'%');
  board.style.setProperty('--score-zero','0%');
  board.replaceChildren(caption,scale);
  if(!rows.length)board.append(node('p',t(tokens?'noData':'noCosts'),'panel-foot'));
  rows.forEach(({model:m,cost},index)=>{
   const row=node('div',null,'bar-group'),identity=node('div',null,'cost-identity');
   row.setAttribute('role','listitem');row.dataset.costModel=m.model_id;row.dataset.provider=m.logo.label;
   window.MG?.markDelivery?.(row,m.model_id);
   row.style.setProperty('--model-color',brand(m));row.style.setProperty('--model-ink',m.theme.ink||brand(m));
   const numbered=tokens?rankableTokenUsage(tokenResource(m,metric)):
    amount(cost)!=null&&(cost.display_known_subtotal!==true||cost.display_recorded_total===true);
   if(index===0&&numbered)row.classList.add('rank-leader');
   identity.append(node('span',numbered?String(index+1):'—','cost-rank'),icon(m),link(m));
   const bands=node('div',null,'metric-bars');
   for(const key of scopes){
    const measured=value(m,key);
    const band=node('div',null,'metric-bar-row'),track=node('div',null,'bar-track');
    band.dataset.costSeries=key;track.setAttribute('aria-hidden','true');
    const base=at(m,key,false);
    if(base>0){
     const fill=node('div',null,'score-bar mode-'+tone[key]);fill.style.width=(base/limit*100)+'%';track.append(fill);
    }
    if(retries?.enabled())retries.extend(track,base,measured,limit);
    const readout=node('span',null,'score-readout');
    readout.append(node('small',t(tokens&&key==='total'?'tokenTotalShort':key+'Short')),
     tokens?tokenCell(m,key,metric):moneyCell(m,key,metric));
    const summary=retries?.describe(base,measured,tokens?tokenLabel:money,
     !(sharedReceiptNote&&usageFootnote(m,key))&&(tokens?tokenResource(m,key)?.complete===false:costResource(m,key)?.status==='estimated'));
    if(summary)readout.title=summary;
    band.append(track,readout);bands.append(band);
   }
   row.append(identity,bands);board.append(row);
  });
 }
 function renderGroupedBoard(){
  const tokens=boardMode==='tokens';
  const requested=new URLSearchParams(location.search).get('sort-cost');
  const legacy=currentGroups?{open_proofs:'open',other_tasks:'directed'}:{};
  const chosen=legacy[requested]??requested;
  const metric=Object.hasOwn(costColumns,chosen)?chosen:'total';
  if(boardToggle){
   boardToggle.setAttribute('aria-label',t('resourceDisplay'));
   boardToggle.querySelectorAll('[data-cost-view]').forEach(button=>{
    button.setAttribute('aria-pressed',String(button.dataset.costView===boardMode));
   });
   document.getElementById('cost-title').textContent=t(tokens?'tokenBoardTitle':'title');
   const subtitle=document.querySelector('#cost-reference [data-cost-t="subtitle"]');
   subtitle.textContent=retries?[t('allResourceTasks'),retries.basis(),t(tokens?'tokenBoardSubtitle':'apiReference')].join(' · '):
    t(tokens?'tokenBoardSubtitle':'subtitle');
  }
  costSort.setAttribute('aria-label',t(tokens?'tokenSort':'costSort'));
  costSort.querySelectorAll('[data-cost-sort]').forEach(button=>{
   const key=button.dataset.costSort;
   button.textContent=t(tokens&&key==='total'?'totalTokens':costColumns[key][0]);
   button.setAttribute('aria-pressed',String(button.dataset.costSort===metric));
  });
  board.setAttribute('aria-label',t('costRanking').replace('{metric}',t(tokens?tokenLabels[metric]:costColumns[metric][1])));
  const visible=currentGroups?data.models.filter(m=>[m,...Object.values(m.cost_breakdown??{})].some(c=>amount(c)!=null)):data.models;
  const rows=tokens?referenceTokenOrder(data.models,viewUsage,metric,modelOrder):referenceCostOrder(visible,metric,modelOrder);
  if(currentGroups){renderResourceBands(rows,metric);return}
  const max=Math.max(1,...rows.map(({cost})=>amount(cost)??0));
  const header=node('div',null,'cost-row cost-split-heading');header.setAttribute('role','presentation');
  header.append(node('span',t('model')),node('span',null,'cost-split-spacer'));
  for(const [key,[,label]] of Object.entries(costColumns)){
   const heading=node('span',t(label));heading.toggleAttribute('data-cost-active',key===metric);header.append(heading);
  }
  board.replaceChildren(header);
  rows.forEach(({model:m,cost},index)=>{
   const row=node('div',null,'cost-row');
   if(index===0&&cost?.total_usd!=null)row.classList.add('rank-leader');
   row.setAttribute('role','listitem');row.dataset.costModel=m.model_id;row.style.setProperty('--cost-brand',brand(m));
   const identity=node('div',null,'cost-identity');
   identity.append(node('span',cost?.total_usd==null?'—':String(index+1),'cost-rank'),icon(m),link(m));
   const track=node('div',null,'cost-track');track.setAttribute('aria-hidden','true');
   const fill=node('div',null,'cost-fill'),v=amount(cost);
   if(v>0){fill.style.width=(v/max*100)+'%';track.append(fill)}
   const total=moneyCell(m,'total',metric);
   const pending=m.new_test_resources?.pending_attempts;
   if(!currentGroups&&pending)total.append(node('small',t('pendingCost').replace('{count}',pending),'cost-split-status'));
   row.append(identity,track,total,...Object.keys(costColumns).slice(1).map(
    key=>moneyCell(m,key,metric)));
   board.append(row);
  });
 }
 function renderBoard(){
  if(grouped){renderGroupedBoard();return}
  const ranked=data.models.filter(m=>m.total_usd!=null).sort((a,b)=>a.total_usd-b.total_usd||modelOrder(a,b));
  const maximum=Math.max(1,...ranked.map(m=>m.total_usd));board.replaceChildren();
  ranked.forEach((m,index)=>{
   const row=node('div',null,'cost-row '+m.status);row.setAttribute('role','listitem');row.dataset.costModel=m.model_id;row.style.setProperty('--cost-brand',brand(m));
   if(index===0)row.classList.add('rank-leader');
   const identity=node('div',null,'cost-identity');identity.append(node('span',String(index+1),'cost-rank'),icon(m),link(m));
   const track=node('div',null,'cost-track');track.setAttribute('aria-hidden','true');const fill=node('div',null,'cost-fill');fill.style.width=(m.total_usd===0?0:Math.max(.25,m.total_usd/maximum*100))+'%';fill.hidden=m.total_usd===0;track.append(fill);
   const readout=node('span',costText(m),'cost-readout');if(m.estimate_range_usd)readout.title=t('range')+' '+m.estimate_range_usd.map(money).join('–');
   row.append(identity,track,readout);board.append(row);
  });
  const missing=document.getElementById('cost-unavailable');missing.replaceChildren();
  data.models.filter(m=>m.total_usd==null).sort(modelOrder).forEach(m=>{const item=node('span',null,'cost-unavailable-item');item.append(icon(m),link(m),node('strong',costText(m)),node('span',m.status==='partial'?t('partial'):t('unknown')));missing.append(item)});
 }
 let scopeGroup;
 const usageNotes=tokenReference&&!sharedReceiptNote?node('div',null,'panel-foot'):null;
 let plotInteractions;
 if(tokenReference){
  const button=node('button');
  button.type='button';button.dataset.costAxis='tokens';button.dataset.costT='tokenAxisButton';
  document.querySelector('[data-cost-axis="time"]').after(button);
 }
 if(usageNotes){
  usageNotes.id='cost-token-notes';usageNotes.hidden=true;
  plot.parentElement.after(usageNotes);
 }
 if(currentGroups){
  scopeGroup=node('div',null,'segmented cost-buttons cost-resource-scope');
  scopeGroup.id='cost-resource-scope';scopeGroup.setAttribute('role','group');
  for(const key of scopes){
   const button=node('button');button.type='button';button.dataset.costResource=key;
   scopeGroup.append(button);
  }
  document.querySelector('[data-cost-axis="time"]').parentElement.after(scopeGroup);
 }

 function renderPlot(){
  plotInteractions?.abort();
  const W=1040,H=486,left=70,right=955,top=58,bottom=410;
  plot.setAttribute('viewBox','0 0 '+W+' '+H);
  const chartNote=axis==='tokens'&&sharedReceiptNote?'tokenFrontierNote':axisNotes[axis];
  plot.replaceChildren(svg('title',{id:'cost-svg-title'},t(axisTitles[axis])),
   svg('desc',{id:'cost-svg-desc'},t(chartNote)+' '+t('submissionNote')));
  const resource=(m,include=undefined)=>{
   const priced=include===undefined?m:costAt(m,include);
   return axis==='tokens'?(include===undefined?tokenResource(m):usageAt(m,scope,include))?.total_tokens:
    axis==='cost'?amount(costResource(priced,scope)):timeValue(priced,scope);
  };
  const divisor=axis==='time'?60:1;
  const axisValue=m=>resource(m)/divisor;
  const rows=(axis==='tokens'?tokenModels.map(m=>costAt(m)):data.models)
   .filter(m=>window.MG?.modelVisible?.(m.model_id)!==false&&resource(m)!=null)
   .map(m=>scopedScore()?{...m,scores:m.score_breakdown?.[scope]}:m)
   .filter(m=>Number.isFinite(m.scores?.[mode]?.value));
  if(usageNotes){
   usageNotes.hidden=axis!=='tokens';
   usageNotes.replaceChildren(...(axis==='tokens'?[node('p',t('tokenNote')),
    ...rows.filter(m=>!tokenResource(m).complete&&tokenNote(m)).map(m=>node('p',tokenNote(m)))]:[]));
  }
  if(!rows.length){plot.append(svg('text',{x:W/2,y:H/2,'text-anchor':'middle'},t('noData')));document.getElementById('cost-plot-table').replaceChildren();return}
  let x,ticks;
  if(axis!=='time'){
   const high=Math.max(...rows.map(m=>axis==='tokens'?resource(m,true)/divisor:
    Math.max(resource(m,true)/divisor,costResource(m,scope).estimate_range_usd?.[1]??0)));
   const range=linearScale(high);
   x=v=>left+v/range.limit*(right-left);ticks=range.ticks;
  }else{
   const max=Math.max(...rows.map(m=>resource(m,true)/divisor),1),step=max>100?30:max>40?10:max>15?5:2,limit=Math.ceil(max/step)*step;
   x=v=>left+v/limit*(right-left);ticks=Array.from({length:Math.round(limit/step)+1},(_,i)=>i*step);
  }
  const domain=scoreDomain(rows.map(m=>m.scores[mode].value),scopedScore());
  plot.dataset.scoreMin=String(domain.lower);plot.dataset.scoreMax=String(domain.upper);
  const y=v=>bottom-(Math.max(domain.lower,Math.min(domain.upper,v))-domain.lower)/(domain.upper-domain.lower)*(bottom-top);
  for(const value of domain.ticks){plot.append(svg('line',{x1:left,y1:y(value),x2:right,y2:y(value),class:'cost-grid'}),svg('text',{x:left-14,y:y(value)+4,'text-anchor':'end',class:'cost-axis-text'},value))}
  ticks.forEach(value=>{
   const label=axis==='tokens'?tokenNumber(value):axis==='cost'?'$'+value.toLocaleString(locale()):value;
   plot.append(svg('line',{x1:x(value),y1:top,x2:x(value),y2:bottom,class:'cost-grid'}),
    svg('text',{x:x(value),y:bottom+24,'text-anchor':'middle',class:'cost-axis-text'},label));
  });
  const unit=axis==='cost'?'currency':'minutes';
  const axisName=currentGroups?t(axisLabels[axis][scope])+(axis==='tokens'?'':' / '+t(unit)):t(axis==='cost'?'costAxis':'timeAxis');
  plot.append(svg('text',{x:left,y:17,class:'cost-axis-title'},scoreLabel()+' / 100 · '+domain.lower+'–100'),svg('text',{x:(left+right)/2,y:H-27,'text-anchor':'middle',class:'cost-axis-title'},axisName));
  const frontierIds=axis==='tokens'?tokenFrontier(rows,viewUsage,scope,mode):
   retries||window.MG?.filterEnabled?measuredFrontier(rows,mode,m=>
    (axis==='time'?timeResource(m,scope)?.complete!==false:costResource(m,scope)?.status==='observed')?resource(m):null):
    (scope==='total'?data.frontiers:data.group_frontiers?.[scope])?.[mode]?.[axis]??[];
  const frontier=new Set(frontierIds),byId=Object.fromEntries(rows.map(m=>[m.model_id,m]));
  const fp=frontierIds.filter(id=>byId[id]).map(id=>byId[id]);
  const connectorLayer=svg('g',{class:'cost-connectors','aria-hidden':'true'}),pointLayer=svg('g'),labelLayer=svg('g');
  plot.append(connectorLayer);
  if(fp.length>1)plot.append(svg('path',{d:fp.map((m,i)=>(i?'L':'M')+x(axisValue(m))+','+y(m.scores[mode].value)).join(' '),class:'cost-frontier-path'}));
  // Geometry is independent of score projection; only labels may move.
  plot.append(pointLayer,labelLayer);
  const placed=[],states=new Map(),tooltip=document.getElementById('cost-tooltip'),wrap=plot.parentElement;
  const labelSize=Number.parseFloat(getComputedStyle(plot).getPropertyValue('--board-label-size'))||12;
  const screenScale=plot.getBoundingClientRect().width/W||1,fontSize=labelSize/screenScale,labelPadding=3;
  rows.forEach((m,index)=>{
   const cx=x(axisValue(m)),cy=y(m.scores[mode].value),r=3.5;
   const priced=costResource(m,scope);
   const resourceStatus=axis==='tokens'?(tokenResource(m).complete?'observed':'partial'):
    axis==='time'&&timeResource(m,scope)?.complete===false?'estimated':
    axis==='cost'&&(retries||!compactCosts||priced.status!=='estimated')?priced.status:'observed';
   const {active_final,confirmed_normal,unknown,planned}=m.answer_delivery;
   const reported=active_final??(confirmed_normal!=null&&unknown>0?'≥'+confirmed_normal:'—');
   const expected=planned??39,complete=active_final===expected;
   const delivery=t('normalSubmissions')+' '+reported+'/'+expected;
   const coverage=axis==='time'?timeCoverage(m,scope):'';
   if(axis==='cost'&&!compactCosts&&priced.estimate_range_usd)pointLayer.append(svg('line',{x1:x(priced.estimate_range_usd[0]),y1:cy,x2:x(priced.estimate_range_usd[1]),y2:cy,class:'cost-error-bar',stroke:brand(m)}));
   const receipt=axis==='cost'?costFootnote(m,scope):axis==='tokens'&&sharedReceiptNote?usageFootnote(m,scope):null;
   const resourceText=axis==='tokens'?tokenText(m)+' '+t('tokenUnit'):
    axis==='cost'?costText(priced,receipt):timeText(m,scope)+' '+t('minutes')+
     (coverage?' · '+timingCoverageLabel(coverage):'');
   const pointClass=retries&&resourceStatus==='estimated'?'cost-model-point':'cost-model-point '+resourceStatus;
   const p=svg('circle',{cx,cy,r,class:pointClass,
    fill:complete?brand(m):'#fff',stroke:brand(m),tabindex:0,role:'button','data-cost-point':m.model_id,
    'aria-pressed':selected.has(m.model_id),
    'aria-label':m.label+' · '+resourceText+' · '+scoreLabel()+' '+scoreText(m)+' · '+delivery});
   const summary=retries?.describe(resource(m,false),resource(m),
    axis==='tokens'?tokenLabel:axis==='time'?v=>(v/60).toFixed(1)+' '+t('minutes'):money,
    axis!=='cost'&&resourceStatus!=='observed'&&!receipt&&!coverage);
   if(summary)p.setAttribute('aria-description',summary);
   if(receipt)p.setAttribute('aria-describedby',receipt.id);
   if(frontier.has(m.model_id))p.setAttribute('stroke-width','3');
   const target=svg('g',{class:'cost-model-target','data-cost-model':m.model_id});
   const halo=svg('circle',{cx,cy,r:7,class:'cost-point-halo',fill:'none',stroke:brand(m),'aria-hidden':'true'});
   target.append(halo,p);pointLayer.append(target);
   if(axis==='cost'&&resourceStatus==='partial'&&!priced.display_recorded_total)target.append(svg('path',{d:`M${cx+r+4},${cy}h18m-5,-4l5,4l-5,4`,fill:'none',stroke:brand(m),'stroke-width':1.5}));
   const text=svg('text',{class:'cost-label','font-size':fontSize,visibility:'hidden'});
   const qualifier=m.label.match(/ \([^()]+\)$/);
   const effort=m.snapshot&&m.full_label?.match(/ \(([^()]+)\)$/)?.[1];
   text.textContent=effort?m.short_label:qualifier?m.label.slice(0,qualifier.index):m.label;
   text.style.fontSize=fontSize+'px';
   text.style.setProperty('--cost-model-ink',m.theme.ink||brand(m));
   labelLayer.append(text);
   if(effort){
    const offset=text.getComputedTextLength()+fontSize*.35;
    const tag={x:offset,class:'cost-label-qualifier','font-size':fontSize*.75};
    text.append(svg('tspan',{...tag,y:-fontSize*.39},m.snapshot),svg('tspan',{...tag,y:fontSize*.41},effort));
    if(coverage){
     const tags=[...text.children].map(node=>node.getComputedTextLength());
     text.append(svg('tspan',{x:offset+Math.max(...tags),y:0,class:'cost-label-qualifier'},' · '+coverage));
    }
   }else{
    if(qualifier)text.append(svg('tspan',{class:'cost-label-qualifier'},qualifier[0]));
    if(coverage)text.append(svg('tspan',{class:'cost-label-qualifier'},' · '+coverage));
   }
   const measured=text.getBBox();text.removeAttribute('visibility');
   const label=svg('g',{class:'cost-label-target','data-cost-label':m.model_id,'data-cost-model':m.model_id,role:'button','aria-label':m.label,'aria-pressed':selected.has(m.model_id)});
   const hit=svg('rect',{fill:'transparent',rx:3});label.append(hit,text);labelLayer.append(label);
   const line=svg('line',{class:'cost-label-connector',stroke:brand(m),'data-cost-model':m.model_id,'data-cost-connector':m.model_id});connectorLayer.append(line);
   const isolation=Math.min(...rows.filter(o=>o!==m).map(o=>Math.hypot(cx-x(axisValue(o)),cy-y(o.scores[mode].value))),1000);
   placed.push({id:m.model_id,cx,cy,r,width:measured.width+labelPadding*2,height:measured.height+labelPadding*2,
    priority:(frontier.has(m.model_id)?10000:0)+isolation,required:selected.has(m.model_id)});
   states.set(m.model_id,{m,p,target,label,text,hit,line,measured,delivery,stacked:!!effort});
  });
  const segments=fp.slice(1).map((m,i)=>({x1:x(axisValue(fp[i])),y1:y(fp[i].scores[mode].value),x2:x(axisValue(m)),y2:y(m.scores[mode].value)}));
  // Leave space for complete names above the 100-point gridline.
  const layouts=globalThis.MathGaugeCostLabels.layout(placed,{bounds:{left:left-8,top:24,right:W-8,bottom:bottom-4},
   mode:'all',padding:4,lines:segments,interactiveConnectors:true});
  layouts.forEach(layout=>{
   const state=states.get(layout.id);state.layout=layout;
   const labelX=layout.x+labelPadding-state.measured.x,labelY=layout.y+labelPadding-state.measured.y;
   if(state.stacked)state.text.setAttribute('transform',`translate(${labelX} ${labelY})`);
   else{state.text.setAttribute('x',labelX);state.text.setAttribute('y',labelY);}
   for(const [attr,value] of Object.entries({x:layout.x,y:layout.y,width:layout.width,height:layout.height}))state.hit.setAttribute(attr,value);
   for(const attr of ['x1','y1','x2','y2'])state.line.setAttribute(attr,layout.connector[attr]);
   state.label.dataset.costVisible=String(layout.visible);
  });
  let hoverId=null,focusId=null;
  function highlight(id,event){
   plot.classList.toggle('cost-has-active',id!=null);
   states.forEach((state,key)=>{
    const active=key===id,pinned=selected.has(key);
    for(const part of [state.target,state.label,state.line]){part.classList.toggle('cost-active',active);part.classList.toggle('cost-pinned',pinned)}
    state.line.style.display=active||pinned||state.layout.connector.needed?'':'none';
   });
   if(id==null){tooltip.hidden=true;return}
   const state=states.get(id),m=state.m,score=scoreLabel()+' '+scoreText(m);
   const priced=costResource(m,scope);
   const timingName=currentGroups?t(timeLabels[scope])+' / '+t('minutes'):t('timeLabel');
   const coverage=timeCoverage(m,scope);
   const note=referenceCostNote(m,compactCosts);
   const name=window.MG?.fullModelLabel?.(m)??m.label;
   tooltip.textContent=axis==='tokens'?[name,state.delivery,tokenDetails(m),score].join('\n'):
    name+'\n'+state.delivery+'\n'+t(costLabels[scope])+' '+costText(priced,costFootnote(m,scope))+'\n'+score+
    (timeValue(m,scope)==null?'':'\n'+timingName+' '+timeText(m,scope)+
     (coverage?' · '+timingCoverageLabel(coverage):''))+
    (!compactCosts&&priced?.estimate_range_usd?'\n'+t('range')+' '+priced.estimate_range_usd.map(money).join('–'):
     priced?.status==='partial'&&!priced.display_recorded_total?'\n'+t('lowerBound'):'')+
    (note?.text?.[lang]&&!(retries&&note.marker==='²')?'\n'+note.marker+' '+note.text[lang]:'');
   tooltip.hidden=false;
   const box=wrap.getBoundingClientRect(),pbox=state.p.getBoundingClientRect(),px=event?.clientX??pbox.left+pbox.width/2,py=event?.clientY??pbox.top;
   tooltip.style.left=Math.max(wrap.scrollLeft+4,Math.min(px-box.left+wrap.scrollLeft+12,wrap.scrollLeft+box.width-tooltip.offsetWidth-8))+'px';
   tooltip.style.top=Math.max(5,py-box.top-tooltip.offsetHeight-12)+'px';
  }
  function hitModel(event){
   const label=event.target.closest('[data-cost-label]');if(label)return label.dataset.costLabel;
   const matrix=plot.getScreenCTM();if(!matrix)return null;
   const at=new DOMPoint(event.clientX,event.clientY).matrixTransform(matrix.inverse());
   const threshold=(event.pointerType==='touch'?22:12)/Math.hypot(matrix.a,matrix.b);
   let nearest=null,distance=threshold;
   placed.forEach(point=>{const d=Math.hypot(point.cx-at.x,point.cy-at.y);if(d<distance){distance=d;nearest=point.id}});
   return nearest;
  }
  plotInteractions=new AbortController();
  const handlers={
   pointermove(event){
    if(event.pointerType==='touch')return;
    hoverId=hitModel(event);highlight(hoverId??focusId,event);
   },
   pointerleave(){hoverId=null;highlight(focusId)},
   focus(event){focusId=event.target.dataset.costPoint??null;highlight(focusId)},
   blur(){focusId=null;highlight(hoverId)},
   click(event){const id=hitModel(event);if(id)toggleSelection(id,true)},
   keydown(event){
    const id=event.target.dataset.costPoint;
    if(id&&['Enter',' '].includes(event.key)){event.preventDefault();toggleSelection(id,true)}
   }
  };
  for(const [name,handler] of Object.entries(handlers)){
   plot.addEventListener(name,handler,{capture:name==='focus'||name==='blur',signal:plotInteractions.signal});
  }
  highlight(null);
  const table=document.getElementById('cost-plot-table');table.replaceChildren();
  [...rows].sort(modelOrder).forEach(m=>{
   const tr=document.createElement('tr'),name=node('th');name.scope='row';name.append(link(m));tr.append(name);
   const coverage=timeCoverage(m,scope);
   const time=timeText(m,scope)+(coverage?' · '+coverage:'');
   const measured=axis==='tokens'?tokenText(m):costText(costResource(m,scope),costFootnote(m,scope));
   for(const text of [measured,scoreText(m),time])tr.append(node('td',text,'numeric'));
   const cell=node('td'),pin=node('button',t(selected.has(m.model_id)?'unpinLabel':'pinLabel'),'cost-pin-button');pin.type='button';pin.dataset.costPin=m.model_id;
   pin.setAttribute('aria-pressed',String(selected.has(m.model_id)));pin.setAttribute('aria-label',t(selected.has(m.model_id)?'unpinLabel':'pinLabel')+' · '+m.label);
   pin.addEventListener('click',()=>{toggleSelection(m.model_id);document.querySelector('[data-cost-pin="'+m.model_id+'"]').focus({preventScroll:true})});
   cell.append(pin);tr.append(cell);table.append(tr);
  });
 }
 function toggleSelection(id,restorePoint=false){
  const ids=new Set(selected);if(ids.has(id))ids.delete(id);else ids.add(id);
  const url=new URL(location.href);if(ids.size)url.searchParams.set('cost-selected',[...ids].sort().join(','));else url.searchParams.delete('cost-selected');
  history.replaceState(null,'',url);render();
  if(restorePoint)plot.querySelector('[data-cost-point="'+id+'"]')?.focus({preventScroll:true});
 }
 function clearSelection(){
  if(!selected.size)return;
  const url=new URL(location.href);url.searchParams.delete('cost-selected');history.replaceState(null,'',url);render();
 }
 function render(){
  data.models=allModels.filter(model=>window.MG?.modelVisible?.(model.model_id)!==false).map(m=>costAt(m));
  if(retries&&tokenReference)viewUsage=Object.fromEntries(Object.entries(tokenReference.models).map(([id,usage])=>[id,retries.usage(id,usage)]));
  const params=new URLSearchParams(location.search);lang=params.get('lang')==='en'?'en':'zh';
  const requestedAxis=params.get('cost-axis');
  axis=requestedAxis==='tokens'&&tokenReference?'tokens':requestedAxis==='time'?'time':'cost';
  boardMode=tokenReference&&params.get('cost-view')==='tokens'?'tokens':'cost';
  mode=window.MG?MG.scorePreference(location.search,'cost-score'):(modes.includes(params.get('cost-score'))?params.get('cost-score'):'strict');
  const requestedScope=params.get('cost-resource');
  scope=currentGroups&&scopes.includes(requestedScope)?requestedScope:'total';
  const validIds=new Set(data.models.map(m=>m.model_id));selected=new Set((params.get('cost-selected')||'').split(',').filter(id=>validIds.has(id)));
  document.getElementById('cost-tooltip').hidden=true;
  document.querySelectorAll('[data-cost-t]').forEach(n=>{
   let text=t(n.dataset.costT);
   if(n.dataset.costT==='argonPriceNote'){
    const total=data.models.find(m=>m.model_id==='gemini-4-argon')?.total_usd;
    text=text.replace('{current}',total==null?'—':money(total)).replace('{regular}',total==null?'—':money(total*2));
   }
   n.textContent=text;
  });
  document.querySelectorAll('[data-cost-t="argonPriceLabel"]').forEach(n=>n.parentElement.hidden=!data.models.some(model=>model.model_id==='gemini-4-argon'));
  document.querySelectorAll('[data-cost-axis]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.costAxis===axis)));
  document.querySelectorAll('[data-cost-score]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.costScore===mode)));
  document.getElementById('cost-selection-count').textContent=selected.size?t('selectionCount').replace('{count}',selected.size):'';
  document.getElementById('cost-clear-selection').hidden=!selected.size;
  document.getElementById('cost-interaction-hint').textContent=t('interactionHint');
  document.getElementById('cost-frontier-title').textContent=t(axisTitles[axis]);
  let subtitle=t(axis==='cost'?'costSubtitle':'timeSubtitle');
  if(currentGroups){
   const scopedLabels=axisLabels[axis];
   scopeGroup.setAttribute('aria-label',t('resourceScope'));
   scopeGroup.querySelectorAll('[data-cost-resource]').forEach(button=>{
    const key=button.dataset.costResource;
    button.setAttribute('aria-pressed',String(key===scope));button.textContent=t(scopedLabels[key]);
   });
   subtitle=t(axis==='tokens'?'tokenSubtitle':axis==='cost'?'scopedCostSubtitle':'scopedTimeSubtitle')
    .replace('{metric}',t(scopedLabels[scope])).replace('{count}',data.time_sample_counts?.[scope]??data.time_sample_count);
   const tableHead=document.getElementById('cost-plot-table').closest('table').tHead;
   tableHead.rows[0].cells[1].textContent=t((axis==='tokens'?tokenLabels:costLabels)[scope]);
   tableHead.rows[0].cells[3].textContent=t(timeLabels[scope])+' / '+t('minutes');
  }
  document.getElementById('cost-frontier-subtitle').textContent=subtitle.replace('{score}',scoreLabel(true))+
   (retries?' · '+retries.basis():'');
  document.getElementById('cost-measure-legend').textContent=t('fullSubmission');
  const hasEstimates=!compactCosts&&data.models.some(m=>axis==='cost'?
   costResource(m,scope)?.status==='estimated':axis==='time'&&timeResource(m,scope)?.complete===false);
  document.getElementById('cost-estimate-legend').hidden=!hasEstimates;
  document.getElementById('cost-estimate-legend').style.display=hasEstimates?'':'none';
  const frontierNote=document.getElementById('cost-frontier-note');
  frontierNote.textContent=axis==='tokens'&&sharedReceiptNote?
   (boardMode==='tokens'?'':t('tokenBoardSubtitle')):t(axisNotes[axis]);
  if(axis==='time'&&data.models.some(m=>timeCoverage(m,scope)))frontierNote.textContent+=' '+t('partialSampleNote');
  frontierNote.hidden=!frontierNote.textContent;
  document.getElementById('cost-table-score').textContent=scoreLabel();
  const notesBody=document.getElementById('cost-notes-body');
  if(!compactCosts){
   let review=document.getElementById('cost-review-overhead');
   if(data.review_overhead){
    if(!review){review=node('p',null,'panel-foot');review.id='cost-review-overhead';notesBody.append(review)}
    review.hidden=false;
    review.textContent=t('reviewCost')+'：'+(data.review_overhead.total_usd==null?t('reviewCostUnknown'):money(data.review_overhead.total_usd))+' · '+t('reviewSeparate');
   }else if(review)review.hidden=true;
  }
  const usageNotes=new Set(data.models.map(model=>usageFootnote(model)));
  const showsLowerBound=data.models.some(m=>scopes.some(key=>{
   const usage=tokenResource(m,key);
   return Number.isFinite(usage?.total_tokens)&&!rankableTokenUsage(usage);
  }));
  const referenceNotes=boardMode==='tokens'?(showsLowerBound?[{text:t('tokenBoardLowerBound')}]:[]):
   costNoteRows(data.models,lang,compactCosts).filter(note=>sharedReceiptNote?note.marker==='¹':!retries||note.marker!=='²');
  if(sharedReceiptNote){
   if(usageNotes.has(sharedReceiptNote))referenceNotes.push({...sharedReceiptNote,text:t('sharedReceiptNote')});
  }else{
   if(boardMode==='tokens')referenceNotes.push(...Object.entries(tokenReference.notes).filter(([id])=>
    !usageNotes.has(modelUsageNotes.get(id))&&data.models.some(m=>m.model_id===id))
    .map(([model_id,note])=>({model_id,text:scopes.some(key=>tokenReference.models[model_id]?.[key]?.display_recorded_total)
     ?t('tokenRecordedTotal'):formatTokenNote(note[lang],lang)})));
   if(boardMode==='cost'&&usageNotes.has(recordedUsageNote))
    referenceNotes.push({...recordedUsageNote,text:t(recordedUsageNote.label)});
   for(const note of usageNotes)if(note?.model_id)referenceNotes.push({...note,text:note[lang]});
  }
  let notes=document.getElementById('cost-reference-notes');
  if(referenceNotes.length||compactCosts){
   if(!notes){notes=node('div',null,'panel-foot');notes.id='cost-reference-notes';notesBody.prepend(notes)}
   notes.replaceChildren(...referenceNotes.map(value=>{
    const note=node('p',value.marker?value.marker+' '+value.text:value.text);
    if(value.id)note.id=value.id;
    if(value.model_id)note.dataset.costNote=value.model_id;
    if(compactCosts)note.style.margin='2px 0';
    return note;
   }));
  }else if(notes)notes.remove();
  if(!grouped)board.setAttribute('aria-label',t('title'));
  renderBoard();renderPlot();
 }
 document.querySelectorAll('[data-cost-axis],[data-cost-score]').forEach(b=>b.addEventListener('click',()=>{const u=new URL(location.href);if(b.dataset.costAxis)u.searchParams.set('cost-axis',b.dataset.costAxis);else u.searchParams.set('cost-score',b.dataset.costScore);history.replaceState(null,'',u);render()}));
 scopeGroup?.addEventListener('click',event=>{
  const button=event.target.closest('[data-cost-resource]');if(!button)return;
  const url=new URL(location.href);url.searchParams.set('cost-resource',button.dataset.costResource);
  history.replaceState(null,'',url);render();
 });
 document.getElementById('cost-clear-selection').addEventListener('click',()=>{clearSelection();document.querySelector('[data-cost-score="'+mode+'"]').focus({preventScroll:true})});
 document.getElementById('cost-frontier').addEventListener('keydown',event=>{if(event.key==='Escape'){event.preventDefault();clearSelection();document.getElementById('cost-tooltip').hidden=true}});
 let resizeFrame=0,lastWidth=plot.getBoundingClientRect().width;
 const observer=new ResizeObserver(()=>{const width=plot.getBoundingClientRect().width;if(Math.abs(width-lastWidth)<1)return;lastWidth=width;cancelAnimationFrame(resizeFrame);resizeFrame=requestAnimationFrame(renderPlot)});observer.observe(plot);
 document.fonts.ready.then(()=>renderPlot());
 if(retries)window.addEventListener(retries.event,render);
 window.addEventListener('mg:updated',render);window.addEventListener('popstate',render);render();
})();
