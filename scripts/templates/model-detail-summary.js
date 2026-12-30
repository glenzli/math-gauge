/* Render the selected edition's model summary. */
(() => {
 const {d,state,node,f,start,href,table}=MG;
 const detail=d.model_detail;
 const main=document.querySelector('main');
 if(!detail||!main)return;
 const retest=d.benchmark_version==='1.4.1';
 main.classList.add('model-detail-main');
 if(retest)main.classList.add('retest-model-detail');
 const t=(zh,en)=>state.lang==='en'?en:zh;
 const routeStyle=window.MGMathematicalStyle;
 const routeText=labels=>t(...labels);
 const locale=labels=>labels[state.lang==='en'?'en':'zh'];
 const usageNote=text=>globalThis.MathGaugeTokenFormat.formatTokenNote(text,state.lang);
 const modes=['strict','partial','capability'];
 const labels=['SMC','RMC','MC'];
 const category={
  written:['书面证明','Written proofs'],
  lean:['Lean','Lean'],
  research:['辅助研究','Supporting research'],
  independent_open_research:['独立开放研究','Independent open research'],
  open_problems:['开放证明','Open proofs'],
 };
 const label=id=>t(...category[id]);
 const values=score=>score.value==null?'—':f(score.value);
 function modelName(tag,model,cls){
  const name=node(tag,model.snapshot?(model.short_label||model.label):model.label,cls);
  if(!model.snapshot)return name;
  const snapshot=node('span',model.snapshot,'model-snapshot');
  const effort=model.full_label?.match(/\(([a-z]+)\)$/i)?.[1].toLowerCase();
  if(!effort){name.append(' ',snapshot);return name;}
  const tags=node('span',null,'model-snapshot-stack');
  tags.append(node('span',effort,'model-effort'),' ',snapshot);
  name.append('\u00a0',tags);
  return name;
 }
 function panel(id,title){
  const section=node('section',null,'panel');
  section.id=id;
  section.setAttribute('aria-labelledby',id+'-title');
  const head=node('div',null,'panel-head'),h=node('h2',title);
  h.id=id+'-title';head.append(h);section.append(head);
  return section;
 }
 function metric(title,value,interval){
  const item=node('div',null,'metric');
  item.append(node('div',title,'stat-name'),node('div',value,'stat-value mono'));
  if(interval)item.append(node('div',interval,'panel-desc'));
  return item;
 }
 function tableIn(section,id,headers,rows){
  const wrap=node('div',null,'table-wrap'),surface=node('table',null,'compact');
  wrap.tabIndex=0;wrap.append(surface);section.append(wrap);
  surface.id=id;surface.setAttribute('aria-labelledby',section.closest('.panel').id+'-title');
  table(id,headers,rows);
 }
 function attemptNotes(){
  const a=detail.attempts;
  const notes=[];
  const baseline=d.benchmark_version==='1.4.0'||retest;
  const first=baseline?t('基础版首答','Baseline first answers'):t('基础题首答','Original first answers');
  if(a.base_retries!=null){
   const attributed=a.base_reported?t('（据运行者记录）',' (operator record)'):'';
   notes.push(first+t('重试 ',' retries ')+a.base_retries+t(' 次','')+attributed);
  }else if(a.base_affected_tasks!=null){
   notes.push(first+t('有重试记录 ',' tasks with recorded retries ')+a.base_affected_tasks+t(' 题',''));
  }
  if(a.base_system_exclusions)notes.push(t('基础题系统故障排除 ','Original-task system exclusions ')+
   a.base_system_exclusions+t(' 次',''));
  for(const [key,title] of [['written',t('替换证明','Replacement proofs')],['open',t('开放证明','Open proofs')]]){
   const row=a[key];
   if(row?.covered)
    notes.push(title+t('重试 ',' retries ')+row.retries+t(' 次','')+
     (row.covered===row.planned?'':t('（有记录 ',' (records for ')+row.covered+'/'+row.planned+t(' 题）',' tasks)')));
  }
  return notes;
 }

 function showResources(section){
  const grid=node('dl',null,'detail-resource-grid');
  function add(title,value,note){
   const cell=node('div',null,'detail-resource');
   const content=node('dd');
   content.append(node('span',value,'detail-resource-value stat-value'));
   if(note)content.append(node('span',note,'detail-resource-note'));
   cell.append(node('dt',title),content);grid.append(cell);
  }
  const timeLabels={
   total:['全部均时','All-task mean'],directed:['定向任务均时','Directed-task mean'],
   open:['开放任务均时','Open-task mean'],shared:['共同样本均时','Shared-task mean'],
   formal:['整章形式化','Full-chapter formalization'],
  };
  for(const row of detail.timing){
   if(row.seconds!=null)add(t(...timeLabels[row.scope]),(row.complete===false?'≈ ':'')+(row.seconds/60).toFixed(1)+t(' 分钟',' min'));
  }
  if(retest&&detail.retest_timing){
   const row=detail.retest_timing;
   add(t('补测题累计有效作答','Cumulative time on retested tasks'),
    (row.combined_effective_seconds/60).toFixed(1)+t(' 分钟',' min'),
    t('本轮新增 ','Added in this retest ')+(row.selected_seconds/60).toFixed(1)+t(' 分钟',' min'));
  }
  const cost=detail.cost;
  const recorded=cost?.display_recorded_total===true&&(cost.usd??cost.known_usd)!=null;
  if(cost){
   const note=cost.free?t('按 OpenAI 当前规则免费','Free under current OpenAI rules'):
    cost.coverage?(cost.coverage_basis==='retained_ledger'?t('留档回执 ','Retained receipts '):t('用量覆盖 ','Usage coverage '))+
     cost.coverage.complete+'/'+cost.coverage.planned:null;
   const amount=cost.free?'$0':recorded?'$'+f(cost.usd??cost.known_usd)+'*':
    cost.status==='estimated'&&cost.usd!=null?'≈ $'+f(cost.usd):
    cost.status==='partial'&&(cost.usd??cost.known_usd)!=null?'≥ $'+f(cost.usd??cost.known_usd):
    cost.usd!=null?'$'+f(cost.usd):cost.known_usd!=null?'≥ $'+f(cost.known_usd):'—';
   add(t('API 参考总成本','Total API-equivalent cost'),amount,note);
  }
  const total=detail.timing.find(row=>row.scope==='total');
  const banner=node('div',null,'detail-resource-summary');
  if(grid.children.length)banner.append(grid);
  if(retest&&cost?.note)banner.append(node('p',(recorded?'* ':'')+usageNote(locale(cost.note)),'detail-resource-caption panel-desc'));
  if(total&&total.seconds==null){
   const note=node('p',null,'detail-time-note panel-desc');
   note.append(t('计时样本 ','Timing samples ')+total.timed+'/'+total.planned+t(' 项',''));
   const link=node('a',t('耗时参考 →','Timing reference →'));
   link.href=href('../../index.html#answer-times');note.append(link);banner.append(note);
  }
  if(banner.children.length)section.append(banner);
 }

 function showRuntime(section){
  showResources(section);
  const table=node('dl',null,'detail-runtime-list');
  const entry=(title,value)=>table.append(node('dt',title),node('dd',value));
  entry('Harness',detail.harness);

  const setup=detail.harness_setup??{},env=setup.version?[setup.version]:[],policies=setup.policies??{};
  if(policies.local_tools_allowed===true)env.push(t('允许本地工具','Local tools allowed'));
  if(policies.tool_network_access===false)env.push(t('工具禁网','Network disabled for tools'));
  if(policies.search_allowed===false)env.push(t('禁止搜索','Search disabled'));
  if(env.length)entry(setup.inherited?t('基础题环境','Baseline setup'):t('运行环境','Run setup'),env.join(' · '));

  const attempts=attemptNotes();
  entry(t('重试与排除','Retries and exclusions'),attempts.join(' · ')||t('次数未确认','Counts unavailable'));
  if(detail.attempts.continuation){
   const {reviewed,selected}=detail.attempts.continuation;
   entry(t('中性续答','Neutral continuations'),t('已结算 ','Settled ')+reviewed+'/'+selected+t(' 题',' tasks'));
  }

  for(const note of detail.notes)entry(t('运行备注','Run note'),retest?usageNote(locale(note)):locale(note));
  section.append(table);
 }

 function showStyle(section){
  const style=detail.style;
  const scope={
   combined:['十道共同证明与三轮独立研究','Ten shared proofs and the three-round independent study'],
   proof:['十道共同证明','Ten shared proofs'],
   orientation:['三轮独立研究','Three-round independent study'],
  };
  const body=node('div',null,'detail-style-body');
  const legend=node('p',t(...scope[style.scope]),'panel-desc');
  if(style.proof_sample){
   const {observed,planned}=style.proof_sample;
   legend.textContent+=t(' · 终稿已评 '+observed+'/'+planned,' · '+observed+'/'+planned+' finals reviewed');
   if(observed<planned)legend.textContent+=t(' · '+(planned-observed)+' 题缺卷计 0',
    ' · '+(planned-observed)+' non-submissions contribute zero');
  }
  if(style.research_sample?.observed===0){
   legend.textContent+=t(' · 独立研究未交卷，探索取向各轴记 0',
    ' · No independent study submission. Each exploration orientation is scored 0.');
  }
  const scale=node('div',null,'detail-style-scale');
  const ticks=node('div',null,'detail-style-ticks');
  const points=4;
  for(let i=0;i<=points;i++){
   const tick=node('span',String(style.maximum*i/points));
   tick.style.left=i/points*100+'%';ticks.append(tick);
  }
  scale.append(ticks);scale.setAttribute('aria-hidden','true');
  const axes=node('dl',null,'detail-style-axes');
  axes.setAttribute('aria-label',t('刻度 0 至 '+style.maximum,'Scale from 0 to '+style.maximum));
  for(const axis of style.axes){
   const row=node('div',null,'detail-style-axis');
   const title=node('dt',locale(axis.label));
   const readout=axis.value==null?t('未定','Undetermined'):String(Math.round(axis.value));
   const value=node('dd',null,'detail-style-reading');
   const track=node('span',null,'detail-style-track');
   track.setAttribute('aria-hidden','true');
   if(axis.value!=null){
    const marker=node('span',null,'detail-style-marker');
    track.style.setProperty('--position',axis.value/style.maximum*100+'%');
    track.classList.add('has-reading');track.append(marker);
   }
   value.append(track,node('span',readout,axis.value==null?'detail-unknown':'mono'));row.append(title,value);
   axes.append(row);
  }
  body.append(legend,scale,axes);
  const expression=style.expression;
  if(expression){
   const observed=Object.values(expression).reduce((sum,value)=>sum+value,0);
   const line=node('div',null,'detail-style-expression');
   const strip=node('div',null,'detail-style-expression-bar'),counts=node('ul',null,'detail-style-expression-counts');
   strip.setAttribute('aria-hidden','true');
   for(const [key,label] of [
    ['focused',t('表述集中','Focused')],
    ['local_repetition',t('局部重复','Local repetition')],
    ['obscuring_repetition',t('重复妨碍查阅','Obscuring repetition')],
   ]){
    const count=expression[key];
    if(!count)continue;
    const segment=node('span');segment.dataset.kind=key;segment.style.flexGrow=count;strip.append(segment);
    const legend=node('li',label+' '+count+'/'+observed);legend.dataset.kind=key;counts.append(legend);
   }
   const detail=node('div');detail.append(strip,counts);
   line.append(node('h3',t('证明表达','Proof exposition')),detail);body.append(line);
  }
  section.append(body);
 }

 function routeBands(routes){
  const list=node('dl',null,'detail-route-bands');
  const fixed=routes[0]?.fixed_sample===true;
  const groups=new Map();
  let unrated=0;
  for(const peer of routes){
   const evidence=peer.coverage;
   const coverage=fixed&&routeStyle?routeStyle.routeCoverageLevel(evidence,
    {tasks:evidence?.total_tasks,goals:evidence?.total_goals}):null;
   if(coverage==='insufficient'){unrated++;continue}
   const level=peer.similarity??peer.observed_similarity??null,observed=peer.observed_similarity!=null;
   const key=String(level)+(observed?'*':'');
   if(!groups.has(key))groups.set(key,{level,observed,peers:[]});
   groups.get(key).peers.push({peer,coverage});
  }
  for(const {level,observed,peers} of groups.values()){
   const row=node('div',null,'detail-route-band');
   const color=fixed&&routeStyle?routeStyle.similarityTone(level==null?null:100-level):peers[0].peer.tone;
   const text=level==null?t('无估计','No estimate'):fixed?String(level/10):'≈'+level+(observed?'*':'');
   const badge=node('dt',text,'detail-route-tone mono');
   badge.style.backgroundColor=color.background;badge.style.color=color.color;
   const labels=node('dd',null,'mp-presets detail-route-peers');
   for(const {peer,coverage:coverageLevel} of peers){
    const name=modelName('a',peer,'mp-preset detail-peer-link');
    if(coverageLevel)routeStyle.markRouteCoverage(name,coverageLevel);
    const coverage=peer.coverage??peer.observed_coverage;
    if(coverage){
     const {tasks,goals,total_tasks,total_goals}=coverage;
     if(observed)name.append(t(' · '+tasks+'/'+total_tasks+' 题',' · '+tasks+'/'+total_tasks+' tasks'));
     name.title=t(tasks+'/'+total_tasks+' 题 · '+goals+'/'+total_goals+' 个共同目标',
      tasks+'/'+total_tasks+' tasks · '+goals+'/'+total_goals+' shared goals');
    }
    name.href=href('../'+peer.id+'/index.html');labels.append(name);
   }
   row.append(badge,labels);list.append(row);
  }
  if(unrated){
   const content=document.createDocumentFragment();
   if(groups.size)content.append(list);
   content.append(node('p',routeStyle.unratedRoutesNote(unrated,routeText),'mp-coverage-note detail-route-scope'));
   return content;
  }
  return list;
 }

 function showRoutes(section){
  const intro=node('p',null,'mp-coverage-note detail-route-intro');
  const heatmap=node('a',t('查看热图 →','View heatmap →'),'detail-route-link');
  const target=new URL(href('../../index.html#mathematical-profile'));
  target.searchParams.set('profile-project','route-differences');
  heatmap.href=target.href;
  const fixed=detail.routes?.[0]?.fixed_sample===true;
  intro.append(fixed?t('相似度用 0–10 整数表示，按预定题量计算。缺少可比较路线的目标贡献为 0。色阶越深，路线越相近。',
   'Similarity uses whole numbers from 0 to 10 and the full planned sample. Goals without comparable routes contribute zero. Darker colours indicate closer routes.'):
   t('色阶越深，路线越相近。* 标记共同样本估计。','Darker colours indicate closer routes. * marks estimates on shared observations.'));
  const group=(title,rows)=>section.append(node('h3',title,'detail-inset detail-route-group-title'),routeBands(rows));
  section.children[0].append(heatmap);
  section.append(intro);
  if(fixed&&routeStyle){
   const legend=routeStyle.routeCoverageLegend(routeText,node);
   legend.classList.add('detail-route-scope');
   section.append(legend);
  }
  if(detail.overall_routes?.length){
   const controls=node('div',null,'segmented detail-route-switch');
   controls.setAttribute('role','group');
   controls.setAttribute('aria-label',t('相似度样本','Similarity sample'));
   const rows=node('div',null,'detail-route-selection');
   const choices=[
    [t('总览','Overview'),detail.overall_routes],
    [t('共同证明','Common proofs'),detail.routes],
    [t('辅助研究','Supporting research'),detail.supporting_routes],
   ];
   const proofCount=detail.routes[0].coverage.total_tasks;
   const researchCount=detail.supporting_routes[0].coverage.total_tasks;
   const description=node('p',null,'mp-coverage-note detail-route-scope');
   const buttons=choices.map(([label])=>node('button',label));
   function select(index){
    buttons.forEach((button,i)=>button.setAttribute('aria-pressed',String(i===index)));
    const [label,peers]=choices[index];
    rows.setAttribute('aria-label',label);
    description.hidden=index!==0;
    rows.replaceChildren(description,routeBands(peers));
   }
   description.textContent=t(`合并 ${proofCount} 道共同证明与 ${researchCount} 道辅助研究，每题等权。`,
    `Combines ${proofCount} common proofs and ${researchCount} supporting research tasks with equal task weights.`);
   buttons.forEach((button,index)=>{
    button.type='button';button.addEventListener('click',()=>select(index));controls.append(button);
   });
   section.append(controls,rows);select(0);
   return;
  }
  group(t('共同证明','Common proofs'),detail.routes);
  if(detail.supporting_routes?.length){
   group(t('辅助研究','Supporting research'),detail.supporting_routes);
  }
 }

 function showUnsubmitted(section){
  if(!detail.unsubmitted_reasons?.length)return;
  const block=node('div',null,'detail-inset detail-missing');
  const list=node('ul',null,'detail-missing-list');
  list.setAttribute('role','list');
  for(const row of detail.unsubmitted_reasons){
   const item=node('li',null,'detail-missing-row');
   const ids=node('span',row.case_ids?.length?null:locale(row.label),'detail-missing-ids');
   if(row.case_ids?.length)ids.append(...row.case_ids.map(caseId=>node('code',caseId)));
   item.append(ids,node('span',locale(row.reason),'detail-missing-reason'));
   list.append(item);
  }
  block.append(node('h3',t('未交卷原因','Reasons for missing submissions'),'detail-missing-title'),list);
  section.append(block);
 }

 function showDelivery(section){
  const first=detail.first_submission;
  if(retest){
   const overall=detail.deliveries;
   const summary=node('div',null,'detail-delivery-summary');
   summary.append(metric(t('主动交卷','Normal finals'),String(overall.normal)),
    metric(t('催收交卷','Collected finals'),String(overall.collected??0)),
    metric(t('总卷数','Required deliveries'),String(overall.planned)));
   if(first){
    const interval=first.unknown?'–'+(first.successful+first.unknown):'';
    const result=first.successful+interval+' / '+first.planned;
    const formatter=new Intl.NumberFormat(state.lang==='en'?'en':'zh-CN',{style:'percent'});
    const rate=first.exact==null?formatter.format(first.lower/100)+'–'+formatter.format(first.upper/100):
     formatter.format(first.exact/100);
    summary.append(metric(t('一次交卷成功率','First-attempt submission rate'),rate,result));
   }
   section.append(summary);
   if(overall.legacy_cutoff_content){
    const count=overall.legacy_cutoff_content;
    section.append(node('p',t(
     `历史版另有 ${count} 份强收截止稿，沿用原版评分规则。`,
     `The historical edition also retained ${count} cutoff submissions under its original scoring rules.`),
     'detail-delivery-note panel-desc'));
   }
   if(first?.timing_only_replays){
    const count=first.timing_only_replays;
    section.append(node('p',t(
     `${count} 道原卷均已按时首次交卷。后续重跑用于补齐计时，一次交卷率按原卷计算。`,
     `All ${count} original answers were first-attempt submissions within budget. The later runs recovered timing, so this rate uses the original submissions.`),
     'detail-delivery-note panel-desc'));
   }
  }
  const grid=node('div',null,'detail-delivery-grid');
  for(const [row,label] of [
   [detail.delivery_groups.public,t('公开题','Public tasks')],
   [detail.delivery_groups.private,t('私有题','Private tasks')],
  ]){
   const group=node('div',null,'detail-delivery-group'),title=node('div',null,'detail-delivery-title');
   const count=node('span',retest?t('主动／催收／总卷数 ','Normal / Collected / Total '):
    t('正常交卷 ','Normal finals '),'detail-delivery-count');
   const collected=row.collected??0;
   const tally=retest?[row.normal,collected,row.planned]:[row.normal,row.planned];
   count.append(node('span',tally.join(' / '),'mono'));
   title.append(node('h3',label),count);
   const track=node('div',null,'detail-delivery-track');track.setAttribute('aria-hidden','true');
   const missing=row.nonnormal-collected;
   const parts=retest?{normal:row.normal,collected,nonnormal:missing,unknown:row.unknown}:
    {normal:row.normal,nonnormal:row.nonnormal,unknown:row.unknown};
   for(const [key,value] of Object.entries(parts)){
    if(!value)continue;
    const segment=node('span');segment.dataset.kind=key;segment.style.flexGrow=value;
    track.append(segment);
   }
   const counts=[t('已结算 ','Settled ')+row.reviewed+'/'+row.tasks+t(' 题',' tasks')];
   if(missing)counts.push(retest?t('未交卷 ','No final ')+missing:t('未正常交卷 ','No normal final ')+row.nonnormal);
   if(row.unknown)counts.push(t('未测或未定 ','Unknown or untested ')+row.unknown);
   group.append(title,track,node('p',counts.join(' · '),'panel-desc'));grid.append(group);
  }
  section.append(grid);
 }

 function show(){
  const linkedDelivery=!main.dataset.detailLanguage&&window.location?.hash==='#model-delivery';
  main.setAttribute('data-original','');
  main.dataset.detailLanguage=state.lang;
  main.style.setProperty('--detail-chart-color',detail.profile?.color || 'var(--ink)');
  const crumb=node('div',null,'breadcrumbs'),rank=node('a',t('排行榜','Rankings'));
  rank.href=href('../../index.html#leaderboard');crumb.append(rank);
  const intro=node('div',null,'intro'), heading=node('div');
  const edition=node('div','MATH GAUGE · v'+d.benchmark_version,'eyebrow');
  const name=modelName('h1',detail);
  heading.append(edition,name);intro.append(heading);

  const score=panel('detail-edition-scores',t('当前成绩','Edition scores'));
  const metrics=node('div',null,'detail-score-metrics');
  modes.forEach((mode,i)=>{
   const value=detail.scores[mode];
   const range=value.settled?null:t('完整分区间 ','Full-score range ')+f(value.lower)+'–'+f(value.upper);
   metrics.append(metric(labels[i]+' / 100',values(value),range));
  });
  score.append(metrics);

  const breakdown=panel('detail-category-scores',t('分类贡献','Category contributions'));
  const delivery=panel('model-delivery',t('交付情况','Deliveries'));
  const profile=detail.profile?panel('detail-profile',t('数学画像','Mathematical profile')):null;
  if(profile)profile.classList.add('mathematical-profile');
  const style=detail.style?panel('detail-style',d.benchmark_version==='1.3.0'?t('探索取向','Exploration orientation'):t('数学风格','Mathematical style')):null;
  const routes=detail.routes.length?panel('detail-routes',t('路线相似度','Route similarity')):null;
  const runtime=panel('detail-runtime',t('运行与重试','Run details and retries'));
  main.replaceChildren(crumb,intro,score,breakdown,...[profile,style,routes,delivery,runtime].filter(Boolean));
  const categoryCell=value=>{
   const box=node('span',values(value));
   if(!value.settled&&value.value!=null){
    box.title=t('完整分区间 ','Full-score range ')+f(value.lower)+'–'+f(value.upper);
    box.textContent+=t('（已确认）',' (confirmed)');
   }
   return box;
  };
  tableIn(breakdown,'detail-category-table',[t('类别','Category'),t('满分','Points'),...labels],
   detail.categories.map(row=>[label(row.id),String(row.weight),...modes.map(mode=>categoryCell(row.scores[mode]))]));

  const latest=d.benchmark_version==='1.3.0'||d.benchmark_version==='1.4.0'||retest;
  const method=node('a',t('评分规则 →','Scoring rules →'));
  method.href=href(latest?'../../index.html#assessment-guide':'../../method.html#review-process');
  const rule=node('p',null,'panel-foot');rule.append(method);breakdown.append(rule);
  if(profile)window.MGDetailProfile(profile,detail.profile);
  if(style)showStyle(style);
  if(routes)showRoutes(routes);

  showDelivery(delivery);
  showUnsubmitted(delivery);
  const groups=detail.delivery_groups;
  let scope=t('公开题含三轮 Lean 自查。','Public deliveries include three Lean self-check rounds.');
  if(latest)scope+=t(' 私有题的独立开放研究按三轮交付、一道题结算。',' Independent open research counts as three private deliveries and one settled task.');
  const overall=detail.deliveries;
  if(groups.public.normal+groups.private.normal<overall.normal)
   scope+=t(' 全卷已确认正常交卷 ',' Confirmed normal across the benchmark ')+overall.normal+'/'+overall.planned+
    t('，部分交付缺少分组记录。',', with some deliveries missing a public/private breakdown.');
  delivery.append(node('p',scope,'panel-foot'));
  showRuntime(runtime);
  if(linkedDelivery)window.requestAnimationFrame(()=>delivery.scrollIntoView({block:'start'}));
 }
 start(show);
 window.addEventListener('mg:updated',()=>{if(main.dataset.detailLanguage!==state.lang)show()});
})();
