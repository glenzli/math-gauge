/* Aggregate and anonymized style comparisons in the existing 1.4 mathematical profile. */
(function(root,factory){
 const api=factory();
 if(typeof module==='object'&&module.exports)module.exports=api;
 if(root&&root.document)root.MGMathematicalStyle=api;
})(typeof window==='object'?window:null,()=>{
 'use strict';

 const label=['数学风格','Mathematical style'];
 const description=['探索、解题路线与表达','Exploration, solution routes and exposition'];
 const overviewEntry=['查看数学风格 →','View mathematical style →'];
 const cohorts={reference_proof:['有参考解的证明','Proofs with references'],open_proof:['开放证明','Open proofs']};
 const directions={
  horizontal_expansion:['横向拓展','Horizontal expansion'],
  vertical_deepening:['纵向深挖','Vertical deepening'],
  structural_reframing:['结构重构','Structural reframing'],
  boundary_probing:['边界探查','Boundary probing'],
  experimental_exploration:['实验探索','Experimental exploration']
 };
 const actionAxes={
  horizontal_expansion:[['横向拓展','Horizontal expansion'],['实际推进相邻问题、对象或情境。','Substantive work on a neighboring question, object, or setting.']],
  vertical_deepening:[['机制深挖','Mechanism deepening'],['沿同一问题深入追查关键引理、依赖或瓶颈。','Tracing key lemmas, dependencies, or bottlenecks within the same question.']],
  structural_reframing:[['结构转换','Structural reframing'],['改换表示、对象或不变量，并实际检验它们之间的联系。','Changing the representation, object, or invariant and investigating the resulting bridge.']],
  boundary_probing:[['边界试探','Boundary probing'],['实际探索弱条件、锐性、反例或退化情形。','Working through weaker assumptions, sharpness, counterexamples, or degenerate cases.']],
  experimental_exploration:[['实验引路','Exploration by experiment'],['利用实际手工、数值或符号试验结果选择后续路线。','Using results from actual manual, numeric, or symbolic probes to guide the next route.']],
  route_check:[['核查与改路','Checking and revision'],['定向核查记 1，答卷中可见的路线或论证修正记 2。','Targeted checks count as 1, and observable revisions of a route or argument count as 2.']]
 };
 const routeComponents={mechanism:['证明机制','Proof mechanism'],representation:['表示方式','Representation'],organization:['论证组织','Argument structure']};
 const outcomes={both_strict:['均严格完成','Both complete'],model_only:['仅模型完成','Model only'],reference_only:['仅基准完成','Reference only'],
  neither:['均未严格完成','Neither complete'],alternative_proofs:['经核验的异路证明','Verified alternative proofs'],verified_additions:['经核验的增量','Verified additions']};
 const expressionLevels={focused:['表述集中','Focused'],local_repetition:['局部重复','Local repetition'],obscuring_repetition:['重复妨碍查阅','Obscuring repetition']};
 const headers={model:['模型','Model'],cohort:['题组','Task group'],reviewed:['已复核','Reviewed'],paired:['已配对复核','Paired reviews']};
 const missing='—';
 const anchors=['sol-6.2-max','gemini-4-hydrogen-xhigh'];
 const routeMetrics={index:['综合距离','Overall distance'],...routeComponents};
 const depthLevels={setup:['建立问题框架','Setup'],lemma:['引理','Lemma'],closed_subgoal:['闭合子目标','Closed subgoal'],core_resolution:['解决核心','Core resolution']};
 const roles={supporting:['辅助','Supporting'],central:['主线','Central']};
 const statuses={verified:['已核验','Verified'],unresolved:['未闭合','Unresolved'],refuted:['已反驳','Refuted']};
 const facets={
  representation_bridge:{label:['结构桥','Structural bridge'],levels:{absent:['未见','Absent'],reencoding:['重新编码','Re-encoding'],structural_transfer:['结构迁移','Structural transfer']}},
  route_check:{label:['路线核查','Route check'],levels:{absent:['未见','Absent'],targeted_check:['定向核查','Targeted check'],revision:['可见修正','Visible revision']}}
 };
 const plotStates=new WeakMap();

 function modelName(node,tag,model,className){
  const board=globalThis.MG;
  const name=node(tag,board?.compactModelLabel?.(model)??model.label,className);
  board?.appendModelSnapshot?.(name,model);
  return name;
 }

 function prepareDetails(data,labels){
  const value=data.local_mathematical_style_details;
  if(value?.schema!=='math-gauge.mathematical-style-details/v1'||!/^1\.4\.[01]$/.test(value.edition)||
   !Array.isArray(value.anchors)||value.anchors.length!==anchors.length||
   !anchors.every((id,index)=>value.anchors[index]===id&&typeof labels.get(id)==='string'&&labels.get(id))||
   !Array.isArray(value.models))return null;
  const rows=new Map();
  for(const row of value.models){
   if(!labels.has(row?.id)||rows.has(row.id))return null;
   rows.set(row.id,row);
  }
  return {labels:anchors.map(id=>labels.get(id)),rows};
 }

 const pairKey=(a,b)=>a<b?a+'|'+b:b+'|'+a;

 function routeCoverageLevel(pair,sample){
  if(!pair||!Number.isInteger(pair.tasks)||!Number.isInteger(pair.goals)||
   !(sample.tasks>0&&sample.goals>0)||pair.tasks*2<sample.tasks||pair.goals*2<sample.goals)
   return 'insufficient';
  return pair.tasks*4<sample.tasks*3||pair.goals*4<sample.goals*3?'limited':'adequate';
 }

 function prepareMatrix(data,value,sample='proof'){
  const fixedSample=data.benchmark_version==='1.4.1'&&value?.edition==='1.4.1'&&
   value.schema==='math-gauge.mathematical-style-route-matrix/v2';
  const expected={proof:[[10,20],[12,24]],supporting:[[2,4]],overall:[[14,28]]};
  const dimensions=expected[sample].some(([tasks,goals])=>value?.tasks===tasks&&value.goals===goals);
  if((!fixedSample&&(value?.schema!=='math-gauge.mathematical-style-route-matrix/v1'||!/^1\.4\.[01]$/.test(value.edition)))||
   !Array.isArray(value.models)||!value.models.every(id=>typeof id==='string'&&id)||
   !dimensions||!Array.isArray(value.pairs))return null;
  // Leaderboard settlement and route-review coverage can advance independently.
  const cohort=new Set(value.models);
  const settled=data.models.filter(model=>model.ranking_complete===true);
  const models=settled.filter(model=>cohort.has(model.id));
  if(cohort.size!==value.models.length||models.length<2)return null;
  const pairs=new Map();
  for(const row of value.pairs){
   if(!Array.isArray(row?.models)||row.models.length!==2)return null;
   const [left,right]=row.models,key=pairKey(left,right);
   if(left===right||!cohort.has(left)||!cohort.has(right)||pairs.has(key)||
    !Number.isInteger(row.tasks)||row.tasks<0||row.tasks>value.tasks||
    !Number.isInteger(row.goals)||row.goals<row.tasks||row.goals>value.goals)return null;
   const coverage=routeCoverageLevel(row,value);
   const enough=coverage!=='insufficient';
   const scaled=score=>Number.isInteger(score)&&score>=0&&score<=100&&score%10===0;
   if(fixedSample){
    if(!scaled(row.similarity)||(!row.goals&&row.similarity!==0))return null;
    pairs.set(key,{models:row.models,tasks:row.tasks,goals:row.goals,coverage,
     estimate:enough?100-row.similarity:null});
    continue;
   }
   if(enough?!scaled(row.estimate):row.estimate!==null)return null;
   if(row.observed_estimate!==undefined&&(enough||!row.tasks||!scaled(row.observed_estimate)))return null;
   pairs.set(key,row);
  }
  if(pairs.size!==cohort.size*(cohort.size-1)/2)return null;
  const pending=settled.filter(model=>!cohort.has(model.id));
  return {models,pending,pairs,tasks:value.tasks,goals:value.goals,settledCount:settled.length,fixedSample};
 }

 const researchRelationships={
  similar_mainline:['主线相近','Similar main strands'],
  different_routes:['同一问题走不同路线','Different routes on a shared question'],
  different_questions:['各自推进不同问题','Different questions pursued']
 };
 function prepareResearchRoutes(data,matrix){
  const source=data.local_mathematical_style_research_routes;
  if(!['math-gauge.research-route-summary/v1','math-gauge.research-route-comparison/v1'].includes(source?.schema)||
   !/^1\.4\.[01]$/.test(source.edition)||source.study_trajectories!==1||source.human_review!=='pending'||
   !Array.isArray(source.pairs))return null;
  const unavailable=source.unavailable_models??[];
  if(!Array.isArray(unavailable)||new Set(unavailable).size!==unavailable.length||
   unavailable.some(id=>!matrix.models.some(model=>model.id===id)))return null;
  const eligible=matrix.models.length-unavailable.length;
  if(source.pairs.length!==eligible*(eligible-1)/2)return null;

  const pairs=new Map();
  for(const row of source.pairs){
   if(!Array.isArray(row?.models)||row.models.length!==2||row.models.some(id=>unavailable.includes(id))||
    !Object.hasOwn(researchRelationships,row.relationship))return null;
   const key=pairKey(...row.models);
   if(!matrix.pairs.has(key)||pairs.has(key))return null;
   pairs.set(key,row.relationship);
  }
  return {pairs};
 }

 function prepareActionRoles(data,labels){
  const value=data.local_mathematical_style_actions,axes=Object.keys(actionAxes);
  if(value?.schema!=='math-gauge.mathematical-style-actions/v1'||!/^1\.4\.[01]$/.test(value.edition)||
   value.axis_order?.join('|')!==axes.join('|')||value.planned!==10||
   !Object.keys(cohorts).every(cohort=>value.cohorts?.[cohort]===5)||!Array.isArray(value.models))return null;
  const rows=new Map();
  const counts=(record,keys)=>keys.every(key=>Number.isInteger(record?.[key])&&record[key]>=0);
  for(const row of value.models){
   if(!labels.has(row?.id)||rows.has(row.id))return null;
   for(const axis of axes){
    const metric=row.axes?.[axis];
    if(!counts(metric,['main','support','absent','unresolved','refuted'])||
     metric.main+metric.support+metric.absent!==value.planned||
     metric.unresolved+metric.refuted>metric.main+metric.support||
     !Number.isInteger(metric.value)||metric.value<0||metric.value>100)return null;
   }
   const levels=Object.keys(expressionLevels);
   const observed=row.observed??value.planned;
   if(!Number.isInteger(observed)||observed<0||observed>value.planned||
    (observed!==value.planned&&data.benchmark_version!=='1.4.1')||
    !counts(row.expression,levels)||levels.reduce((sum,level)=>sum+row.expression[level],0)!==observed)return null;
   rows.set(row.id,row);
  }
  return rows.size?{planned:value.planned,cohorts:value.cohorts,rows}:null;
 }

 function prepareCombinedRoles(data,labels,actions){
  const source=data.local_mathematical_style_combined,axes=Object.keys(directions);
  if(!actions||source?.schema!=='math-gauge.mathematical-style-combined/v1'||!/^1\.4\.[01]$/.test(source.edition)||
   source.axis_order?.join('|')!==axes.join('|')||source.proof_tasks!==actions.planned||
   source.research_trajectories!==1||!Array.isArray(source.models))return null;
  const rows=new Map();
  for(const row of source.models){
   if(!labels.has(row?.id)||rows.has(row.id))return null;
   for(const axis of axes){
    const metric=row.axes?.[axis];
    if(!metric)return null;
    const {value,research_grade:grade,research_role:role}=metric;
    if(grade===null?role!==null:!Number.isInteger(grade)||grade<0||grade>4||
      !Number.isInteger(role)||role<0||role>2)return null;
    if(grade!==null&&actions.rows.has(row.id)?
      !Number.isFinite(value)||value<0||value>100:value!==null)return null;
   }
   rows.set(row.id,row);
  }
  return rows.size?{rows}:null;
 }

 function prepareRouteMatrix(data){
  if(!/^1\.4\.[01]$/.test(data?.benchmark_version)||!Array.isArray(data.models))return null;
  const matrix=prepareMatrix(data,data.local_mathematical_style_route_matrix);
  if(!matrix)return null;
  matrix.research=prepareResearchRoutes(data,matrix);
  matrix.supporting=prepareMatrix(data,data.local_supporting_research_route_matrix,'supporting');
  matrix.overall=prepareMatrix(data,data.local_overall_route_matrix,'overall');
  if(matrix.overall)matrix.overall.research=matrix.research;
  return matrix;
 }

 function prepare(data){
  const value=data?.local_mathematical_style;
  if(!/^1\.4\.[01]$/.test(data?.benchmark_version)||!/^1\.4\.[01]$/.test(value?.edition)||value.schema!=='math-gauge.mathematical-style/v1'||
   !Object.keys(cohorts).every(id=>value.cohorts?.[id]===5)||!Array.isArray(value.models)||!Array.isArray(data.models))return null;
  const labels=new Map(data.models.map(model=>[model.id,model.label]));
  const reference=labels.get(value.reference_model_id);
  if(typeof reference!=='string'||!reference)return null;
  const rows=new Map();
  for(const row of value.models){
   if(!labels.has(row?.id)||rows.has(row.id))return null;
   rows.set(row.id,row);
  }
  const details=prepareDetails(data,labels);
  const matrix=prepareRouteMatrix(data);
  const actions=prepareActionRoles(data,labels);
  const combined=prepareCombinedRoles(data,labels,actions);
  return {reference,referenceId:value.reference_model_id,rows,cohorts:value.cohorts,details,matrix,actions,combined};
 }

 function covered(row,planned){
  const seen=row?.reviewed;
  return row?.planned===planned&&Number.isInteger(seen)&&seen>=0&&seen<=planned?seen:0;
 }

 function count(value,reviewed){
  return reviewed>0&&Number.isInteger(value)&&value>=0&&value<=reviewed?String(value):missing;
 }

 function direction(value,reviewed){
  const counts=['observed','central','verified'].map(key=>count(value?.[key],reviewed));
  return counts.includes(missing)?missing:counts.join(' / ');
 }

 function interval(value,reviewed,format){
  const {lower,upper,exact}=value||{};
  if(!reviewed||!Number.isFinite(lower)||!Number.isFinite(upper)||lower<0||upper>100||lower>upper)return missing;
  if(exact===null)return format(lower)+'–'+format(upper);
  return exact===lower&&exact===upper?format(exact):missing;
 }

 function routeReading(route,metric,planned){
  const unknown={coverage:null,distance:null};
  if(route?.planned!==planned||!Number.isInteger(route.reviewed)||route.reviewed<0||route.reviewed>planned||
   !Number.isInteger(route.goals_planned)||route.goals_planned<planned||!Number.isInteger(route.goals_compared)||
   route.goals_compared<route.reviewed||route.goals_compared>route.goals_planned||
   (route.goals_compared>0)!==(route.reviewed>0))return unknown;
  const coverage={reviewed:route.reviewed,planned,compared:route.goals_compared,goals:route.goals_planned};
  const candidate=metric==='index'?route.index:route.components?.[metric];
  const valid=interval(candidate,coverage.compared,String)!==missing&&
   !(candidate.exact===null&&candidate.lower===candidate.upper);
  const distance=valid?candidate:null;
  return {coverage,distance};
 }

 function prepareTask(task){
  if(!Object.hasOwn(cohorts,task?.cohort)||!Number.isInteger(task.slot)||task.slot<1||task.slot>5||
   !Object.hasOwn(depthLevels,task.depth)||!Object.hasOwn(expressionLevels,task.expression)||
   !Number.isInteger(task.breadth)||task.breadth<0)return null;
  return task;
 }

 function renderDetails(doc,ready,models,t,format,node,state){
  const svgNS='http://www.w3.org/2000/svg';
  const svg=(tag,attributes)=>{
   const item=doc.createElementNS(svgNS,tag);
   for(const [key,value] of Object.entries(attributes))item.setAttribute(key,value);
   return item;
  };
  const svgText=(tag,content,attributes={})=>{const item=svg(tag,attributes);item.textContent=content;return item};
  const layout=(item,styles)=>Object.assign(item.style,styles);
  const compareTitle=t(['同题路线距离','Same-task route distance']);
  const comparison=node('section',undefined,'mp-values');
  comparison.setAttribute('aria-label',compareTitle);
  const heading=node('h3',compareTitle);
  layout(heading,{fontSize:'13px',margin:'10px 0 8px'});
  const controls=node('div',undefined,'mp-toolbar');
  function select(title,options,value,onChange){
   const label=node('label',title,'mp-rank-axis-label'),input=node('select');
   layout(label,{margin:'0'});
   for(const [id,text] of options){const option=node('option',text);option.value=id;input.append(option)}
   input.value=value;
   input.addEventListener('change',()=>onChange(input.value));
   label.append(input);
   return label;
  }
  const plot=node('div');
  const details=node('details',undefined,'mp-values');
  details.open=state.detailsOpen;
  details.addEventListener('toggle',()=>{state.detailsOpen=details.open});
  const detailContent=node('div');
  details.append(node('summary',t(['匿名题级明细','Anonymized task details'])),
   node('p',t(['结构桥记录表示转换及其数学作用。可见修正记录答卷中实际发生的路线修订。',
    'A structural bridge records a change of representation and its mathematical role. A visible revision records an actual change of route in the answer.']),'mp-coverage-note'),detailContent);

  controls.append(select(t(headers.cohort),Object.entries(cohorts).map(([id,label])=>[id,t(label)]),state.cohort,value=>{
   state.cohort=value;renderPlot();renderTasks();
  }),select(t(['距离维度','Distance measure']),Object.entries(routeMetrics).map(([id,label])=>[id,t(label)]),
   state.metric,value=>{state.metric=value;renderPlot()}));
  comparison.append(heading,controls,node('p',t([
   '同题同目标对照。综合距离按机制 50%、表示 30%、组织 20% 合成。点表示数值已定，线段或方框表示可能范围。',
   'Routes are aligned by task and goal. The overall distance weighs mechanism 50%, representation 30% and structure 20%. Points show exact values. Whiskers and rectangles show possible ranges.'
  ]),'mp-coverage-note'),plot);

  function glyph(parent,marker,x,y,color){
   const r=4,shape={stroke:color,fill:'white',class:'mp-marker','stroke-width':1.6};
   if(marker==='square')parent.append(svg('rect',{...shape,x:x-r,y:y-r,width:2*r,height:2*r}));
   else if(marker==='triangle')parent.append(svg('path',{...shape,d:'M'+x+' '+(y-r-1)+' L'+(x+r+1)+' '+(y+r)+' H'+(x-r-1)+' Z'}));
   else if(marker==='plus'||marker==='cross'){
    const d=marker==='plus'?['M',x-r,y,'H',x+r,'M',x,y-r,'V',y+r]:['M',x-r,y-r,'L',x+r,y+r,'M',x-r,y+r,'L',x+r,y-r];
    parent.append(svg('path',{...shape,fill:'none',d:d.join(' ')}));
   }else if(['diamond','pentagon','hexagon'].includes(marker)){
    const points={diamond:4,pentagon:5,hexagon:6}[marker];
    const coordinates=Array.from({length:points},(_,i)=>{
     const angle=-Math.PI/2+i*2*Math.PI/points;
     return (x+(r+1)*Math.cos(angle))+','+(y+(r+1)*Math.sin(angle));
    });
    parent.append(svg('polygon',{...shape,points:coordinates.join(' ')}));
   }else parent.append(svg('circle',{...shape,cx:x,cy:y,r,fill:marker==='ring'?'none':'white'}));
  }

  function geometry(parent,x,y,style){
   if(!x||!y)return null;
   const xv=x.exact!==null,yv=y.exact!==null;
   if(xv&&yv){glyph(parent,style.marker,x.lower,y.lower,style.color);return 'point'}
   const line={stroke:style.color,'stroke-width':1.65,'vector-effect':'non-scaling-stroke'};
   if(!xv&&!yv){
    parent.append(svg('rect',{...line,fill:style.color,'fill-opacity':.09,'stroke-dasharray':style.dash||'4 3',
     x:x.lower,y:y.upper,width:x.upper-x.lower,height:y.lower-y.upper}));
    return 'rectangle';
   }
   parent.append(svg('line',{...line,'stroke-dasharray':style.dash||'4 3',x1:x.lower,x2:x.upper,y1:y.lower,y2:y.upper}));
   for(const [xx,yy] of [[x.lower,y.lower],[x.upper,y.upper]]){
    const dx=xv?4:0,dy=yv?4:0;
    parent.append(svg('line',{...line,x1:xx-dx,x2:xx+dx,y1:yy-dy,y2:yy+dy}));
   }
   return 'whisker';
  }

  function renderPlot(){
   const layoutRow=node('div');layout(layoutRow,{display:'flex',flexWrap:'wrap',gap:'12px 20px',alignItems:'center'});
   const figure=node('figure',undefined,'mp-figure mp-chart');
   layout(figure,{flex:'1 1 270px',maxWidth:'385px',margin:'0 auto'});
   const chart=svg('svg',{viewBox:'0 0 340 340',role:'img','aria-label':compareTitle+' · '+t(routeMetrics[state.metric])+' · 0–100'});
   const boundsLayer=svg('g',{}),pointLayer=svg('g',{});
   const left=57,right=323,top=12,bottom=282;
   const px=value=>left+(right-left)*value/100,py=value=>bottom-(bottom-top)*value/100;
   for(let tick=0;tick<=100;tick+=25){
    const x=px(tick),y=py(tick);
    chart.append(svg('line',{class:tick===0?'mp-axis':'mp-grid',x1:x,x2:x,y1:top,y2:bottom}),
     svg('line',{class:tick===0?'mp-axis':'mp-grid',x1:left,x2:right,y1:y,y2:y}),
     svgText('text',tick,{class:'mp-tick',x,y:302,'text-anchor':'middle'}),
     svgText('text',tick,{class:'mp-tick',x:48,y:y+4,'text-anchor':'end'}));
   }
   const axisLabel=(attributes,index)=>svgText('text','d('+ready.labels[index]+')',{fill:'var(--ink,#182135)','font-size':13,
    'text-anchor':'middle',...attributes});
   const middle=(top+bottom)/2;
   chart.append(axisLabel({x:(left+right)/2,y:327},0),
    axisLabel({x:16,y:middle,transform:'rotate(-90 16 '+middle+')'},1),boundsLayer,pointLayer);
   figure.append(chart);
   const legend=node('div',undefined,'mp-legend');
   layout(legend,{display:'flex',flex:'1 1 245px',minWidth:'0',maxHeight:'320px'});
   legend.setAttribute('aria-label',t(['路线距离与可对照覆盖','Route distance and comparable coverage']));
   const entries=[];
   let hovered=null,keyboard=null;
   function focus(){
    const active=hovered||keyboard||state.pinned;
    for(const {id,mark,button} of entries){
     for(const item of [mark,button])if(item){
      item.setAttribute('data-focused',String(active===id));
      item.setAttribute('data-muted',String(!!active&&active!==id));
     }
     if(mark)button.setAttribute('aria-pressed',String(state.pinned===id));
    }
   }
   function events(target,id){
    target.addEventListener('pointerenter',()=>{hovered=id;focus()});
    target.addEventListener('pointerleave',()=>{hovered=null;focus()});
    target.addEventListener('focus',()=>{keyboard=id;focus()});
    target.addEventListener('blur',()=>{keyboard=null;focus()});
    target.addEventListener('click',()=>{state.pinned=state.pinned===id?null:id;focus()});
   }
   const position=(distance,project)=>distance?{...distance,lower:project(distance.lower),upper:project(distance.upper)}:null;
   const totalPlanned=ready.planned[state.cohort];
   for(const model of models){
    const row=ready.rows.get(model.id);
    const readings=anchors.map(anchor=>routeReading(row?.route?.[anchor]?.[state.cohort],state.metric,totalPlanned));
    const [x,y]=readings.map(reading=>reading.distance);
    const style=doc.defaultView?.MGMathematicalProfile?.styleFor(model)||{color:model.theme?.color||'#66758d'};
    const group=svg('g',{class:'mp-series','data-style-model':model.id});
    const kind=geometry(group,position(x,px),position(y,py),style);
    const identity=node('span');identity.append(modelName(node,'span',model,'mp-legend-name'));
    const descriptions=readings.map(({coverage,distance},index)=>{
     const count=coverage?t([
      coverage.reviewed+'/'+coverage.planned+' 题 · '+coverage.compared+'/'+coverage.goals+' 目标',
      coverage.reviewed+'/'+coverage.planned+' tasks · '+coverage.compared+'/'+coverage.goals+' goals'
     ]):t(['覆盖未知','Coverage unavailable']);
     return ready.labels[index]+' · '+interval(distance,coverage?.compared,format)+' · '+count;
    });
    for(const text of descriptions)identity.append(node('span',text,'mp-legend-coverage'));
    const legendItem=node(kind?'button':'div',undefined,'mp-legend-button');
    layout(legendItem,{gridTemplateColumns:'24px minmax(0,1fr)'});
    const swatch=svg('svg',{viewBox:'0 0 24 18','aria-hidden':'true'});swatch.style.width='24px';
    if(kind==='point')glyph(swatch,style.marker,12,9,style.color);
    if(kind==='whisker'||kind==='rectangle')geometry(swatch,{lower:4,upper:20,exact:null},
     kind==='whisker'?{lower:9,upper:9,exact:9}:{lower:14,upper:4,exact:null},style);
    legendItem.append(swatch,identity);legend.append(legendItem);
    if(kind){
     group.setAttribute('data-style-mark',kind);
     group.style.cursor='pointer';
     group.append(svgText('title',[model.label,...descriptions].join(' · ')));
     (kind==='point'?pointLayer:boundsLayer).append(group);
     legendItem.type='button';
     events(group,model.id);events(legendItem,model.id);
    }
    entries.push({id:model.id,mark:kind?group:null,button:legendItem});
   }
   if(!entries.some(entry=>entry.mark&&entry.id===state.pinned))state.pinned=null;
   focus();
   layoutRow.append(figure,legend);
   const empty=entries.some(entry=>entry.mark)?[]:[node('p',t(['所选模型尚无同时覆盖两锚点的路线数据。','Selected models have no route comparison covering both anchors.']),'mp-coverage-note')];
   plot.replaceChildren(layoutRow,...empty);
  }

  function renderTasks(){
   if(!models.some(model=>model.id===state.model)){
    state.model=(models.find(model=>ready.rows.get(model.id)?.tasks?.length)||models[0]).id;
   }
   const modelPicker=select(t(headers.model),models.map(model=>[model.id,model.label]),state.model,value=>{
    state.model=value;renderTaskRows();
   });
   const list=node('ol',undefined,'mp-style-tasks');
   layout(list,{listStyle:'none',margin:'8px 0 12px',padding:'0'});
   function renderTaskRows(){
    const row=ready.rows.get(state.model);
    const records=new Map();
    if(Array.isArray(row?.tasks))for(const record of row.tasks){
     const task=prepareTask(record);
     if(task?.cohort!==state.cohort)continue;
     records.set(task.slot,records.has(task.slot)?null:task);
    }
    const items=[];
    for(let slot=1;slot<=ready.planned[state.cohort];slot++){
     const item=node('li');layout(item,{padding:'7px 0',borderTop:'1px solid var(--line,#e1e7f0)'});
     const task=records.get(slot),name=t(['题 '+slot,'Task '+slot]);
     if(!task){item.append(node('p',name+' · '+t(['待复核','No reviewed evidence']),'mp-coverage-note'));items.push(item);continue}
     const summary=node('p',name+' · '+t(depthLevels[task.depth])+' · '+t(['路线广度 '+task.breadth,'Route breadth '+task.breadth])+' · '+
      t(expressionLevels[task.expression]),'mp-legend-name');
     layout(summary,{whiteSpace:'normal',overflowWrap:'anywhere',margin:'0 0 3px'});
     item.append(summary);
     const parts=[];
     for(const [key,{label,levels}] of Object.entries(facets)){
      const facet=task.facets?.[key];
      if(!Object.hasOwn(levels,facet?.level))continue;
      const status=Object.hasOwn(statuses,facet.status)?' ('+t(statuses[facet.status])+')':'';
      parts.push(t(label)+' '+t(levels[facet.level])+status);
     }
     if(parts.length)item.append(node('p',parts.join(' · '),'mp-coverage-note'));
     const observed=[];
     for(const [key,label] of Object.entries(directions)){
      const action=task.exploration?.[key];
      if(!Object.hasOwn(roles,action?.role)||!Object.hasOwn(statuses,action?.status))continue;
      observed.push(t(label)+' ('+t(roles[action.role])+', '+t(statuses[action.status])+')');
     }
     if(observed.length)item.append(node('p',observed.join(' · '),'mp-coverage-note'));
     items.push(item);
    }
    list.replaceChildren(...items);
   }
   renderTaskRows();detailContent.replaceChildren(modelPicker,list);
  }

  renderPlot();
  renderTasks();
  return [comparison,details];
 }

 const routeEstimate=pair=>pair.estimate??pair.observed_estimate??null;
 const observedOnly=pair=>pair.estimate===null&&pair.observed_estimate!==undefined;

 function routeLabel(matrix,difference,t,observed=false){
  if(difference===null)return matrix.fixedSample?missing:t(['无估计','No estimate']);
  return matrix.fixedSample?String((100-difference)/10):'≈'+difference+(observed?'*':'');
 }

 const similarityColors=[
  '#f4f8ff','#dbe8ff','#c2d7ff','#a5bdfb','#83a0f1','#6884e2',
  '#4b65ca','#334aac','#243784','#172762','#101c48'
 ];

 function similarityTone(difference){
  if(difference===null)return {background:'var(--line,#e1e7f0)',color:'var(--ink)'};
  const level=(100-difference)/10;
  return {background:similarityColors[level],color:level>=6?'#fff':'#0d1628'};
 }

 function markRouteCoverage(element,level){
  element.dataset.routeCoverage=level;
  if(level==='limited')element.style.backgroundImage=
   'repeating-linear-gradient(135deg, transparent 0 5px, color-mix(in srgb, currentColor 23%, transparent) 5px 6px)';
 }

 function routeCoverageLegend(t,node){
  const legend=node('div',undefined,'mp-coverage-note mp-route-coverage-legend');
  Object.assign(legend.style,{display:'flex',alignItems:'center',flexWrap:'wrap',gap:'4px 12px'});
  legend.append(node('span',t(['可比较题和目标的覆盖率取较低者','Coverage uses the lower share of comparable tasks and goals'])));
  for(const [level,labels] of [
   ['limited',['50% 至不足 75%','50% to below 75%']],
   ['insufficient',['低于 50%，未评','Below 50%, unrated']],
  ]){
   const item=node('span'),swatch=node('span',level==='insufficient'?missing:undefined);
   Object.assign(item.style,{display:'inline-flex',alignItems:'center',gap:'5px',whiteSpace:'nowrap'});
   Object.assign(swatch.style,{display:'grid',placeItems:'center',width:'21px',height:'13px',
    borderRadius:'3px',backgroundColor:level==='limited'?'#dbe8ff':'var(--line,#e1e7f0)',color:'var(--ink,#182135)'});
   swatch.setAttribute('aria-hidden','true');
   markRouteCoverage(swatch,level);
   item.append(swatch,t(labels));legend.append(item);
  }
  return legend;
 }

 const unratedRoutesNote=(count,t)=>t([
  `${count} 个模型覆盖不足，未评。`,
  `Insufficient coverage for ${count} ${count===1?'model':'models'}. These comparisons are unrated.`
 ]);

 function evidenceLabel(matrix,left,right,pair,t){
  const coverage=t([
   '共同可对照 '+pair.tasks+'/'+matrix.tasks+' 题 · '+pair.goals+'/'+matrix.goals+' 个目标',
   pair.tasks+'/'+matrix.tasks+' comparable tasks · '+pair.goals+'/'+matrix.goals+' goals'
  ]);
  const value=routeEstimate(pair);
  const estimate=routeLabel(matrix,value,t)+(matrix.fixedSample&&value!==null?'/10':'');
  const reading=matrix.fixedSample&&pair.coverage==='insufficient'?t(['覆盖不足，未评','Insufficient coverage, unrated']):
   value===null?estimate:observedOnly(pair)?
   t(['样本内差异 ','Observed difference '])+estimate:
   t(matrix.fixedSample?['相似度 ','Similarity ']:['差异 ','Difference '])+estimate;
  const relationship=matrix.research?.pairs.get(pairKey(left.id,right.id));
  const study=relationship?' · '+t(['三轮研究','Three-round study'])+' · '+t(researchRelationships[relationship]):'';
  return left.label+' × '+right.label+' · '+reading+' · '+coverage+study;
 }

 function releaseOrder(models){
  const order=new Intl.Collator('en',{numeric:true});
  const entries=models.map(model=>{
   const provider=model.logo?.label||'';
   // Generation numbers in benchmark IDs are short. A dated Dot snapshot has no assigned generation.
   const version=model.id.match(/^.+?-v?(\d{1,2}(?:\.\d+)*)(?=-|$)/i)?.[1];
   return {model,provider,generation:version?.replace(/(?:\.0)+$/,'')??null};
  });
  entries.sort((a,b)=>
   Number(!a.provider)-Number(!b.provider)||order.compare(a.provider,b.provider)||
   Number(a.generation===null)-Number(b.generation===null)||
   order.compare(a.generation??'',b.generation??'')||order.compare(a.model.id,b.model.id));
  // Place the Dot snapshot after Sol 6.1 for display without assigning it a backend generation.
  const dot=entries.find(entry=>entry.model.id==='dot-20261125');
  const sol=entries.findLast(entry=>entry.provider===dot?.provider&&entry.model.id.startsWith('sol-6.1-'));
  if(dot&&sol){
   entries.splice(entries.indexOf(dot),1);
   entries.splice(entries.indexOf(sol)+1,0,dot);
  }
  const groups=new Map(),sizes=new Map();
  for(const {provider} of entries)sizes.set(provider,(sizes.get(provider)??0)+1);
  let generation=null;
  for(const [index,entry] of entries.entries()){
   const previous=entries[index-1];
   const providerStart=!previous||entry.provider!==previous.provider;
   let boundary=null;
   if(previous&&providerStart)boundary='provider';
   else if(entry.generation!==null&&entry.generation!==generation&&!providerStart)boundary='generation';
   if(providerStart||entry.generation!==null)generation=entry.generation;
   groups.set(entry.model.id,{
    provider:entry.provider,providerRows:providerStart?sizes.get(entry.provider):0,boundary
   });
  }
  return {models:entries.map(entry=>entry.model),groups};
 }

 function renderHeatmap(matrix,t,node,state,groups){
  const title=t(matrix.fixedSample?['路线相似度热图','Route similarity heatmap']:
   ['路线差异热图','Route difference heatmap']);
  const block=node('div',undefined,'mp-route-matrix');
  const table=node('table',undefined,'compact mp-table');
  const caption=node('caption',title,'mp-sr-only');
  const columnWidth=32,providerWidth=groups?72:0;
  Object.assign(table.style,{tableLayout:'auto',minWidth:'0',width:'max-content'});
  table.style.setProperty('--route-provider-width',providerWidth+'px');
  const header=node('tr'),corner=node('th',t(headers.model));
  if(groups){
   const vendorHeader=node('th',t(['厂商','Provider']));
   vendorHeader.scope='col';
   Object.assign(vendorHeader.style,{width:providerWidth+'px',minWidth:'0',verticalAlign:'bottom',
    boxSizing:'border-box',padding:'6px',whiteSpace:'nowrap'});
   header.append(vendorHeader);
  }
  corner.scope='col';
  Object.assign(corner.style,{minWidth:'0',verticalAlign:'bottom',textAlign:'left'});
  header.append(corner);
  const columns=new Map(),names=new Map();
  function divide(cell,side,group){
   if(group?.boundary==='provider')cell.style[side]='1px solid var(--line-strong,#b9c6d8)';
   if(group?.boundary==='generation')cell.style[side]='1px solid var(--line,#d7e1f0)';
  }
  for(const model of matrix.models){
   const cell=node('th'),label=modelName(node,'span',model);
   cell.scope='col';
   Object.assign(cell.style,{width:columnWidth+'px',textAlign:'center',verticalAlign:'bottom',padding:'6px 1px'});
   divide(cell,'borderInlineStart',groups?.get(model.id));
   Object.assign(label.style,{display:'inline-block',writingMode:'vertical-rl',transform:'rotate(180deg)',
    whiteSpace:'nowrap',fontSize:'11px',lineHeight:'1.25'});
   cell.append(label);
   header.append(cell);
   columns.set(model.id,cell);
  }
  const head=node('thead');
  head.append(header);
  table.append(caption,head);

  const legend=node('div',undefined,'mp-coverage-note'),scale=node('span');
  Object.assign(legend.style,{display:'flex',alignItems:'center',flexWrap:'wrap',gap:'8px',marginBottom:'4px'});
  scale.setAttribute('aria-hidden','true');
  Object.assign(scale.style,{display:'block',width:'108px',height:'10px',borderRadius:'3px',
   border:'1px solid var(--line)',background:'linear-gradient(to right,'+similarityColors.join(',')+')'});
  legend.append(node('span',t(matrix.fixedSample?['0 · 相似度较低','0 · Lower similarity']:['差异较大','More different'])),
   scale,node('span',t(matrix.fixedSample?['路线更相似 · 10','More similar · 10']:['路线更相似','More similar'])));
  if(!matrix.fixedSample)legend.append(node('span',t(['* 共同样本估计','* Estimate on shared observations'])));
  const summary=node('p',undefined,'mp-coverage-note');
  summary.style.minHeight='1.5em';
  const hint=t(matrix.fixedSample?['悬停或点选查看相似度和覆盖。','Hover or select to see similarity and coverage.']:
   ['悬停或点选查看差异估计和覆盖。','Hover or select to see the estimated difference and coverage.']);
  const buttons=new Map();
  let hovered=null,focused=null;
  function showSelection(){
   const active=buttons.get(hovered??focused??state.pinnedCell);
   for(const [key,entry] of buttons){
    entry.button.setAttribute('aria-pressed',String(state.pinnedCell===key));
    entry.button.style.boxShadow=active===entry?'inset 0 0 0 2px currentColor':'none';
   }
   for(const [id,name] of names)name.style.backgroundColor=active?.left===id?'var(--accent-soft,#eef2ff)':'var(--paper,#fff)';
   for(const [id,column] of columns)column.style.backgroundColor=active?.right===id?'var(--accent-soft,#eef2ff)':'';
   summary.textContent=active?.summary??hint;
  }

  let body;
  for(const left of matrix.models){
   const row=node('tr'),name=modelName(node,'th',left);
   const rowGroup=groups?.get(left.id);
   if(!body||rowGroup?.providerRows){
    body=node('tbody');
    table.append(body);
   }
   if(rowGroup?.providerRows){
    const provider=node('th'),label=node('span',rowGroup.provider||t(['其他','Other']));
    provider.scope='rowgroup';
    provider.rowSpan=rowGroup.providerRows;
    Object.assign(provider.style,{minWidth:'0',backgroundColor:'var(--paper,#fff)',
     textAlign:'left',verticalAlign:'top',padding:'5px 6px',lineHeight:'1.2'});
    Object.assign(label.style,{display:'block',maxWidth:(providerWidth-12)+'px',
     whiteSpace:'nowrap',overflow:'hidden',textOverflow:'ellipsis'});
    provider.append(label);
    divide(provider,'borderTop',rowGroup);
    row.append(provider);
   }
   name.scope='row';
   Object.assign(name.style,{minWidth:'0',maxWidth:'none',whiteSpace:'nowrap',
    padding:'5px 8px',verticalAlign:'middle',textAlign:'left'});
   divide(name,'borderTop',rowGroup);
   names.set(left.id,name);
   row.append(name);
   for(const right of matrix.models){
    const cell=node('td');
    Object.assign(cell.style,{padding:'2px',textAlign:'center',verticalAlign:'middle'});
    divide(cell,'borderTop',rowGroup);
    divide(cell,'borderInlineStart',groups?.get(right.id));
    if(left.id===right.id)cell.setAttribute('aria-label',t(['同一配置','Same configuration']));
    else{
     const key=left.id+'|'+right.id;
     const pair=matrix.pairs.get(pairKey(left.id,right.id));
     const value=routeEstimate(pair),observed=observedOnly(pair);
     const detail=evidenceLabel(matrix,left,right,pair,t);
     const label=matrix.fixedSample||observed?routeLabel(matrix,value,t,observed):undefined;
     const button=node('button',label,'mp-preset');
     button.type='button';
     button.title=detail;
     button.setAttribute('data-route-cell',key);
     button.setAttribute('aria-label',detail);
     Object.assign(button.style,{display:'block',width:'100%',height:'25px',minHeight:'25px',padding:'0',border:'0',
      borderRadius:'4px',fontSize:matrix.fixedSample?'11px':'9px',fontVariantNumeric:'tabular-nums',...similarityTone(value)});
     if(matrix.fixedSample)markRouteCoverage(button,pair.coverage);
     if(observed)button.style.border='1px dashed currentColor';
     buttons.set(key,{button,summary:detail,left:left.id,right:right.id,leftModel:left,rightModel:right});
     button.addEventListener('pointerenter',()=>{hovered=key;showSelection()});
     button.addEventListener('pointerleave',()=>{hovered=null;showSelection()});
     button.addEventListener('focus',()=>{focused=key;showSelection()});
     button.addEventListener('blur',()=>{focused=null;showSelection()});
     button.addEventListener('click',()=>{
      state.pinnedCell=state.pinnedCell===key?null:key;
      showSelection();
     });
     cell.append(button);
    }
    row.append(cell);
   }
   body.append(row);
  }
  showSelection();
  const wrap=node('div',undefined,'mp-table-wrap');
  wrap.tabIndex=0;
  wrap.setAttribute('role','region');
  wrap.setAttribute('aria-label',title);
  wrap.append(table);
  block.append(legend);
  if(matrix.fixedSample)block.append(routeCoverageLegend(t,node));
  block.append(summary,wrap);
  return block;
 }

 function renderRouteComparison(matrix,t,node,state){
  const section=node('section',undefined,'mp-values mp-route-comparison');
  const title=t(['基准对照','Reference comparison']);
  section.setAttribute('aria-label',title);
  const head=node('div',undefined,'mp-toolbar'),heading=node('h3',title);
  Object.assign(head.style,{justifyContent:'space-between',margin:'10px 0 4px'});
  heading.style.margin='0';
  const label=node('label',t(['基准模型','Reference model']),'mp-rank-axis-label'),picker=node('select');
  label.style.margin='0';
  const byId=new Map(matrix.models.map(model=>[model.id,model]));
  for(const {id,label:display} of matrix.models){
   const option=node('option',display);
   option.value=id;
   picker.append(option);
  }
  const reference=byId.get(state.routeReference)||byId.get(anchors[0])||matrix.models[0];
  picker.value=reference.id;
  state.routeReference=reference.id;
  label.append(picker);
  head.append(heading,label);

  const noteText=t(matrix.fixedSample?[
   '按相似度从高到低分组。点模型查看参与计算的题目和目标。',
   'Groups are ordered by similarity. Select a model to see comparable task and goal counts.'
  ]:[
   '差异从小到大分档。* 表示按共同样本估计，单列展示。点模型查看题目和目标覆盖。',
   'Groups run from similar to different. * marks a separate estimate based on the shared observations. Select a model to see task and goal coverage.'
  ]);
  const note=node('p',noteText,'mp-coverage-note');
  const list=node('ul');
  Object.assign(list.style,{listStyle:'none',margin:'8px 0 12px',padding:'0'});
  list.setAttribute('aria-label',t(matrix.fixedSample?['与基准的相似度分组','Similarity to the reference']:
   ['与基准的差异分组','Differences from the reference']));
  const details=node('p',undefined,'mp-coverage-note');
  details.setAttribute('aria-live','polite');
  details.hidden=true;

  function showReference(){
   const base=byId.get(state.routeReference),byEstimate=new Map(),peerButtons=new Map();
   let unrated=0;
   for(const peer of matrix.models){
    if(peer.id===base.id)continue;
    const pair=matrix.pairs.get(pairKey(base.id,peer.id));
    if(matrix.fixedSample&&pair.coverage==='insufficient'){unrated++;continue}
    const value=routeEstimate(pair),observed=observedOnly(pair),key=String(value)+(observed?'*':'');
    if(!byEstimate.has(key))byEstimate.set(key,{value,observed,peers:[]});
    byEstimate.get(key).peers.push({peer,pair});
   }
   note.textContent=[byEstimate.size?noteText:'',unrated?unratedRoutesNote(unrated,t):''].filter(Boolean).join(' ');
   const bands=[...byEstimate.values()].sort((left,right)=>{
    if(left.value===null)return 1;
    if(right.value===null)return -1;
    return Number(left.observed)-Number(right.observed)||left.value-right.value;
   });
   const content=[];
   function showPeer(){
    for(const [id,candidate] of peerButtons){
     const active=id===state.routePeer;
     candidate.button.setAttribute('aria-pressed',String(active));
     candidate.button.style.backgroundColor=active?'var(--accent-soft,#eef2ff)':'';
    }
    const selected=peerButtons.get(state.routePeer);
    details.hidden=!selected;
    details.textContent=selected?.detail??'';
   }
   for(const {value,observed,peers} of bands){
    const row=node('li'),badge=node('span',routeLabel(matrix,value,t,observed)),group=node('div',undefined,'mp-presets');
    row.setAttribute('data-route-tier',value??'limited');
    if(observed)row.setAttribute('data-route-observed','');
    Object.assign(row.style,{display:'grid',gridTemplateColumns:'60px minmax(0,1fr)',alignItems:'start',gap:'10px',
     padding:'7px 0',borderTop:'1px solid var(--line,#e1e7f0)'});
    Object.assign(badge.style,{display:'grid',placeItems:'center',minHeight:'28px',borderRadius:'4px',
     font:'500 12px var(--mono, monospace)',...similarityTone(value)});
    for(const {peer,pair} of peers){
     const button=modelName(node,'button',peer,'mp-preset');
     button.type='button';
     button.setAttribute('data-route-peer',peer.id);
     Object.assign(button.style,{maxWidth:'100%',whiteSpace:'normal',overflowWrap:'anywhere',textAlign:'left'});
     const detail=evidenceLabel(matrix,base,peer,pair,t);
     if(matrix.fixedSample)markRouteCoverage(button,pair.coverage);
     button.title=detail;
     peerButtons.set(peer.id,{button,peer,detail});
     button.addEventListener('click',()=>{state.routePeer=state.routePeer===peer.id?null:peer.id;showPeer()});
     group.append(button);
    }
    row.append(badge,group);
    content.push(row);
   }
   list.replaceChildren(...content);
   showPeer();
  }

  picker.addEventListener('change',()=>{
   state.routeReference=picker.value;
   state.routePeer=null;
   showReference();
  });
  showReference();
  section.append(head,note,details);
  section.append(list);
  return section;
 }

 const nodeFor=doc=>(tag,text,cls)=>{
  const item=doc.createElement(tag);
  if(text!==undefined)item.textContent=text;
  if(cls)item.className=cls;
  return item;
 };

 function createRouteProject(doc,matrix,compareScores){
  if(!matrix||typeof compareScores!=='function')return null;
  const id='route-differences',title=matrix.fixedSample?['路线相似度','Route similarity']:['路线差异','Route differences'],node=nodeFor(doc);
  const panel=node('div');
  panel.id=id;
  panel.hidden=true;
  const samples={};
  if(matrix.overall)samples.overall=matrix.overall;
  samples.proof=matrix;
  if(matrix.supporting)samples.supporting=matrix.supporting;
  const sampleLabels={overall:['总览','Overview'],proof:['共同证明','Common proofs'],
   supporting:['辅助研究','Supporting research']};
  const states=Object.fromEntries(Object.keys(samples).map(name=>[name,{}]));
  let sample=Object.keys(samples)[0];
  let ordering='release';
  let renderKey;
  return {id,label:title,panel,render(lang,modelVisible=()=>true,selectedCount){
   const samplesByOrder=Object.fromEntries(Object.entries(samples).map(([name,value])=>{
    const models=value.models.filter(model=>modelVisible(model.id));
    const pending=value.pending.filter(model=>modelVisible(model.id));
    const matrix={...value,models,pending,settledCount:selectedCount??value.settledCount};
    return [name,{matrix,standings:{...matrix,models:[...models].sort((a,b)=>compareScores(a,b,'strict'))},
     release:releaseOrder(models),state:states[name]}];
   }));
   const key=JSON.stringify([lang,selectedCount,Object.values(samplesByOrder).map(({matrix})=>
    [matrix.models.map(model=>model.id),matrix.pending.map(model=>model.id)])]);
   if(key===renderKey)return;
   renderKey=key;
   const t=pair=>pair[lang==='en'?1:0];
   const toolbar=node('div',undefined,'mp-toolbar mp-route-toolbar');
   toolbar.setAttribute('role','group');
   toolbar.setAttribute('aria-label',t(['路线对照选项','Route comparison options']));
   const note=node('p',undefined,'mp-coverage-note');
   function addSwitch(label,choices,current,onChange){
    const wrapper=node('div',undefined,'control-group');
    const group=node('div',undefined,'segmented');
    group.setAttribute('role','group');
    group.setAttribute('aria-label',t(label));
    const buttons=choices.map(([value,text])=>{
     const button=node('button',t(text));
     button.type='button';
     button.setAttribute('aria-pressed',String(value===current));
     button.addEventListener('click',()=>{
      if(button.getAttribute('aria-pressed')==='true')return;
      for(const option of buttons)option.setAttribute('aria-pressed',String(option===button));
      onChange(value);
     });
     return button;
    });
    group.append(...buttons);
    wrapper.append(node('span',t(label),'control-name'),group);
    toolbar.append(wrapper);
   }
   const heatmap=node('div');
   const reference=node('div');
   function renderOrder(){
    const {matrix,standings,release,state}=samplesByOrder[sample];
    const grouped=ordering==='release';
    const selected=grouped?{...matrix,models:release.models}:standings;
    heatmap.replaceChildren(...(selected.models.length>1?[renderHeatmap(selected,t,node,state,grouped?release.groups:null)]:[]));
   }
   function renderSample(){
    const {matrix,standings,state}=samplesByOrder[sample];
    const descriptions={overall:[
     `合并 ${samples.proof.tasks} 道共同证明与 ${samples.supporting?.tasks??0} 道辅助研究。`,
     `Combines ${samples.proof.tasks} common proofs and ${samples.supporting?.tasks??0} supporting research tasks.`
    ],supporting:[
     `${matrix.tasks} 道辅助研究 · ${matrix.goals} 个目标 · 命题拓展和想法手稿化各一道。`,
     `${matrix.tasks} supporting research tasks · ${matrix.goals} goals · one extension and one idea-to-manuscript task.`
    ],proof:[
     `${matrix.tasks} 道共同证明 · ${matrix.goals} 个目标。点选配对查看覆盖和三轮研究路线判断。`,
     `${matrix.tasks} common proofs · ${matrix.goals} goals. Select a pair for coverage and the three-round research comparison.`
    ]};
    note.textContent=t(descriptions[sample]);
    if(matrix.fixedSample)note.textContent+=' '+t([
     '相似度用 0–10 整数表示。各题等权，题内各目标等权。缺少可比较路线的目标贡献为 0，仍计入分母。',
     'Similarity uses whole numbers from 0 to 10. Tasks are equally weighted, as are goals within each task. Goals without comparable routes stay in the denominator and contribute zero.'
    ]);
    if(matrix.models.length<matrix.settledCount)note.textContent+=' '+t([
     `路线对照已覆盖所选配置中的 ${matrix.models.length}/${matrix.settledCount} 个。`,
     `Route comparisons cover ${matrix.models.length}/${matrix.settledCount} selected configurations.`
    ]);
    if(matrix.pending.length)note.textContent+=' '+t([
     matrix.pending.map(model=>model.label).join('、')+' 的路线相似度待评。',
     'Route review pending for '+matrix.pending.map(model=>model.label).join(', ')+'.'
    ]);
    renderOrder();
    reference.replaceChildren(standings.models.length>1?renderRouteComparison(standings,t,node,state):
     node('p',t(['至少选择两个有路线数据的模型。','Select at least two models with route data.']),'mp-coverage-note'));
   }
   const sampleChoices=Object.keys(samples).map(name=>[name,sampleLabels[name]]);
   if(sampleChoices.length>1){
    addSwitch(['比较样本','Comparison sample'],sampleChoices,sample,value=>{sample=value;renderSample()});
   }
   addSwitch(['热图排列','Heatmap order'],[
    ['release',['厂商／世代','Provider / generation']],
    ['strict',['SMC 排名','SMC standings']]
   ],ordering,value=>{ordering=value;renderOrder()});
   renderSample();
   panel.replaceChildren(note,toolbar,heatmap,reference);
  }};
 }

 function createProofStyle(ready,models){
  const actions=ready.actions;
  if(!actions)return null;
  const {planned,cohorts:groups,rows}=actions;
  const combined=ready.combined;
  const assessed=combined?[...combined.rows.values()].filter(row=>
   Object.values(row.axes).every(axis=>axis.value!==null)).length:rows.size;
  const coverageLabel=assessed+'/'+models.length;
  const axes=Object.entries(actionAxes).map(([id,[name,description]])=>({
   id,label:{zh:name[0],en:name[1]},description:{zh:description[0],en:description[1]}
  }));
  const metrics=Object.fromEntries(models.map(model=>[model.id,Object.fromEntries(axes.map(({id})=>{
   const row=rows.get(model.id),observation=row?.axes[id],observed=row?(row.observed??planned):0;
   const usesResearch=!!combined&&id!=='route_check';
   const research=usesResearch?combined.rows.get(model.id)?.axes[id]:null;
   const exact=(usesResearch?research?.value:observation?.value)??null;
   return [id,{exact,lower:exact??0,upper:exact??100,confirmed:exact??0,
    state:exact===null?'review_pending':'reviewed',observation,research,usesResearch,
    coverage:{unit:'style_observation',reviewed:observed+Number(research?.research_role!=null),
     planned:planned+Number(usesResearch)},axis:id,observed}];
  }))]));
  const messages={title:label,description:[
    '共同 '+planned+' 道证明 · '+coverageLabel+' 个配置已细审 · 各轴 0–100',
    planned+' common proof tasks · '+coverageLabel+' configurations reviewed · 0–100 per axis'
   ],note:[
    '每道共同题等权。每轴看主要和辅助做法的使用程度。',
    'Common tasks are equally weighted. Each axis shows the use of a main or supporting approach.'
   ],scope:[
    '样本含 '+groups.reference_proof+' 道有参考解的证明和 '+groups.open_proof+' 道开放证明。每题每轴未见记 0、辅助记 1、主线记 2。核查与改路按未见 0、定向核查 1、可见修正 2。各轴独立累计，再除以该轴满值 '+(2*planned)+'，换算到 100。',
    'The sample contains '+groups.reference_proof+' proofs with references and '+groups.open_proof+' open proofs. Each proof contributes 0 for unobserved, 1 for supporting, or 2 for main. Checking uses 0 for unobserved, 1 for targeted checks, and 2 for visible revision. Each axis divides its total by '+(2*planned)+' and scales to 100.'
   ],chart:['共同证明的六个风格轴，固定 0–100','Six common-proof style axes on a fixed 0–100 scale'],
    meanings:['六轴含义与计法','How the six axes are measured'],
    coverage:['逐轴展示已审值与题数。空白表示待细审。','Each axis shows its reviewed value and counts. Blank entries are pending review.'],
    table:['共同证明的六轴风格对照','Six-axis style comparison on common proofs']
  };
  if(combined)Object.assign(messages,{
   description:[
    '十道共同证明 ＋ 一项三轮独立研究 · '+coverageLabel+' 个配置已合成 · 各轴 0–100',
    'Ten common proofs and one three-round independent study · '+coverageLabel+' combined profiles · 0–100 per axis'
   ],
   note:[
    '数值描述各做法在样本中出现的频率和承担的角色。六个轴独立解读。',
    'Values describe how often an approach appears and its role in the sample. Read each axis independently.'
   ],
   scope:[
    '前五轴按十道共同证明及一次独立研究等权合计，每个样本的未见、辅助、主线分别记 0、1、2。研究三轮合为一次观察，原 0 档记 0，1–2 档记 1，3–4 档记 2。合计除以 22，再换算到 100。核查与改路只用十道证明，定向核查记 1、可见修正记 2，合计除以 20。证明表达也使用十道证明。',
    'The first five axes weight ten proof tasks and one independent study equally. Each contributes 0 for unobserved, 1 for supporting, or 2 for main. The three research rounds count once: grade 0 maps to 0, grades 1–2 to 1, and grades 3–4 to 2. Divide the sum by 22 and scale to 100. Checking and revision uses the ten proof tasks, with 1 for a targeted check and 2 for an observable revision, divided by 20. Proof exposition uses the same ten tasks.'
   ],
   chart:['共同证明与独立研究的六轴风格，固定 0–100','Six style axes across common proofs and independent research, fixed scale 0–100'],
   coverage:['每格附共同证明的题数与独立研究的原档。样本未齐时合成值留空。','Each cell shows proof counts and the original research grade. Combined values stay blank when evidence is incomplete.'],
   table:['共同证明与独立研究的六轴对照','Six-axis comparison across common proofs and independent research']
  });
  return {id:'exploration',label,overviewEntry,maximum:100,ticks:[20,40,60,80,100],axes,metrics,messages,
   combined:!!combined,format:combined?value=>String(Math.round(value)):undefined,
   coverage(metric,lang){
    const {observation,research,usesResearch,observed}=metric,english=lang==='en',check=metric.axis==='route_check';
    const parts=[];
    if(observation){
     const {main,support,unresolved,refuted}=observation;
     parts.push(...(english?[main+(check?' revised':' main'),support+(check?' checked':' supporting'),planned+' tasks']:
      [(check?'修正 ':'主线 ')+main,(check?'核查 ':'辅助 ')+support,planned+' 题']));
     if(observed<planned)parts.push(english?observed+'/'+planned+' finals reviewed':observed+'/'+planned+' 份终稿已评');
     if(unresolved)parts.push(english?unresolved+' unclosed':'未闭合 '+unresolved);
     if(refuted)parts.push(english?refuted+' refuted':'已反驳 '+refuted);
    }else if(usesResearch)parts.push(english?'Proof evidence incomplete':'共同证明证据未齐');
    if(usesResearch){
     const names=english?['unobserved','supporting','main']:['未见','辅助','主线'];
     const grade=research?.research_grade,role=names[research?.research_role];
     parts.push(grade==null?(english?'Research pending':'研究未齐'):
      (english?'Research ':'研究 ')+grade+'/4'+(english?' ('+role+')':'（'+role+'）'));
    }
    return parts.join(' · ');
   },
   legend(model,lang){
    if(!rows.has(model.id))return lang==='en'?'Style review pending':'风格待细审';
    const observed=rows.get(model.id).observed??planned;
    if(observed<planned)return observed+'/'+planned+(lang==='en'?' finals reviewed':' 份终稿已评');
    if(combined&&axes.every(({id})=>metrics[model.id][id].exact!==null))
     return lang==='en'?'10 proofs + 1 research study':'十道证明 ＋ 一项研究';
    return planned+'/'+planned+(lang==='en'?' reviewed tasks':' 题已细审');
   }
  };
 }

 function renderProofExpression(doc,host,actions,models,lang){
  const node=nodeFor(doc),t=pair=>pair[lang==='en'?1:0];
  const levels=Object.entries(expressionLevels);
  const title=t(['证明表达','Proof exposition']);
  const table=node('table',undefined,'compact mp-table'),caption=node('caption',title,'mp-sr-only');
  const head=node('thead'),header=node('tr'),body=node('tbody');
  for(const heading of [headers.model,...levels.map(([,text])=>text)]){
   const cell=node('th',t(heading));cell.scope='col';header.append(cell);
  }
  head.append(header);
  for(const model of models){
   const observed=actions.rows.get(model.id);
   const row=node('tr'),name=modelName(node,'th',model);name.scope='row';
   row.dataset.styleProofModel=model.id;
   row.append(name);
   if(observed)row.append(...levels.map(([level])=>node('td',observed.expression[level]+'/'+actions.planned)));
   else{
    const pending=node('td',t(['待评审','Review pending']));
    pending.colSpan=levels.length;row.append(pending);
   }
   body.append(row);
  }
  table.append(caption,head,body);
  const wrap=node('div',undefined,'mp-table-wrap');wrap.tabIndex=0;
  wrap.setAttribute('role','region');wrap.setAttribute('aria-label',title);
  wrap.append(table);
  const heading=node('h3',title);heading.style.margin='0';
  host.replaceChildren(heading,wrap);
 }

 function render(doc,host,ready,{models,lang}){
  host.hidden=!models.length;
  if(host.hidden){host.replaceChildren();return}
  const english=lang==='en',t=pair=>pair[english?1:0];
  const format=new Intl.NumberFormat(english?'en-US':'zh-CN',{maximumFractionDigits:1}).format;
  const node=nodeFor(doc);
  const cohortRows=field=>models.flatMap(model=>Object.keys(cohorts).map(cohort=>{
   const planned=ready.cohorts[cohort],row=ready.rows.get(model.id)?.[field]?.[cohort];
   return {model,cohort:t(cohorts[cohort]),row,planned,reviewed:covered(row,planned)};
  }));
  const coverage=({reviewed,planned})=>reviewed+'/'+planned;

  function table(title,columns,rows){
   const result=node('table',undefined,'compact mp-table'),caption=node('caption',title,'mp-sr-only');
   const head=node('thead'),body=node('tbody'),header=node('tr');
   for(const name of [headers.model,...columns]){const cell=node('th',t(name));cell.scope='col';header.append(cell)}
   head.append(header);
   for(const [model,...values] of rows){
    const row=node('tr'),name=modelName(node,'th',model);name.scope='row';row.append(name);
    for(const value of values)row.append(node('td',value));
    body.append(row);
   }
   result.append(caption,head,body);
   const wrap=node('div',undefined,'mp-table-wrap');wrap.tabIndex=0;
   wrap.setAttribute('role','region');wrap.setAttribute('aria-label',title);wrap.append(result);
   return wrap;
  }

  function section(title,note,content){
   const pane=node('details',undefined,'mp-values');pane.open=true;
   pane.append(node('summary',t(title)),node('p',t(note),'mp-coverage-note'),content);
   return pane;
  }

  const state=plotStates.get(host)||{cohort:'reference_proof',metric:'index',detailsOpen:false};
  plotStates.set(host,state);
  const complement=[`与 ${ready.reference} 的同题互补`,`Same-task complementarity with ${ready.reference}`];

  const exploration=['十道证明题中的探索','Exploration across ten proof tasks'];
  const explored=cohortRows('exploration').map(item=>[
   item.model,item.cohort,coverage(item),...Object.keys(directions).map(key=>direction(item.row?.axes?.[key],item.reviewed))
  ]);
  const explorationSection=section(exploration,[
   '每格依次为出现／成为主线／产出经核验结果的题数。同一道题可以涉及多种取向。0 表示已审样本内未出现，空格线表示没有已复核数据。',
   'Each cell counts tasks where the approach appeared, became a main route, or produced verified work, in that order. A task can exhibit several approaches. Zero means no occurrence in reviewed evidence. A dash marks missing review data.'
  ],table(t(exploration),[headers.cohort,headers.reviewed,...Object.values(directions)],explored));

  const routes=[`与 ${ready.reference} 的同题路线差异`,`Same-task route differences from ${ready.reference}`];
  const goalCoverage=({row,reviewed,planned})=>Number.isInteger(row?.goals_planned)
   ?t([reviewed+'/'+planned+' 题 · '+row.goals_compared+'/'+row.goals_planned+' 目标',
       reviewed+'/'+planned+' tasks · '+row.goals_compared+'/'+row.goals_planned+' goals'])
   :reviewed+'/'+planned;
  const distances=cohortRows('route').map(item=>[
   item.model,item.cohort,goalCoverage(item),interval(item.row?.index,item.reviewed,format),
   ...Object.keys(routeComponents).map(key=>interval(item.row?.components?.[key],item.reviewed,format))
  ]);
  const routeSection=section(routes,[
   '距离用 0–100 表示路线差异。证明机制占 50%，表示方式占 30%，论证组织占 20%。每组五题等权，同题内预定目标等权。无法对照的目标保留可能区间。',
   'Distance uses a 0–100 scale. Proof mechanism weighs 50%, representation 30% and argument structure 20%. Tasks have equal weight, as do predefined goals within each task. Ranges retain goals without comparable routes.'
  ],table(t(routes),[headers.cohort,['可对照覆盖','Comparable coverage'],['路线距离','Route distance'],...Object.values(routeComponents)],distances));

  const paired=cohortRows('complement').map(item=>[
   item.model,item.cohort,coverage(item),...Object.keys(outcomes).map(key=>count(item.row?.[key],item.reviewed))
  ]);
  const complementSection=section(complement,[
   '严格完成按原题评审确认。异路证明与新增成果单独计数，帮助观察组合使用时可能补足的地方。',
   'Strict completion follows the original task reviews. Separate counts for alternative proofs and verified additions show where combining models may help.'
  ],table(t(complement),[headers.cohort,headers.paired,...Object.values(outcomes)],paired));

  const expression=['表达紧凑度','Exposition compactness'];
  const expressionPlanned=ready.cohorts.reference_proof+ready.cohorts.open_proof;
  const expressed=models.map(model=>{
   const row=ready.rows.get(model.id)?.expression,reviewed=covered(row,expressionPlanned);
   return [model,coverage({reviewed,planned:expressionPlanned}),
    ...Object.keys(expressionLevels).map(key=>count(row?.levels?.[key],reviewed))];
  });
  const expressionSection=section(expression,[
   '汇总十道证明题的已采纳答卷，按有无可删重复、重复是否妨碍定位关键论证分类。证明完整所需的细节计为有效内容。',
   'Counts classify adopted answers across the ten tasks by removable repetition and whether it makes key arguments harder to find. Details needed for a complete proof count as substantive content.'
  ],table(t(expression),[headers.reviewed,...Object.values(expressionLevels)],expressed));

  if(ready.details){
   const primary=renderDetails(doc,{...ready.details,planned:ready.cohorts},models,t,format,node,state);
   for(const summary of [explorationSection,complementSection,expressionSection])summary.open=false;
   host.replaceChildren(...primary,explorationSection,complementSection,expressionSection);
  }else host.replaceChildren(explorationSection,routeSection,complementSection,expressionSection);
 }

 return {label,description,overviewEntry,prepare,prepareRouteMatrix,render,createRouteProject,createProofStyle,renderProofExpression,
  similarityTone,routeCoverageLevel,markRouteCoverage,routeCoverageLegend,unratedRoutesNote};
});
