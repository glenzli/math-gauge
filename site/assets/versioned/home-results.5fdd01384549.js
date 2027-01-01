(() => {
 const {d,state,modes,el,f,node,result,headline,compareModelOrder,rankedScores,short,table,href,download,start}=MG;
 const submissionBoard=d.first_submission;
 if(d.benchmark_version==='1.4.1'){
  const key=node('span',null,'delivery-stripe-key'),swatch=node('i',null,'delivery-stripe-mark'),label=node('span');
  const scope=node('p',null,'panel-desc'),categoryNote=document.querySelector('.category-ranking-note');
  scope.dataset.original='';scope.id='overall-ranking-scope';
  if(categoryNote)categoryNote.dataset.original='';
  swatch.setAttribute('aria-hidden','true');
  label.id=MG.deliveryLegendId;
  key.append(swatch,label);
  el('leaderboard-desc').after(scope,key);
  const localize=()=>{
   const en=state.lang==='en';
   label.textContent=en?'Striped · missing submissions':'斜纹 · 有未交卷';
   scope.textContent=en?'Scores cover 45 tasks, including adopted answers and neutral continuations.':
    '45 项任务按类别权重汇总，计入采用答卷和采纳的中性续答。';
   if(categoryNote)categoryNote.textContent=en?'Each tab scores its own tasks out of 100 and ranks by the selected metric.':
    '各分类只计本类任务，按百分制展示，并按所选分数独立排序。';
  };
  window.addEventListener('mg:updated',localize);
  localize();
 }
 const harnessName=m=>m.harness_display_name||m.harness.name;
 const categoryHarness=(d.ui_base_edition||d.benchmark_version)!=='1.3.0';
 const categories=[...d.policy.groups,...(d.display_only_categories||[])];
 const research=window.MGResearchPreview?.categoryComponents?.(d);
 const openProofTasks=/^1\.4\.[01]$/.test(d.benchmark_version)?(d.local_edition_preview?.counts?.open_problems?.tasks??0):0;
 const openProofProgress=new Map(Object.entries(d.local_edition_preview?.open_progress??{}));
 if(openProofTasks){
  for(const model of d.local_edition_preview.models){
   const reviewed=Object.values(model.open_problems['primary-3h']).filter(slot=>slot.progress!=null);
   if(!reviewed.length)continue;
   const substantial=reviewed.filter(slot=>slot.progress>=2).length;
   openProofProgress.set(model.id,(reviewed.length<openProofTasks?'≥':'')+substantial+'/'+openProofTasks);
  }
 }
 const visibleModels=(scope='overall')=>(scope==='initiative'?[...d.models,...(d.pending_models||[])]:
  scope==='open_problems'?[...d.models,...(d.local_open_models||[])]:d.models)
  .filter(m=>m.presentation_eligibility?.ranked!==false&&MG.modelVisible(m.id));
 const scoreChartModels=models=>/^1\.4\.[01]$/.test(d.benchmark_version)?
  models.filter(model=>model.fully_evaluated===true):models;
 const deliveryLabel=m=>{
  const s=result(m).submission_summary||m.answer_delivery;
  if(d.benchmark_version==='1.4.1'&&s){
   const active=s.active_final??(s.confirmed_normal!=null?'≥'+s.confirmed_normal:'—');
   return active+'／'+(s.collected_final??'—')+'／'+s.planned;
  }
  if(/^1\.4\.[01]$/.test(d.benchmark_version)&&['sol-selected-delivery-observations/0.1.0',
   'local-opus-external-proofs/0.3.0','native-claude-code-partial-proofs/1.4.0'].includes(s?.source_version)){
   if(s.active_final!=null)return s.active_final+'／'+(s.forced_content??'—')+'／'+s.planned;
   if(s.confirmed_normal!=null&&s.unknown>0)return '≥'+s.confirmed_normal+'／'+s.planned;
  }
  if(s?.active_final!=null)return s.active_final+'／'+s.forced_content+'／'+s.planned;
  return s?.delivered==null?'—':s.delivered+'／'+s.planned;
 };
 const renderedViews=new Map();
 const displayKey=(key,score=state.score)=>JSON.stringify([key,state.condition,score,MG.modelSelection().key]);
 function mountModelFilter(){
  if(!MG.filterEnabled)return;
  const panel=node('details',null,'model-filter'),summary=node('summary'),count=node('span',null,'model-filter-count');
  panel.dataset.original='';count.setAttribute('aria-live','polite');
  const heading=node('strong'),body=node('div',null,'panel model-filter-body');
  const text=(zh,en)=>state.lang==='en'?en:zh;
  function setFilter(patch){
   const url=new URL(location.href);
   for(const [key,value] of Object.entries(patch)){
    if(value===null)url.searchParams.delete(key);else url.searchParams.set(key,value);
   }
   if(url.href===location.href)return;
   history.pushState(history.state,'',url);
   window.dispatchEvent(new Event('mg:board-settings'));
  }
  function presets(label,items,change){
   const section=node('div',null,'model-filter-section'),row=node('div',null,'model-filter-row');
   const title=node('span',null,'model-filter-title'),group=node('div',null,'model-filter-presets');
   group.setAttribute('role','group');
   const buttons=new Map(items.map(([id,zh,en])=>{
    const button=node('button');button.type='button';button.addEventListener('click',()=>change(id));group.append(button);
    return [id,{button,zh,en}];
   }));
   row.append(title,group);section.append(row);
   return {section,sync(active){
    title.textContent=text(...label);group.setAttribute('aria-label',title.textContent);
    for(const [id,{button,zh,en}] of buttons){button.textContent=text(zh,en);button.setAttribute('aria-pressed',String(id===active))}
   }};
  }
  const models=presets(['模型范围','Models'],[['recent','近期','Recent'],['all','全部','All'],['custom','自选','Custom']],id=>{
   const patch={'model-view':id==='recent'?null:id};
   if(id==='custom'&&!new URLSearchParams(location.search).has('model-ids')){
    patch['model-ids']=MG.modelSelection().scope.map(model=>model.id).join(',');
   }
   setFilter(patch);
  });
  const effort=presets(['推理档位','Reasoning effort'],[['all','全部','All'],['highest','各型号最高','Highest per model'],['custom','自选','Custom']],id=>{
   setFilter({'model-effort':id==='custom'?MG.effortChoices.join(','):id==='all'?null:id});
  });
  const effortChoices=node('div',null,'model-filter-efforts');
  effortChoices.setAttribute('role','group');
  const effortChecks=new Map();
  for(const id of MG.effortChoices){
   const option=node('label',null,'model-filter-effort'),input=node('input'),caption=node('span');
   input.type='checkbox';input.value=id;option.append(input,caption);effortChoices.append(option);
   effortChecks.set(id,{input,caption});
   input.addEventListener('change',()=>{
    const selected=new Set(MG.modelSelection().effortIds);
    if(input.checked)selected.add(id);else selected.delete(id);
    setFilter({'model-effort':MG.effortChoices.filter(id=>selected.has(id)).join(',')});
   });
  }
  effort.section.append(effortChoices);
  const custom=node('div',null,'model-filter-custom'),toolbar=node('div',null,'model-filter-searchbar');
  const search=node('input'),all=node('button'),clear=node('button'),noMatches=node('p',null,'model-filter-no-matches');
  search.type='search';all.type=clear.type='button';toolbar.append(search,all,clear);
  const list=node('div',null,'model-filter-choices');custom.append(toolbar,list,noMatches);
  const groups=new Map();
  function changeModels(ids,checked){
   const selected=new Set(MG.modelSelection().custom);
   for(const id of ids){if(checked)selected.add(id);else selected.delete(id)}
   setFilter({'model-ids':MG.filterModels.filter(model=>selected.has(model.id)).map(model=>model.id).join(',')});
  }
  function shown(items){return items.filter(item=>!item.label.hidden).map(item=>item.model.id)}
  for(const model of MG.filterModels){
   const brand=model.logo.label;
   if(!groups.has(brand)){
    const fieldset=node('fieldset'),legend=node('legend'),label=node('label'),input=node('input'),logo=node('img');
    input.type='checkbox';logo.src=model.logo.data_url;logo.alt='';label.append(input,logo,node('span',brand));
    legend.append(label);fieldset.append(legend);
    const group={fieldset,input,items:[]};groups.set(brand,group);
    input.addEventListener('change',()=>changeModels(shown(group.items),input.checked));
   }
   const label=node('label',null,'model-filter-option'),input=node('input');input.type='checkbox';input.value=model.id;
   const group=groups.get(brand);
   const name=node('span',MG.compactModelLabel(model));MG.appendModelSnapshot(name,model);
   label.append(input,name);group.fieldset.append(label);group.items.push({model,label,input});
   input.addEventListener('change',()=>changeModels([model.id],input.checked));
  }
  const providers=[...groups.values()].sort((a,b)=>b.items.length-a.items.length);
  const columns=providers.length>1?[providers.slice(0,1),providers.slice(1)]:[providers];
  for(const providers of columns){
   const column=node('div',null,'model-filter-provider-column');
   column.append(...providers.map(provider=>provider.fieldset));list.append(column);
  }
  const shownModels=()=>[...groups.values()].flatMap(group=>shown(group.items));
  all.addEventListener('click',()=>changeModels(shownModels(),true));
  clear.addEventListener('click',()=>changeModels(shownModels(),false));
  search.addEventListener('input',sync);
  const empty=node('p',null,'panel-foot model-filter-empty');
  function sync(){
   const selection=MG.modelSelection();
   heading.textContent=text('模型筛选','Model filter');
   summary.title=text('适用于全页榜单和图表','Applies to the leaderboard and all charts');
   models.sync(selection.view);effort.sync(selection.effort);
   effortChoices.hidden=selection.effort!=='custom';custom.hidden=selection.view!=='custom';
   effortChoices.setAttribute('aria-label',text('自选推理档位','Custom reasoning efforts'));
   for(const [id,{input,caption}] of effortChecks){
    input.checked=selection.effortIds.has(id);
    caption.textContent=id==='unlabelled'?text('未标注','Unlabelled'):id==='xhigh'?'XHigh':id[0].toUpperCase()+id.slice(1);
   }
   const query=search.value.trim().toLowerCase(),words=query.split(/\s+/).filter(Boolean);
   search.placeholder=text('搜索模型或厂商','Search models or providers');search.setAttribute('aria-label',search.placeholder);
   all.textContent=query?text('全选结果','Select results'):text('全选','Select all');
   clear.textContent=query?text('取消所选结果','Clear results'):text('清空','Clear');
   for(const [brand,group] of groups){
    for(const {model,label,input} of group.items){
     const key=(brand+' '+model.id+' '+MG.fullModelLabel(model)+' '+model.label).toLowerCase();
     label.hidden=!words.every(word=>key.includes(word));input.checked=selection.custom.has(model.id);
    }
    const visible=shown(group.items),checked=visible.filter(id=>selection.custom.has(id)).length;
    group.fieldset.hidden=visible.length===0;group.input.checked=visible.length>0&&checked===visible.length;
    group.input.indeterminate=checked>0&&checked<visible.length;
   }
   for(const column of list.children)column.hidden=[...column.children].every(group=>group.hidden);
   const visible=shownModels();
   all.disabled=!visible.some(id=>!selection.custom.has(id));clear.disabled=!visible.some(id=>selection.custom.has(id));
   noMatches.hidden=visible.length>0;noMatches.textContent=text('没有匹配的模型。','No matching models.');
   empty.hidden=selection.ids.size>0;empty.textContent=text('没有符合当前筛选的配置。','No configurations match the current filters.');
   count.textContent=`${selection.ids.size}/${MG.filterModels.length}`;
   count.setAttribute('aria-label',text(`显示 ${selection.ids.size} / ${MG.filterModels.length} 个配置`,
    `Showing ${selection.ids.size} of ${MG.filterModels.length} configurations`));
  }
  summary.append(heading,count);body.append(models.section,effort.section,custom);panel.append(summary,body);
  const nav=document.querySelector('.topbar .nav');
  const languageSwitch=nav?.querySelector('.language-switch');
  if(languageSwitch)languageSwitch.before(panel);else if(nav)nav.append(panel);else el('leaderboard').before(panel);
  el('leaderboard').querySelector('.panel-head').after(empty);
  document.addEventListener('pointerdown',event=>{
   if(panel.open&&!panel.contains(event.target))panel.open=false;
  });
  panel.addEventListener('keydown',event=>{
   if(event.key==='Escape'&&panel.open){event.preventDefault();panel.open=false;summary.focus()}
  });
  window.addEventListener('mg:updated',sync);sync();
 }
 mountModelFilter();
 function scoreReadout(node,metric,text,interval,tooltip=node){
  const status=metric.value==null?window.MGResearchPreview?.categoryStatus?.(metric.state,state.lang):null;
  node.textContent=status?status.text:text;
  if(metric.state!=='not-tested')tooltip.title=interval;
  else tooltip.removeAttribute('title');
  if(status){node.dataset.researchCategoryState=metric.state;node.setAttribute('aria-label',status.label)}
  return status?status.label:text;
 }
 function researchLabel(element,axis,weighted){
  element.dataset.original='';
  element.dataset.researchScoreLabel=axis;
  element.textContent=research.label(axis,state.lang,weighted);
 }
 function editionCharts(){
  Object.entries(d.chart_scenes||{}).forEach(([id,scene])=>{
   const groups=el(id);if(!groups)return;
   const chart=groups.parentElement,axis=id==='gap-groups'?scene.axis:scene;
   chart.style.setProperty('--score-zero',axis.zero+'%');
   chart.style.setProperty('--score-grid-step',(axis.ticks[1].position-axis.ticks[0].position)+'%');
   const labels=chart.querySelector('.score-x-axis');labels.replaceChildren(...axis.ticks.map(t=>{const n=node('span',t.label);n.style.left=t.position+'%';return n}));
   if(id==='gap-groups'){
    scene.tables.forEach(t=>t.rows.forEach(row=>{
     const group=[...groups.children].find(n=>n.dataset.model===row.model_id);if(!group)return;
     const metric=group.querySelector('[data-display-mode="'+t.id+'"]'),track=metric.querySelector('.gap-track');
     let bar=track.querySelector('.gap-bar');
     if(row.plot){if(!bar){bar=node('span',null,'gap-bar gap-'+t.id.toLowerCase());track.append(bar)}bar.dataset.model=row.model_id;bar.dataset.gapMetric=t.id;bar.dataset.gapValue=row.value;bar.style.left=row.plot.left+'%';bar.style.width=row.plot.width+'%'}else if(bar)bar.remove();
     const value=metric.querySelector('.gap-value');value.textContent=row.display;value.setAttribute('aria-label',t.id+' '+row.display);
    }));return;
   }
   Object.entries(scene.bars).forEach(([mid,modes])=>{
    const group=[...groups.children].find(n=>n.dataset.model===mid);if(!group)return;
    const spoken=[];
    Object.entries(modes).forEach(([mode,value])=>{
     const row=group.querySelector('.metric-bar-row[data-score-mode="'+mode+'"]'),bar=row.querySelector('.score-bar'),readout=row.querySelector('.chart-value');
     bar.dataset.score=value.value??'';bar.style.left=value.left+'%';bar.style.width=value.width+'%';
     spoken.push(scoreReadout(readout,value,value.text,value.interval));
    });
    const model=[...d.models,...(d.local_open_models||[])].find(m=>m.id===mid);group.setAttribute('aria-label',model.label+' · '+['MC','RMC','SMC'].map((name,i)=>name+' '+spoken[i]).join('，'));
   });
  });
 }
 editionCharts();
 function renderView(key,render){const value=displayKey('overall');if(renderedViews.get(key)!==value){render();renderedViews.set(key,value)}}
 const sortDefaults={...Object.fromEntries(d.policy.groups.map(g=>[g.id,MG.presentationDefaultScore])),gap:'RG',rates:'reliability'};
 const sortChoices={...Object.fromEntries(d.policy.groups.map(g=>[g.id,d.score_modes])),gap:['RG','DG'],rates:['reliability','attainment']};
 const chartSort={...sortDefaults};
 function syncSorts(){
  const q=new URLSearchParams(location.search);
  const requested=q.get('category');
  category=categories.some(group=>group.id===requested)?requested:categories[0].id;
  Object.keys(sortDefaults).forEach(key=>{const value=q.get('sort-'+key);chartSort[key]=sortChoices[key].includes(value)?value:sortDefaults[key];document.querySelectorAll('[data-chart-sort="'+key+'"]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.sortValue===chartSort[key])))});
 }
 function orderedModels(value,ascending=false,key='overall'){
  return visibleModels(key).sort((a,b)=>{const x=value(a),y=value(b);if(x==null||y==null)return x==null?(y==null?compareModelOrder(a,b):1):-1;return (ascending?x-y:y-x)||compareModelOrder(a,b)});
 }
 function orderChart(id,models,leaders=[]){
  const chart=el(id);if(!chart)return;
  const rows=new Map([...chart.children].map(row=>[row.dataset.model,row])),ids=new Set(models.map(model=>model.id));
  const bars=d.chart_scenes?.[id]?.bars;
  const leadingIds=new Set(leaders);
  rows.forEach((row,modelId)=>{
   const hidden=!ids.has(modelId);if(row.hidden!==hidden)row.hidden=hidden;
   row.classList.toggle('rank-leader',leadingIds.has(modelId));
   MG.markDelivery(row,modelId);
   const values=bars?.[modelId];
   if(row.hasAttribute('data-delivery-gap')&&values&&!Object.values(values).some(bar=>bar.width>0)){
    const label=row.querySelector('.chart-model');
    if(label&&!label.querySelector('.delivery-stripe-mark'))MG.appendDeliveryBadge(label,modelId);
   }
  });
  let previous=null;
  models.forEach(model=>{
   const row=rows.get(model.id),next=previous?previous.nextElementSibling:chart.firstElementChild;
   if(row!==next)chart.insertBefore(row,next);previous=row;
   if(id==='chart-groups'||!model.snapshot) return;
   const name=row.querySelector('.chart-model > div > :is(span,a), .gap-model-label > div > span');
   if(name&&!name.querySelector('.model-snapshot')){
    name.textContent=MG.compactModelLabel(model);MG.appendModelSnapshot(name,model);
   }
  });
 }
 function auxiliaryCharts(){
  const gap=Object.fromEntries(d.gap_diagnostics.tables.find(t=>t.id===chartSort.gap).rows.map(r=>[r.model_id,r.value]));
  orderChart('gap-groups',orderedModels(m=>gap[m.id]==null?null:Math.abs(gap[m.id]),true,'gap'));
  const metric=chartSort.rates,field=metric==='reliability'?'observed':'confirmed';
  const rate=m=>m?.content_rates?.metrics[metric][field]??null;
  const rates=orderedModels(rate,false,'rates');
  orderChart('rate-groups',rates,rate(rates[0])!=null?[rates[0].id]:[]);
 }
 let category=new URLSearchParams(location.search).get('category');
 if(!categories.some(g=>g.id===category))category=categories[0].id;
 function modelLink(m,score=state.score){
  if(m.local_component_only)return node('span',m.label,'model-name');
  const target='models/'+m.id+'/index.html';
  const a=node('a',MG.compactModelLabel(m),'model-name');a.href=href(m.local_score_download?target+'?score='+score:target);
  if(m.local_score_download&&!document.querySelector('meta[name="math-gauge-model-details"]'))return a;
  const u=new URL(a.href);u.searchParams.set('score',score);a.href=u.href;
  return a;
 }
 function modelIdentity(model){
  const link=modelLink(model),icon=node('img',null,'provider-logo');
  icon.src=model.logo.data_url;icon.alt='';
  const copy=node('div',null,'board-model-copy');
  const name=node('span',MG.compactModelLabel(model),'board-model-label');
  MG.appendModelSnapshot(name,model);copy.append(name);
  link.classList.add('board-model-link');
  link.setAttribute('aria-label',MG.fullModelLabel(model));
  link.replaceChildren(icon,copy);
  return {link,copy};
 }
 function mountManuscriptCoverage(){
  const board=el('research-initiative');
  const table=board?.querySelector('.initiative-table tbody');
  const summary=board?.querySelector(':scope > summary small');
  if(!table||!summary)return;
  const update=JSON.parse(el('manuscript-observation-addenda')?.textContent??'null');
  const adopted=new Map((update?.edition===d.benchmark_version?update.models:[]).map(row=>[row.id,row]));
  const recorded=new Set([...(d.manuscript_observations?.models??[]).map(model=>model.id),...adopted.keys()]);
  const chart=el('initiative-chart-groups');
  const axis=chart?.previousElementSibling;
  const pending=[];
  const labels=[];
  const identity=(model,className)=>{
   const name=node('span',null,className),icon=node('img'),link=modelLink(model);
   link.classList.remove('model-name');
   icon.src=model.logo.data_url;icon.alt='';
   MG.appendModelSnapshot(link,model);
   name.append(icon,link);labels.push(link);
   return name;
  };
  const countValue=(item,selector)=>Number.parseInt(item.querySelector(selector).textContent,10);
  for(const model of d.models.filter(model=>model.presentation_eligibility?.ranked!==false).sort(compareModelOrder)){
   const observation=adopted.get(model.id);
   if(!observation&&recorded.has(model.id))continue;
   const row=node('tr');
   row.dataset.modelNote=model.id;
   row.insertCell().append(identity(model,'initiative-model'));
   row.append(node('td',observation?String(observation.groups):'—','initiative-count'));
   const status=row.insertCell();
   table.append(row);
   if(!observation){pending.push(status);continue}
   const coverage=observation.reviewed+'/'+observation.planned;
   status.textContent=coverage;
   if(!chart)continue;
   const entry=node('div',null,'initiative-bar-group'),description=node('div');
   const head=identity(model,'initiative-chart-model'),tag=node('small');
   description.append(head.lastChild,tag);head.append(description);
   entry.dataset.modelNote=model.id;
   entry.style.setProperty('--model-color',model.theme.color);
   const reading=node('div',null,'initiative-metric-row'),track=node('div',null,'bar-track');
   const bar=node('span',null,'initiative-bar'),value=node('span',String(observation.groups),'initiative-value');
   for(const [lang,label] of [['zh','组'],['en',observation.groups===1?'group':'groups']]){
    const unit=node('small',label);
    unit.dataset.langContent=lang;unit.hidden=lang!==state.lang;value.append(unit);
   }
   bar.setAttribute('aria-hidden','true');track.append(bar);reading.append(track,value);
   entry.append(head,reading);chart.append(entry);
   labels.push({tag,coverage});
  }
  if(chart&&axis&&adopted.size){
   const entries=[...chart.children].sort((a,b)=>countValue(b,'.initiative-value')-countValue(a,'.initiative-value'));
   const maximum=Math.max(1,countValue(entries[0],'.initiative-value'));
   const step=Math.ceil(maximum/6),end=Math.ceil(maximum/step)*step;
   const ticks=Array.from({length:end/step+1},(_,i)=>{
    const tick=node('span',String(i*step));
    tick.style.left=i*step/end*100+'%';
    return tick;
   });
   axis.replaceChildren(...ticks);
   chart.parentElement.style.setProperty('--score-grid-step',step/end*100+'%');
   for(const entry of entries){
    entry.querySelector('.initiative-bar').style.width=countValue(entry,'.initiative-value')/end*100+'%';
    chart.append(entry);
   }
   const scored=[...table.rows].filter(row=>!Number.isNaN(countValue(row,'.initiative-count')));
   const firstPending=[...table.rows].find(row=>Number.isNaN(countValue(row,'.initiative-count')));
   for(const row of scored.sort((a,b)=>countValue(b,'.initiative-count')-countValue(a,'.initiative-count')))
    table.insertBefore(row,firstPending??null);
  }
  window.addEventListener('mg:updated',()=>{
   const english=state.lang==='en',models=visibleModels();
   const observed=models.filter(model=>recorded.has(model.id)).length;
   const count=observed+'/'+models.length;
   summary.textContent=english?'Manuscript observations · '+count+' with records':'手稿首答观察 · '+count+' 个配置有记录';
   for(const status of pending)status.textContent=english?'Review pending':'待专项复核';
   for(const label of labels){
    if(label.tag)label.tag.textContent=(english?'Reviewed manuscripts ':'已审手稿 ')+label.coverage;
    else if(label.href)label.href=href(label.href);
   }
  });
 }
 function linkOverallChart(models){
  const byId=new Map(models.map(model=>[model.id,model]));
  for(const row of el('chart-groups').children){
   const model=byId.get(row.dataset.model),label=row.querySelector('.chart-model');
   if(model&&label)label.replaceChildren(modelIdentity(model).link);
  }
 }
 function ranking(){
  const b=el('ranking-body');b.replaceChildren();
  document.querySelectorAll('#ranking thead [data-display-mode]').forEach(cell=>cell.classList.toggle('primary-score',cell.dataset.displayMode===state.score));
  const visible=MG.filterEnabled?MG.filterModels:visibleModels();
  const partial=model=>model.answer_delivery?.source_version==='native-claude-code-partial-proofs/1.4.0'&&!model.ranking_complete;
  const ranked=rankedScores(visible.filter(model=>!partial(model)));
  const archived=rankedScores(visible.filter(partial)).map(({model})=>({model,place:null}));
  const shown=[...ranked,...archived].filter(({model})=>MG.modelVisible(model.id));
  const leadingPlace=shown.find(({place})=>place!=null)?.place;
  shown.forEach(({model:m,place})=>{
   const row=b.insertRow();row.style.setProperty('--model-ink',m.theme.ink);row.insertCell().append(node('span',place==null?'—':String(place),'rank'+(place===1?' first':'')));
   row.classList.toggle('rank-leader',place!=null&&place===leadingPlace);
   const wrap=node('div',null,'model'),{link:name,copy:text}=modelIdentity(m);
   wrap.append(name);MG.appendDeliveryBadge(wrap,m.id);row.insertCell().append(wrap);
   if(d.active_score){
    const report=result(m),coverage=report.replacement_coverage,open=report.metrics.open_problems.coverage;
    const pending=[],en=state.lang==='en';
    if(coverage.adjudicated<coverage.planned)pending.push(
     `${en?'Reviewed replacements':'已审替换题'} ${coverage.adjudicated}/${coverage.planned}`);
    if(open.adjudicated<open.planned)pending.push(
     `${en?'Open proofs':'开放证明'} ${open.adjudicated}/${open.planned}`);
    if(pending.length)text.append(node('div',pending.join(' · '),'scope-fixed'));
   }
   row.insertCell().append(node('span',harnessName(m),'harness-name'));row.cells[2].className='harness-cell';
   text.append(node('span',harnessName(m),'mobile-harness'));
   if(!submissionBoard){
    text.append(node('span','交卷 '+deliveryLabel(m),'mobile-delivery'));
    const delivery=row.insertCell();delivery.className='numeric delivery-cell';delivery.textContent=deliveryLabel(m);
    delivery.title=d.benchmark_version==='1.4.1'
    ?(state.lang==='en'?'Normal / collected / total deliveries':'主动交卷／催收交卷／总卷数')
    :'主动交卷／强收有内容／总初答题数';
    const deliveryNote=m.answer_delivery?.status_note?.[state.lang==='en'?'en':'zh'];
    if(deliveryNote&&(!/^1\.4\.[01]$/.test(d.benchmark_version)||m.fully_evaluated!==true)){
     text.append(node('div',deliveryNote,'scope-fixed'));
     delivery.title+=' · '+deliveryNote;
    }
   }
   d.display_score_modes.forEach(mode=>{
    const cell=row.insertCell(),report=result(m,state.condition,mode.id);
    cell.dataset.displayMode=mode.id;cell.className='numeric score-cell'+(mode.id===state.score?' primary-score':'');
    cell.append(node('span',f(headline(report)),'score-number'));
    if(d.active_score){
     const score=report.metrics.earned;
     cell.title=(state.lang==='en'?'Overall score interval ':'总分区间 ')+f(score.lower)+'–'+f(score.upper)+' / '+score.active_capacity;
    }
   });
   const a=node('a','详细评测 →','record-link');a.href=name.href;a.setAttribute('aria-label',MG.fullModelLabel(m)+' 详细评测');row.insertCell().append(a);
  });
 }
 function firstSubmissionRanking(){
  if(!submissionBoard)return;
  const en=state.lang==='en',label=(zh,english)=>en?english:zh;
  let section=el('first-submission');
  if(!section){
   section=node('section',null,'panel');section.id='first-submission';
   section.setAttribute('aria-labelledby','first-submission-title');
   const main=el('leaderboard').parentElement;
   main.insertBefore(section,main.querySelector(':scope > footer'));
   if(location.hash==='#'+section.id)requestAnimationFrame(()=>section.scrollIntoView({block:'start'}));
  }
  const title=node('h2',label('一次交卷成功率','First-attempt submission rate'));title.id='first-submission-title';
  const planned=submissionBoard.planned;
  const description=node('p',label(
   `每个配置 ${planned} 次规定交付，统计首次有效作答在原预算内交卷的比例。仅为补齐计时而重跑，按原交卷状态计。`,
   `${planned} required submissions per configuration. The rate counts first effective attempts that submitted within budget. Timing-only reruns use the original delivery outcome.`),'panel-desc');
  const head=node('div',null,'panel-head'),copy=node('div');copy.append(title,description);head.append(copy);
  const chart=node('figure',null,'score-figure first-submission-chart');
  chart.setAttribute('aria-labelledby',title.id);
  const headings=node('div',null,'first-submission-columns first-submission-head');
  const scale=node('div',null,'first-submission-scale');scale.setAttribute('aria-hidden','true');
  scale.append(...['0%','50%','100%'].map(tick=>node('span',tick)));
  headings.append(node('span',label('模型','Model'),'first-submission-model'),scale,
   node('span',label('一次交卷率','First-attempt rate'),'first-submission-value'),
   node('span',label('主动／催收／总卷数','Normal / Collected / Total'),'first-submission-tally'));
  const models=new Map(visibleModels().map(model=>[model.id,model]));
  const rates=submissionBoard.models.filter(row=>models.has(row.model_id))
   .sort((a,b)=>b.lower-a.lower||b.upper-a.upper||compareModelOrder(models.get(a.model_id),models.get(b.model_id)));
  const leadingRate=rates[0]?.lower;
  const rateFormat=new Intl.NumberFormat(en?'en':'zh-CN',{style:'percent',maximumFractionDigits:2});
  const percent=value=>rateFormat.format(value/100);
  const list=node('ul',null,'first-submission-rows');list.setAttribute('role','list');
  for(const rate of rates){
   const model=models.get(rate.model_id),item=node('li',null,'first-submission-columns first-submission-row');
   if(rate.lower===leadingRate)item.classList.add('rank-leader');
   MG.markDelivery(item,model.id);
   item.style.setProperty('--model-color',model.theme.color);
   const {link}=modelIdentity(model);
   link.classList.add('first-submission-model');
   const destination=new URL(link.href);destination.hash='model-delivery';link.href=destination.href;
   const track=node('div',null,'first-submission-track');track.setAttribute('aria-hidden','true');
   const fill=node('span',null,'first-submission-fill');fill.style.width=rate.lower+'%';track.append(fill);
   if(rate.unknown){
    const interval=node('span',null,'first-submission-interval');
    interval.style.insetInlineStart=rate.lower+'%';interval.style.width=(rate.upper-rate.lower)+'%';track.append(interval);
   }
   const value=node('span',rate.exact==null?`${percent(rate.lower)}–${percent(rate.upper)}`:percent(rate.exact),'first-submission-value');
   value.title=`${rate.successful}${rate.unknown?'–'+(rate.successful+rate.unknown):''} / ${planned}`;
   const delivered=model.answer_delivery;
   const tally=node('span',`${delivered.active_final} / ${delivered.collected_final??0} / ${planned}`,'first-submission-tally');
   tally.title=label('主动交卷／催收交卷／总卷数','Normal finals / collected finals / prescribed submissions');
   item.append(link,track,value,tally);list.append(item);
  }
  chart.append(headings,list);
  if(rates.some(rate=>rate.unknown))chart.append(node('figcaption',label(
   '浅色区间表示待核实的交付，排序按已确认的下限。',
   'The lighter segment marks unresolved deliveries. Ranking uses the confirmed lower bound.'),'chart-note'));
  section.replaceChildren(head,chart);
  section.hidden=!rates.length;
 }
 function categoryRanking(){
  d.category_leaderboards.forEach(g=>{
   const byId=Object.fromEntries(visibleModels(g.id).map(m=>[m.id,m]));
   const score=chartSort[g.id],key='category-'+g.id,value=displayKey(g.id,score);
   if(renderedViews.get(key)===value)return;
   renderedViews.set(key,value);
   const grouped=research?.id===g.id,parts=grouped?['item',...research.axes]:['item'];
   const showOpenProofProgress=g.id==='open_problems'&&openProofTasks>0;
   const t=table('category-ranking-'+g.id,['#','模型',...(categoryHarness?['Harness']:[])],[]);
   const header=t.tHead.rows[0];
   if(categoryHarness)header.cells[2].className='category-harness';
   let modeHeader=header;
   if(grouped){
    t.classList.add('research-score-table');
    t.parentElement.tabIndex=0;
    t.parentElement.setAttribute('aria-labelledby','category-tab-'+g.id);
    t.parentElement.setAttribute('role','region');
    for(const cell of header.cells)cell.rowSpan=2;
    for(const axis of parts){
     const cell=node('th');cell.id='research-score-'+axis;
     cell.colSpan=d.display_score_modes.length;cell.dataset.researchScoreGroup='';
     researchLabel(cell,axis,true);header.append(cell);
    }
    modeHeader=t.tHead.insertRow();
   }
   for(const axis of parts)for(const mode of d.display_score_modes){
    const cell=node('th',mode.abbreviation);cell.scope='col';cell.dataset.displayMode=mode.id;
    if(grouped){
     cell.id='research-score-'+axis+'-'+mode.id;cell.className='research-score-mode';
     if(axis==='item'&&mode.id===score)cell.setAttribute('aria-sort','descending');
    }
    modeHeader.append(cell);
   }
   if(showOpenProofProgress){
    const cell=node('th',null,'numeric');cell.scope='col';cell.dataset.original='';
    for(const [lang,label,help] of [
     ['zh','实质推进','统计进展达到 2 级及以上的题数。≥ 表示尚有题目未审核。'],
     ['en','Substantial progress','Counts tasks with reviewed progress at level 2 or higher. ≥ indicates incomplete review.'],
    ]){
     const content=node('span',label);
     content.dataset.langContent=lang;content.hidden=state.lang!==lang;content.title=help;
     cell.append(content);
    }
    modeHeader.append(cell);
   }
   const views=Object.fromEntries(d.score_modes.map(mode=>[mode,Object.fromEntries(g.views[mode].map(r=>[r.model_id,r]))]));
   const items=g.views[score].filter(item=>byId[item.model_id]);
   const chartModels=scoreChartModels(items.map(item=>byId[item.model_id]));
   const chartRank=chartModels.find(model=>views[score][model.id].rank!=null);
   const chartLeaders=chartRank?chartModels.filter(model=>views[score][model.id].rank===views[score][chartRank.id].rank):[];
   orderChart('category-chart-groups-'+g.id,chartModels,chartLeaders.map(model=>model.id));
   const leadingRank=items.find(item=>item.rank!=null)?.rank;
   items.forEach(item=>{
    const m=byId[item.model_id],r=t.tBodies[0].insertRow();r.insertCell().textContent=item.rank??'—';
    const modelCell=r.insertCell(),name=modelLink(m,score);
    MG.appendModelSnapshot(name,m);
    if(m.snapshot)name.setAttribute('aria-label',MG.fullModelLabel(m));
    modelCell.append(name);MG.appendDeliveryBadge(modelCell,m.id);
    r.classList.toggle('rank-leader',item.rank!=null&&item.rank===leadingRank);
    if(categoryHarness){const harness=r.insertCell();harness.className='category-harness';harness.textContent=harnessName(m);}
    for(const axis of parts)for(const mode of d.display_score_modes){
     const v=grouped?research.metric(m.id,mode.abbreviation,axis):views[mode.id][m.id],c=r.insertCell();
     c.dataset.displayMode=mode.id;c.className='numeric score-cell'+(axis==='item'&&mode.id===score?' primary-score':'');
     if(grouped)c.setAttribute('headers','research-score-'+axis+' research-score-'+axis+'-'+mode.id);
     if(v.value<0)c.classList.add('negative');
     const text=node('span',null,'score-number');scoreReadout(text,v,f(v.value),v.lower==null?'':'完整分区间 '+f(v.lower)+'–'+f(v.upper),c);c.append(text);
    }
    if(showOpenProofProgress){
     const cell=r.insertCell();cell.className='numeric';cell.textContent=openProofProgress.get(m.id)??'—';
    }
   });
  });
  selectCategory(category,false);
 }
 function selectCategory(id,updateUrl=true){
  category=id;
  categories.forEach(g=>{const selected=g.id===id,b=el('category-tab-'+g.id);b.setAttribute('aria-selected',String(selected));b.tabIndex=selected?0:-1;el('category-panel-'+g.id).hidden=!selected});
  if(updateUrl){const u=new URL(location.href);u.searchParams.set('category',id);u.hash='category-leaderboards';history.replaceState(null,'',u);window.dispatchEvent(new CustomEvent('mg:updated',{detail:{rendered:false}}))}
 }
 function bindSectionNavigation(){
  const navigation=document.querySelector('[data-section-navigation]');
  if(!navigation||d.benchmark_version!=='1.4.1')return;
  const destinations=new Map([...navigation.querySelectorAll('a')].map(link=>{
   const url=new URL(link.href);
   return [link,{hash:url.hash,category:url.searchParams.get('category')}];
  }));
  function updateLinks(){
   const currentHash=location.hash||'#leaderboard';
   for(const [link,target] of destinations){
    const url=new URL(location.href);
    url.hash=target.hash;
    if(target.category)url.searchParams.set('category',target.category);
    link.href=url.href;
    if(currentHash===target.hash&&(!target.category||category===target.category))link.setAttribute('aria-current','location');
    else link.removeAttribute('aria-current');
   }
  }
  function openLinkedSection(){
   if(![...destinations.values()].some(target=>target.hash===location.hash))return;
   const target=el(location.hash.slice(1));
   if(target?.tagName==='DETAILS')target.open=true;
   target?.scrollIntoView({block:'start'});
  }
  document.addEventListener('click',event=>{
   for(const menu of navigation.querySelectorAll('details[open]')){
    if(!menu.contains(event.target))menu.open=false;
   }
  });
  navigation.addEventListener('keydown',event=>{
   const menu=event.target.closest('details[open]');
   if(event.key!=='Escape'||!menu)return;
   menu.open=false;
   menu.querySelector('summary').focus();
  });
  navigation.addEventListener('click',event=>{
   const link=event.target.closest('a'),target=destinations.get(link);
   if(!target||event.button!==0||event.metaKey||event.ctrlKey||event.shiftKey||event.altKey)return;
   const menu=link.closest('details');
   if(menu)menu.open=false;
   if(target.category){
    event.preventDefault();
    if(link.href!==location.href)history.pushState(null,'',link.href);
    selectCategory(target.category,false);
    window.dispatchEvent(new CustomEvent('mg:updated',{detail:{rendered:false}}));
    el('category-tab-'+target.category).focus({preventScroll:true});
    openLinkedSection();
   }else if(target.hash===location.hash)openLinkedSection();
  });
  window.addEventListener('mg:updated',updateLinks);
  window.addEventListener('hashchange',()=>{
   updateLinks();
   openLinkedSection();
  });
  window.addEventListener('mg:edition-ready',()=>requestAnimationFrame(openLinkedSection),{once:true});
  updateLinks();
  navigation.hidden=false;
  const masthead=navigation.closest('[data-section-masthead]');
  if(masthead){
   const measure=()=>document.body.style.setProperty('--masthead-offset',`${masthead.offsetHeight+12}px`);
   measure();
   if(typeof ResizeObserver==='function')new ResizeObserver(measure).observe(masthead);
  }
 }
 categories.forEach((g,i)=>{
  const b=el('category-tab-'+g.id);b.onclick=()=>selectCategory(g.id);
  b.onkeydown=e=>{let index;if(e.key==='ArrowRight')index=(i+1)%categories.length;else if(e.key==='ArrowLeft')index=(i+categories.length-1)%categories.length;else if(e.key==='Home')index=0;else if(e.key==='End')index=categories.length-1;else return;e.preventDefault();const id=categories[index].id;selectCategory(id);el('category-tab-'+id).focus()};
 });
 document.querySelectorAll('[data-chart-sort]').forEach(button=>{
  button.onclick=()=>{
   const key=button.dataset.chartSort,value=button.dataset.sortValue;if(!sortChoices[key]?.includes(value))return;
   const u=new URL(location.href);u.searchParams.set('sort-'+key,value);history.replaceState(null,'',u);
   syncSorts();if(d.policy.groups.some(g=>g.id===key))categoryRanking();else auxiliaryCharts();
   MGI18n.apply(state.lang);
   window.dispatchEvent(new Event('mg:updated'));
  };
 });
 if(submissionBoard){
  document.querySelector('#ranking th.delivery-cell')?.remove();
  document.querySelector('#leaderboard .delivery-explanation')?.remove();
  document.querySelector('#leaderboard .run-conditions')?.remove();
  el('execution-anomalies')?.remove();
 }
 if(d.benchmark_version==='1.4.1')mountManuscriptCoverage();
 start(()=>{
  syncSorts();renderView('ranking',ranking);categoryRanking();auxiliaryCharts();
  const chartRank=rankedScores(scoreChartModels(visibleModels()));
  const chartModels=chartRank.map(({model})=>model);
  orderChart('chart-groups',chartModels,chartRank.filter(({place})=>place===1).map(({model})=>model.id));
  linkOverallChart(chartModels);
  const visibleIds=new Set(visibleModels().map(m=>m.id)),initiativeIds=new Set(visibleModels('initiative').map(m=>m.id));
  const harnessNotes=el('harness-notes');
  if(harnessNotes&&Array.isArray(d.harness_notes))harnessNotes.replaceChildren(...d.harness_notes
   .filter(note=>note.model_ids.some(id=>visibleIds.has(id)))
   .map(note=>{const p=node('p',note.marker+' '+note.text[state.lang==='en'?'en':'zh'],'panel-foot');p.dataset.harnessNote=note.marker;return p}));
  const historyIds=new Set([...d.models,...(d.pending_models||[]),...(d.partial_models||[])].map(m=>m.id));
  document.querySelectorAll('[data-model-note]').forEach(n=>{
   n.hidden=n.closest('.run-history-snapshot')?d.benchmark_version==='1.2.0'&&!historyIds.has(n.dataset.modelNote):!(n.closest('[data-board="initiative"]')?initiativeIds:visibleIds).has(n.dataset.modelNote);
  });
  const selected=modes[state.score];el('leaderboard-desc').textContent='公开＋私有 · 按'+selected.abbreviation+'排序 · 满分100';el('score-explanation').textContent={capability:'累计有效数学成果。',partial:'按有效成果计分，扣除错误、回退和误报。',strict:'整题及规定自查轨迹全部达标才计分。'}[state.score];
  el('downloads').replaceChildren(...visibleModels().sort(compareModelOrder).map(m=>{
   const a=node('a',m.snapshot?MG.compactModelLabel(m):short(m),'download-link');MG.appendModelSnapshot(a,m);
   a.append(' · JSON ↓');a.href=download(m);return a;
  }));
 });
 bindSectionNavigation();
 let firstSubmissionView;
 function updateFirstSubmission(){
  const key=JSON.stringify([state.lang,MG.modelSelection().key]);
  if(key===firstSubmissionView)return;
  firstSubmissionView=key;firstSubmissionRanking();
 }
 updateFirstSubmission();
 window.addEventListener('mg:updated',updateFirstSubmission);
})();
