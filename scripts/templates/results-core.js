/* Shared display state and formatting. All arithmetic stays in scoring.py. */
window.MG = (() => {
 const d=JSON.parse(document.getElementById('data').textContent), q=new URLSearchParams(location.search);
 const presentationDefaultScore='strict',presentationScoreOrder=['strict','partial','capability'];
 const scorePreference=(search,key='score')=>{const value=new URLSearchParams(search).get(key);return d.score_modes.includes(value)?value:presentationDefaultScore;};
 d.display_score_modes.sort((a,b)=>presentationScoreOrder.indexOf(a.id)-presentationScoreOrder.indexOf(b.id));
 const state={score:scorePreference(location.search),
  condition:d.default_attempt_condition,lang:q.get('lang')==='en'?'en':'zh'};
 const modes=Object.fromEntries(d.display_score_modes.map(m=>[m.id,m]));
 const el=id=>document.getElementById(id), f=v=>v==null?'—':Number(v).toFixed(2);
 const node=(tag,text,cls)=>{const n=document.createElement(tag);if(text!=null)n.textContent=text;if(cls)n.className=cls;return n};
 const compactModelLabel=model=>model.snapshot?(model.short_label||model.label):model.label;
 const fullModelLabel=model=>model.full_label&&model.snapshot?`${model.full_label} · ${model.snapshot}`:model.label;
 const labelEffort=label=>label.match(/\(([a-z]+)\)$/i)?.[1].toLowerCase();
 function appendModelSnapshot(element,model){
  if(!model?.snapshot)return;
  element.title=fullModelLabel(model);
  const snapshot=node('span',model.snapshot,'model-snapshot');
  const effort=model.full_label&&labelEffort(model.full_label);
  if(!effort){element.append(' ',snapshot);return;}
  const tags=node('span',null,'model-snapshot-stack');
  tags.append(node('span',effort,'model-effort'),' ',snapshot);
  element.append('\u00a0',tags);
 }
 const deliveryLegendId='delivery-stripe-label';
 const deliveryGaps=new Map();
 if(d.benchmark_version==='1.4.1'){
  for(const {id,answer_delivery:delivery} of d.models??[]){
   const {confirmed_nonnormal:nonnormal,collected_final:collected}=delivery??{};
   if(Number.isInteger(nonnormal)&&Number.isInteger(collected)&&nonnormal>collected)
    deliveryGaps.set(id,nonnormal-collected);
  }
 }
 function markDelivery(element,id){
  const missing=deliveryGaps.get(id);
  if(!missing)return;
  element.dataset.deliveryGap=String(missing);
  const refs=(element.getAttribute('aria-describedby')||'').split(/\s+/).filter(Boolean);
  if(!refs.includes(deliveryLegendId))element.setAttribute('aria-describedby',[...refs,deliveryLegendId].join(' '));
 }
 function appendDeliveryBadge(element,id){
  if(!deliveryGaps.has(id))return;
  const badge=node('span',null,'delivery-stripe-mark');
  badge.setAttribute('role','img');
  badge.setAttribute('aria-labelledby',deliveryLegendId);
  element.append(badge);
 }
 const edition=(window.MGEdition?.selected||d.benchmark_version||'').split('.').map(Number);
 const filterEnabled=!!el('leaderboard')&&(edition[0]>1||edition[0]===1&&edition[1]>=4);
 const filterKeys=['model-view','model-ids','model-effort'];
 const efforts=['minimal','low','medium','high','xhigh','max','ultra'];
 const pendingRetestPreview=model=>d.benchmark_version==='1.4.1'&&d.edition_status==='private-local-preview'&&
  model.evaluation_progress?.[d.default_attempt_condition]?.pending_neutral_revisions>0;
 const filterModels=filterEnabled?(d.models||[]).filter(model=>
  model.presentation_eligibility?.ranked!==false&&(model.ranking_complete===true||pendingRetestPreview(model))):[];
 function modelRelease(model){
  const gpt=model.id.match(/^(sol|astra|terra|luna)-(\d+(?:\.\d+)*)(?:-|$)/);
  const claude=model.id.match(/^claude-([a-z0-9-]+?)-(\d+(?:\.\d+)*)(?:-|$)/);
  const other=model.id.match(/^(gemini|kimi|deepseek)-v?(\d+(?:\.\d+)*)(?:-([a-z]+))?/);
  const release=gpt?['gpt',gpt[1],gpt[2]]:claude?['claude',claude[1],claude[2]]:
   other?[other[1],other[3]&&!efforts.includes(other[3])?other[3]:other[1],other[2]]:null;
  if(!release)return null;
  const [family,line,version]=release;
  return {family,line:family+'/'+line,major:Number(version.split('.')[0]),version:version.replace(/(?:\.0)+$/,'')};
 }
 const releases=new Map(filterModels.map(model=>[model.id,modelRelease(model)]));
 const effortById=new Map(filterModels.map(model=>{
  const suffix=model.id.split('-').at(-1);
  const effort=labelEffort(model.full_label||model.label);
  return [model.id,efforts.includes(suffix)?suffix:efforts.includes(effort)?effort:null];
 }));
 const effortChoices=efforts.filter(effort=>[...effortById.values()].includes(effort));
 if([...effortById.values()].includes(null))effortChoices.push('unlabelled');
 const currentMajors=new Map(),lineVersions=new Map(),highestByRelease=new Map();
 const effortSeries=(id,effort)=>effort&&id.endsWith('-'+effort)?id.slice(0,-effort.length-1):id;
 for(const model of filterModels){
  const release=releases.get(model.id),effort=effortById.get(model.id);
  if(release){
   currentMajors.set(release.family,Math.max(currentMajors.get(release.family)??0,release.major));
   if(!lineVersions.has(release.line))lineVersions.set(release.line,new Set());
   lineVersions.get(release.line).add(release.version);
  }
  const name=effortSeries(model.id,effort);
  const level=efforts.indexOf(effort);
  highestByRelease.set(name,Math.max(highestByRelease.get(name)??-1,level));
 }
 const recentVersions=new Map([...lineVersions].map(([line,versions])=>[line,
  [...versions].sort((left,right)=>right.localeCompare(left,'en',{numeric:true})).slice(0,2)]));
 const recentIds=new Set(filterModels.filter(model=>{
  const release=releases.get(model.id);
  return !release||release.major===currentMajors.get(release.family)&&recentVersions.get(release.line).includes(release.version);
 }).map(model=>model.id));
 let filterSearch,filterState;
 function modelSelection(){
  if(filterSearch===location.search&&filterState)return filterState;
  filterSearch=location.search;
  const params=new URLSearchParams(filterSearch);
  const view=['all','custom'].includes(params.get('model-view'))?params.get('model-view'):'recent';
  const rawEffort=params.get('model-effort');
  const effortIds=new Set(rawEffort?.split(',').filter(id=>effortChoices.includes(id)));
  const effort=rawEffort==='highest'?'highest':rawEffort===''||effortIds.size?'custom':'all';
  if(effort!=='custom')effortChoices.forEach(id=>effortIds.add(id));
  const custom=params.has('model-ids')?new Set(params.get('model-ids').split(',')):recentIds;
  const scope=filterModels.filter(model=>view==='all'||(view==='recent'?recentIds:custom).has(model.id));
  const ids=new Set(scope.filter(model=>{
   const level=effortById.get(model.id);
   if(effort==='highest'){
    const name=effortSeries(model.id,level);
    return efforts.indexOf(level)===highestByRelease.get(name);
   }
   return effortIds.has(level??'unlabelled');
  }).map(model=>model.id));
  filterState={view,effort,effortIds,custom,scope,ids,key:[...ids].join(',')};
  return filterState;
 }
 const modelVisible=id=>!filterEnabled||modelSelection().ids.has(id);
 const result=(m,c=state.condition,mode=state.score)=>mode==='partial'?(c==='single_attempt'?m.combined:m.retry.combined):m[mode][c];
 const headline=r=>r.display_exact_only?r.metrics.earned.exact:(r.metrics.earned.confirmed??r.metrics.earned.exact);
 const displayOrders=new Map([...(d.models||[]),...(d.profile_models||[]),...(d.pending_models||[]),...(d.partial_models||[])]
  .filter(model=>Number.isInteger(model.display_order)).map(model=>[model.id,model.display_order]));
 function compareModelOrder(a,b){
  const x=typeof a==='string'?a:a.id,y=typeof b==='string'?b:b.id;
  const i=displayOrders.get(x)??a.display_order??Infinity,j=displayOrders.get(y)??b.display_order??Infinity;
  return i===j?x.localeCompare(y,'en'):i-j;
 }
 function publishedScore(model,mode) {
  if(Object.hasOwn(model.ranking_values||{},mode))return model.ranking_values[mode];
  const value=headline(result(model,state.condition,mode));
  return value==null?null:Math.round(Number(value.toFixed(2))*100);
 }
 const completeScores=(model,primary=state.score)=>Array.isArray(model.ranking_complete_modes)?
  model.ranking_complete_modes.includes(primary)&&publishedScore(model,primary)!=null:
  model.ranking_complete!==false&&presentationScoreOrder.every(mode=>publishedScore(model,mode)!=null);
 function comparePublishedScores(a,b,primary){
  const order=[primary,...presentationScoreOrder.filter(mode=>mode!==primary)];
  for(const mode of order){
   const x=publishedScore(a,mode),y=publishedScore(b,mode);
   if(x===y)continue;
   if(x==null)return 1;
   if(y==null)return -1;
   return y-x;
  }
  return 0;
 }
 function compareScores(a,b,primary=state.score){
  return comparePublishedScores(a,b,primary)||Number(completeScores(b,primary))-Number(completeScores(a,primary))||compareModelOrder(a,b);
 }
 function rankedScores(models,primary=state.score){
  let previous=null,place=0;
  return [...models].sort((a,b)=>compareScores(a,b,primary)).map((model,index)=>{
   const key=completeScores(model,primary)?presentationScoreOrder.map(mode=>publishedScore(model,mode)).join('/'):null;
   if(key===null||key!==previous)place=index+1;
   previous=key;
   return {model,place:publishedScore(model,primary)==null?null:place};
  });
 }
 const knownValue=v=>v.display_exact_only?v.exact:v.exact??((v.coverage.adjudicated>0||v.confirmed)?v.confirmed:null);
 const short=m=>m.snapshot?m.label:m.short_label||(m.id.startsWith('terra')?'Terra':m.id.startsWith('deepseek')?'DeepSeek':m.id.startsWith('gemini')?'Gemini':m.label);
 const conditionLabel=()=> '规则允许的最终成绩';
 function table(id,headers,rows){const t=el(id);t.replaceChildren();const h=t.createTHead().insertRow();headers.forEach(s=>{const c=node('th',s);c.scope='col';h.append(c)});const b=t.createTBody();rows.forEach(v=>{const r=b.insertRow();v.forEach(s=>{const c=r.insertCell();if(s instanceof Node)c.append(s);else c.textContent=s;if(typeof s==='string'&&s.startsWith('-'))c.className='negative'})});return t}
 function points(m,id,weight){
  const r=result(m),v=r.contributions[id],leaf=d.policy.subcategories.find(c=>c.id===id);
  if(leaf?.status==='under_construction')return '—';
  const value=knownValue(v);
  return value==null?'—':f(value)+'/'+weight;
 }
 function localModelReport(url){
  if(!/^1\.4\.[01]$/.test(d.benchmark_version)||url.origin!==location.origin||document.querySelector('meta[name="math-gauge-model-details"]'))return null;
  const id=url.pathname.match(/(?:^|\/)models\/([a-z0-9.-]+)\/(?:index\.html)?$/)?.[1];
  const model=id&&d.models.find(item=>item.id===id&&item.local_score_download);
  if(!model)return null;
  const mode=url.searchParams.get('score');
  return new URL(download(model,'',d.score_modes.includes(mode)?mode:state.score),document.baseURI).href;
 }
 function href(path){const u=new URL(path,document.baseURI),current=new URLSearchParams(location.search);const report=localModelReport(u);if(report)return report;u.searchParams.set('score',state.score);u.searchParams.set('condition',state.condition);u.searchParams.set('lang',state.lang);if(window.MGEdition)u.searchParams.set('edition',window.MGEdition.selected);[...u.searchParams.keys()].filter(key=>key==='complete'||key.startsWith('complete-')).forEach(key=>u.searchParams.delete(key));const keys=new Set(['show','category','sort-written','sort-lean','sort-research','sort-gap','sort-rates','cost-axis','cost-score','profile-models','profile-stage','profile-project','exploration-models',...filterKeys,...current.keys(),...u.searchParams.keys()]);keys.forEach(key=>{if(!filterKeys.includes(key)&&!/^(show(?:-|$)|category$|sort-|view-|cost-(?:axis|score)$|profile-(?:models|stage|view|axis|project)$|exploration-models$)/.test(key))return;if(current.has(key))u.searchParams.set(key,current.get(key));else u.searchParams.delete(key)});if(u.pathname.endsWith('/method.html'))['review-process','content-rate-method'].forEach(id=>{if(u.hash==='#'+id||u.hash==='#'+id+'-en')u.hash='#'+id+(state.lang==='en'?'-en':'')});return u.href}
 function refreshModelLinks(){
  document.querySelectorAll('a[href]').forEach(link=>{
   if(link.hasAttribute('data-fixed-edition'))return;
   const before=new URL(link.href,document.baseURI);
   if(before.origin!==location.origin||!/(?:^|\/)models\/[^/]+\/(?:index\.html)?$/.test(before.pathname))return;
   const after=new URL(href(before.href));
   // Cached category rows retain their independently selected score mode.
   if(before.searchParams.has('score'))after.searchParams.set('score',before.searchParams.get('score'));
   if(link.href!==after.href)link.href=after.href;
  });
 }
 function download(m,prefix='',score=state.score){return prefix+(d.edition_paths?.download_prefix||'')+'downloads/'+m.id+'-combined'+(score==='strict'?'-strict':score==='capability'?'-capability':'')+(state.condition==='single_attempt'?'':'-retry')+'.json'}
 function taskValue(task){return state.score==='strict'&&!task.neutral_revision?(task.strict_pass==null?'未知':task.strict_pass?'通过':'未通过'):(task.completion.exact==null?'未知':f(task.completion.exact*100)+'/100')}
 function start(render){let renderKey;
  const signature=()=>JSON.stringify([state.score,state.condition,modelSelection().key,
   [...new URLSearchParams(location.search)].filter(([key])=>/^(sort-|category$)/.test(key)).sort()]);
  function update(){
   document.querySelectorAll('[data-score-mode][aria-pressed]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.scoreMode===state.score)));
   document.querySelectorAll('[data-condition][aria-pressed]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.condition===state.condition)));
   document.querySelectorAll('.context-label').forEach(n=>n.textContent=modes[state.score].name+'（'+modes[state.score].abbreviation+'） · '+conditionLabel());
   document.querySelectorAll('[data-context-link]').forEach(a=>a.href=href(a.getAttribute('href')));
   document.querySelectorAll('[data-edition-data-link]').forEach(a=>a.href=(d.edition_paths?.download_prefix||'')+'data.json');
   try{history.replaceState(null,'',href(location.href))}catch{}
   const nextKey=signature();
   const rendered=nextKey!==renderKey;
   if(rendered){render();renderKey=nextKey}
   MGI18n.apply(state.lang);
   window.dispatchEvent(new CustomEvent('mg:updated',{detail:{rendered}}));
  }
  document.querySelectorAll('button[data-score-mode]').forEach(b=>b.onclick=()=>{state.score=b.dataset.scoreMode;update()});
  document.querySelectorAll('button[data-condition]').forEach(b=>b.onclick=()=>{state.condition=b.dataset.condition;update()});
  document.querySelectorAll('button[data-language]').forEach(b=>b.onclick=()=>{state.lang=b.dataset.language;update()});
  window.addEventListener('popstate',()=>{const p=new URLSearchParams(location.search);state.score=scorePreference(location.search);state.lang=p.get('lang')==='en'?'en':'zh';state.condition=d.default_attempt_condition;update()});
  window.addEventListener('mg:board-settings',update);
  window.addEventListener('mg:updated',()=>{refreshModelLinks();renderKey=signature()});
  update();
 }
 return {d,state,modes,presentationDefaultScore,presentationScoreOrder,scorePreference,el,f,node,compactModelLabel,fullModelLabel,appendModelSnapshot,result,headline,compareScores,compareModelOrder,rankedScores,knownValue,short,conditionLabel,table,points,href,refreshModelLinks,download,taskValue,start,
  filterEnabled,filterModels,effortChoices,modelSelection,modelVisible,deliveryLegendId,markDelivery,appendDeliveryBadge};
})();
