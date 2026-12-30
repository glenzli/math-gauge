/* Shared 1.4.1 resource view. The thinking index owns its fixed retry basis. */
(() => {
 'use strict';
 const source=document.getElementById('cost-reference-data');
 if(!source)return;
 const data=JSON.parse(source.textContent),report=data.retry_resources;
 if(report?.schema!=='math-gauge.retry-resources/v1'||report.edition!==data.benchmark_version)return;
 const scopes=['total','directed','open'],event='mg:retry-resources';
 const enabled=()=>new URLSearchParams(location.search).get('include-retries')==='1';
 const variant=(id,include)=>report.models[id]?.[include?'with_retries':'adopted'];
 const english=()=>new URLSearchParams(location.search).get('lang')==='en';
 const label=(zh,en)=>english()?en:zh;
 const basis=()=>enabled()?label('含重试','Including retries'):label('采用作答','Adopted attempts');
 const receiptNote=report.edition==='1.4.1'?{id:'cost-minor-receipt-gaps',marker:'*',
  labels:{'claude-hy4-high':'Hy4','claude-sonnet-5.5-max':'Sonnet','deepseek-v4.1-flash-1214':'DeepSeek 1214',
   'glm-5.4-max':'GLM','minimax-m4-max':'MiniMax'}}:null;
 const recorded=id=>receiptNote&&Object.hasOwn(receiptNote.labels,id);

 function timePatch(row,key,view){
  const before=key==='total'?row.seconds:row.time_breakdown?.[key]?.seconds;
  const timing=view[key].timing;
  const {timed,planned}=timing;
  const partialSample=timed>0&&timed<planned;
  return {seconds:before!=null||partialSample?timing.mean_seconds:null,
   complete:timing.complete_mean_seconds!=null,timed,planned};
 }
 function cost(row,include=enabled()){
  const view=variant(row.model_id,include);
  if(!view)return row;
  const display=recorded(row.model_id)?{display_recorded_total:true}:null;
  return {...row,...view.total.cost,...display,...timePatch(row,'total',view),
   cost_breakdown:{directed:{...row.cost_breakdown.directed,...view.directed.cost,...display},
    open:{...row.cost_breakdown.open,...view.open.cost,...display}},
   time_breakdown:{directed:timePatch(row,'directed',view),open:timePatch(row,'open',view)}};
 }
 function usage(id,base,include=enabled()){
  const view=variant(id,include);
  if(!view||!base)return base;
  return Object.fromEntries(scopes.map(scope=>{
   const observation=view[scope].usage;
   const display=recorded(id)||view[scope].cost.display_recorded_total===true;
   return [scope,display&&observation?.complete===false?
    {...observation,display_recorded_total:true}:observation];
  }));
 }
 function timing(model,include=enabled()){
  const view=variant(model.id,include);
  if(!view)return model;
  return {...model,summaries:{...model.summaries,
   ...Object.fromEntries(scopes.map(scope=>[scope,view[scope].timing]))}};
 }
 function components(id,scope,base){
  const view=variant(id,enabled());
  return view?view[scope].cost_components:base;
 }
 function mount(header){
  if(!header)return;
  header.classList.add('retry-resource-head');
  const button=document.createElement('button');
  button.type='button';button.className='retry-resource-toggle';
  button.dataset.retryResourceToggle='';
  button.setAttribute('role','switch');
  const caption=document.createElement('span'),track=document.createElement('span');
  track.className='retry-switch-track';track.setAttribute('aria-hidden','true');
  button.append(caption,track);
  const paint=()=>{
   caption.textContent=label('含重试','Include retries');
   button.setAttribute('aria-checked',String(enabled()));
   button.title=label('同步切换资源图表的统计口径','Switch the basis of all resource charts');
  };
  button.addEventListener('click',()=>{
   const url=new URL(location.href);
   if(enabled())url.searchParams.delete('include-retries');else url.searchParams.set('include-retries','1');
   history.replaceState(null,'',url);window.dispatchEvent(new Event(event));
  });
  for(const name of [event,'mg:updated','popstate'])window.addEventListener(name,paint);
  paint();header.append(button);
 }
 function extend(track,base,observed,limit){
  if(!Number.isFinite(base)||base<0||!(observed>base))return;
  const tail=document.createElement('span');tail.className='retry-resource-tail';
  tail.setAttribute('aria-hidden','true');
  tail.style.left=(base/limit*100)+'%';tail.style.width=((observed-base)/limit*100)+'%';
  track.append(tail);
 }
 function describe(base,observed,format,incomplete){
  if(!enabled())return incomplete?label('有回执缺口，显示已记录的消耗。','Receipts are incomplete. Shows recorded resources.'):'';
  if(base==null||observed==null||observed<base||(!incomplete&&observed===base))return '';
  return label('采用作答 ','Adopted ')+format(base)+' · '+label('重试增量 ','Retry +')+
   format(observed-base)+' · '+label('合计 ','Total ')+format(observed)+
   (incomplete?label(' · 有回执缺口',' · missing receipts'):'');
 }
 const style=document.createElement('style');
 style.textContent=`
 :is(.panel-head,.timing-head).retry-resource-head{
  display:grid;grid-template-columns:minmax(0,1fr) auto auto;grid-template-areas:"title controls switch";
  align-items:start;gap:8px 14px;padding-inline:24px
 }
 .retry-resource-head>:first-child{grid-area:title;min-width:0}
 .retry-resource-head>:is(.board-sort,.cost-sort-actions){
  grid-area:controls;min-width:0;max-width:100%;justify-self:end;justify-content:flex-end;flex-wrap:wrap
 }
 .retry-resource-toggle{
  grid-area:switch;justify-self:end;display:inline-flex;align-items:center;gap:8px;min-height:32px;
  padding:4px 0 4px 6px;border:0;border-radius:6px;background:none;color:var(--muted,#59667b);
  font:inherit;font-size:12px;font-weight:600;white-space:nowrap;cursor:pointer
 }
 .retry-switch-track{position:relative;width:30px;height:17px;border-radius:10px;background:#7c899d;transition:background-color 140ms ease}
 .retry-switch-track::before{
  content:"";position:absolute;inset:2px auto 2px 2px;width:13px;border-radius:50%;
  background:#fff;transition:transform 140ms ease
 }
 .retry-resource-toggle[aria-checked=true] .retry-switch-track{background:var(--accent,#385ec7)}
 .retry-resource-toggle[aria-checked=true] .retry-switch-track::before{transform:translateX(13px)}
 .retry-resource-toggle:focus-visible{outline:2px solid var(--accent,#385ec7);outline-offset:2px}
 @media(max-width:1000px){
  :is(.panel-head,.timing-head).retry-resource-head{
   grid-template-columns:minmax(0,1fr) auto;grid-template-areas:"title switch" "controls controls"
  }
  .retry-resource-head:not(:has(>:is(.board-sort,.cost-sort-actions))){row-gap:0}
 }
 @media(max-width:760px){:is(.panel-head,.timing-head).retry-resource-head{padding-inline:16px}}
 @media(prefers-reduced-motion:reduce){.retry-switch-track,.retry-switch-track::before{transition:none}}
 .retry-resource-tail{position:absolute;inset-block:0;box-sizing:border-box;border:1px dashed var(--timing-brand,var(--model-color,var(--ink,#42536e)));border-left:0;pointer-events:none}
 `;
 document.head.append(style);
 window.MGRetryResources={enabled,basis,event,cost,usage,timing,components,mount,extend,describe,receiptNote};
})();
