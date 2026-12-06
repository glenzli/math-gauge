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

 function timePatch(row,key,view){
  const before=key==='total'?row.seconds:row.time_breakdown?.[key]?.seconds;
  const timing=view[key].timing;
  return {seconds:before==null?null:timing.mean_seconds,complete:timing.complete_mean_seconds!=null};
 }
 function cost(row,include=enabled()){
  const view=variant(row.model_id,include);
  if(!view)return row;
  return {...row,...view.total.cost,...timePatch(row,'total',view),
   cost_breakdown:{directed:{...row.cost_breakdown.directed,...view.directed.cost},
    open:{...row.cost_breakdown.open,...view.open.cost}},
   time_breakdown:{directed:timePatch(row,'directed',view),open:timePatch(row,'open',view)}};
 }
 function usage(id,base,include=enabled()){
  const view=variant(id,include);
  if(!view||!base)return base;
  return Object.fromEntries(scopes.map(scope=>[scope,view[scope].usage]));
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
 function mount(parent){
  if(!parent)return;
  const button=document.createElement('button');
  button.type='button';button.className='retry-resource-toggle';
  button.dataset.retryResourceToggle='';
  const paint=()=>{
   button.textContent=label('含重试','Include retries');
   button.setAttribute('aria-pressed',String(enabled()));
   button.title=label('同步切换资源图表的统计口径','Switch the basis of all resource charts');
  };
  button.addEventListener('click',()=>{
   const url=new URL(location.href);
   if(enabled())url.searchParams.delete('include-retries');else url.searchParams.set('include-retries','1');
   history.replaceState(null,'',url);window.dispatchEvent(new Event(event));
  });
  for(const name of [event,'mg:updated','popstate'])window.addEventListener(name,paint);
  paint();parent.append(button);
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
 .retry-resource-toggle{font:inherit;font-size:12px;font-weight:600;white-space:nowrap;padding:6px 11px;border:1px solid var(--line,#dbe2ee);border-radius:7px;color:var(--muted,#59667b);background:var(--panel,#fff);cursor:pointer}
 .retry-resource-toggle[aria-pressed=true]{color:var(--accent,#385ec7);background:var(--accent-soft,#eff3fc);border-color:currentColor}
 .retry-resource-toggle:focus-visible{outline:2px solid var(--accent,#385ec7);outline-offset:2px}
 .retry-resource-tail{position:absolute;inset-block:0;box-sizing:border-box;border:1px dashed var(--timing-brand,var(--model-color,var(--ink,#42536e)));border-left:0;pointer-events:none}
 `;
 document.head.append(style);
 window.MGRetryResources={enabled,event,cost,usage,timing,components,mount,extend,describe};
})();
