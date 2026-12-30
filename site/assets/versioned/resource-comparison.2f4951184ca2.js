/* Comparisons of the usage and API reference cost of the same adopted answers. */
(() => {
 'use strict';
 const scopes=['total','open','directed'], legs=['uncached_input_tokens','cached_input_tokens','cache_write_input_tokens','output_tokens'];
 const costs=(row,scope)=>scope==='total'?row:row.cost_breakdown?.[scope];
 const subtotalOnly=charge=>charge?.display_known_subtotal===true&&charge.total_usd==null;
 const costAmount=charge=>charge?.total_usd??(subtotalOnly(charge)||charge?.display_recorded_total?charge.known_usd:null);
 function comparisonPoint(row,usage,scope){
  const tokens=usage?.[scope],charge=costs(row,scope);
  const dollars=costAmount(charge);
  if(!(tokens?.total_tokens>0&&dollars>0))return null;
  const millionTokens=tokens.total_tokens/1e6,partialCost=subtotalOnly(charge);
  return {dollars,millionTokens,complete:tokens.complete===true&&!partialCost,estimated:charge.status==='estimated',
   unit:tokens.complete&&!partialCost?dollars/millionTokens:null,...(partialCost?{partialCost}: {})};
 }
 function distribution(row,usage,metric){
  const openUsage=usage?.open,directedUsage=usage?.directed;
  if(!openUsage||!directedUsage)return null;
  const charge=[costs(row,'open'),costs(row,'directed')];
  const key=metric==='output'?'output_tokens':'total_tokens';
  const values=metric==='cost'?charge.map(costAmount):[openUsage[key],directedUsage[key]];
  if(values.some(v=>!Number.isFinite(v)||v<0)||values[0]+values[1]===0)return null;
  return {open:values[0],directed:values[1],share:values[0]/(values[0]+values[1]),
   partial:metric==='cost'?charge.some(c=>c.status!=='observed'):!openUsage.complete||!directedUsage.complete};
 }
 if(typeof module!=='undefined'&&module.exports)module.exports={comparisonPoint,distribution};
 if(typeof document==='undefined')return;
 const {formatTokens,formatTokenUsage}=globalThis.MathGaugeTokenFormat;
 const source=document.getElementById('cost-reference-data'),anchor=document.getElementById('cost-frontier');
 if(!source||!anchor)return;
 const cost=JSON.parse(source.textContent),baseUsage=cost.token_reference?.models,comparison=cost.resource_comparison;
 const retries=window.MGRetryResources;
 const receiptNote=retries?.receiptNote;
 if(!/^1\.4\.[01]$/.test(cost.benchmark_version)||!baseUsage||comparison?.schema!=='math-gauge.local-resource-comparison/v1')return;
 const settled=new Set((window.MG?.d.models??[]).filter(model=>model.ranking_complete===true).map(model=>model.id));
 const allRows=cost.models.filter(row=>settled.has(row.model_id)&&baseUsage[row.model_id]&&comparison.models[row.model_id]&&
  row.presentation_eligibility?.ranked!==false);
 if(!allRows.length)return;
 let rows=allRows,usage=baseUsage;
 const byId=new Map(allRows.map(row=>[row.model_id,row]));
 const wording={
  chart:['用量与参考成本','Token use and reference cost'],
  chartHint:['同一条斜线表示相同的每百万 Token 参考成本。选择模型可查看采用的费率和费用拆分。',
   'Each diagonal shows a constant reference cost per million tokens. Select a model for its rates and cost breakdown.'],
  allocation:['开放／定向任务的用量分配','Resource allocation by task group'],
  chartsNav:['资源对照图','Resource comparisons'],
  allocationLink:['开放／定向分配','Open / directed allocation'],
  allocationHint:['按开放任务份额排序。选择模型查看同为 3 小时的单题比较。',
    'Ordered by the open-task share. Select a model to compare its three-hour proofs.'],
  total:['全部','All tasks'],open:['开放任务','Open tasks'],directed:['定向任务','Directed tasks'],
  openProofs:['开放证明','Open proofs'],directedProofs:['定向证明','Directed proofs'],
  output:['输出 Token','Output tokens'],tokens:['总 Token','Total tokens'],tokenUnit:['Token','tokens'],
  cost:['参考成本','Reference cost'],tokenAxis:['总 Token · 对数刻度','Total tokens · log scale'],
  dollars:['参考成本／美元 · 对数刻度','Reference cost / USD · log scale'],
  usdPerMillion:['美元／百万 token','USD / million tokens'],
  rateUnit:['／百万','/M'],
  avgPrice:['本次每百万 token 参考成本','Reference cost per million used'],
  quoted:['采用费率','Retained tariffs'],charged:['分项费用','Reference charges'],
  billingItem:['计费项','Billing component'],baseTariff:['基础费率','Base rate'],
  longContextTariff:['长上下文','Long context'],recordedTariff:['回执费率','Rate from receipts'],
  matched:['同为 3 小时的单题比较','Matched three-hour proofs'],
  matchedHint:['仅比较采用的证明作答。中位数取用量回执齐全的样本，严格通过单列本组已评结果。',
    'Uses the adopted proof attempts. Medians use complete usage receipts. Strict passes use the reviewed results for each group.'],
  proofGroup:['题组','Proof group'],median:['每题输出 token 中位数','Median output tokens per proof'],
  measured:['用量样本','Usage samples'],passed:['严格通过／已评','Strict passes / reviewed'],
  none:['暂无同时有用量和参考费用的点。','No points with both usage and reference cost.'],
  noShares:['这个口径暂无两组都可比较的记录。','No records cover both groups for this metric.'],
  noModel:['选择模型','Select model'],scope:['资源范围','Resource scope'],
  metric:['消耗指标','Resource measure'],shareLegend:['＊ 含用量缺口或参考费用估算，份额按图中所选口径计算。',
    '* Includes missing usage or an estimated reference cost. Shares use the selected measure.'],
  recordedShare:['按已记录值计算','Based on recorded values'],
  pointNotes:['按已记录用量绘图。≥ 标明用量缺口，≈ 标明参考成本估算。','Plots recorded usage. ≥ marks a gap in usage; ≈ marks an estimated reference cost.'],
  splitUnknown:['已核实的费率如表。现有账本无法复算分项费用。','Retained rates are shown. The available ledger does not reconcile a cost by component.'],
  mix:['同一构成的每百万 token 参考价','Reference price per million at the same mix'],
  mixHint:['使用 Luna 6 Max 的整套用量构成。只比较适用费率齐全的单一计价口径。',
   'Uses Luna 6 Max’s full-run token mix and requires one applicable tariff with all used categories priced.'],
  uncached_input_tokens:['普通输入','Uncached input'],cached_input_tokens:['缓存读取','Cache read'],
  cache_write_input_tokens:['缓存写入','Cache write'],output_tokens:['输出（含推理）','Output (incl. reasoning)']
 };
 if(retries)wording.pointNotes=['按已记录用量绘图。≥ 表示用量下限。','Plots recorded usage. ≥ marks a usage lower bound.'];
 let language,renderKey,scope='total',metric='output',selected=byId.has(comparison.reference_mix.id)?comparison.reference_mix.id:rows[0].model_id;
 const t=key=>wording[key][language==='en'?1:0];
 const format=(value,fraction=0)=>value.toLocaleString(language==='en'?'en-US':'zh-CN',{maximumFractionDigits:fraction});
 const money=value=>'$'+format(value,value<1?4:2);
 const price=(value,estimated)=>(estimated&&!retries?'≈ ':'')+money(value);
 function costText(charge){
  const value=costAmount(charge);
  if(value==null)return '—';
  if(charge.status==='partial'&&charge.display_recorded_total)return money(value)+(receiptNote?.marker??'*');
  return (subtotalOnly(charge)?'≥ ':'')+price(value,charge.status==='estimated');
 }
 const tokenCount=value=>formatTokens(value,language);
 const make=(tag,text,cls)=>{
  const n=document.createElement(tag);
  if(text!=null)n.textContent=text;
  if(cls)n.className=cls;
  return n;
 };
 const svg=(tag,attrs={},text)=>{
  const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
  for(const [key,value] of Object.entries(attrs))n.setAttribute(key,String(value));
  if(text!=null)n.textContent=text;
  return n;
 };
 function panel(id){
  const element=make('section',null,'panel resource-comparison');
  const heading=make('h2');
  element.id=id;heading.id=id+'-title';element.setAttribute('aria-labelledby',heading.id);
  const head=make('div',null,'panel-head'),intro=make('div'),subtitle=make('p',null,'panel-desc');
  intro.append(heading,subtitle);head.append(intro);element.append(head);
  const body=make('div',null,'resource-body');element.append(body);
  return {element,head,heading,subtitle,body};
 }
 const spending=panel('resource-comparison'),allocation=panel('task-resource-allocation');
 const brandAllocation=cost.benchmark_version==='1.4.1';
 if(brandAllocation)allocation.element.classList.add('resource-branded-allocation');
 retries?.mount(spending.head);
 retries?.mount(allocation.head);
 anchor.after(spending.element,allocation.element);
 let comparisonNav,spendingLink,allocationLink;
 if(!retries){
  comparisonNav=make('nav',null,'resource-chart-links');
  spendingLink=make('a');allocationLink=make('a');
  spendingLink.href='#'+spending.element.id;allocationLink.href='#'+allocation.element.id;
  comparisonNav.append(spendingLink,allocationLink);
  anchor.querySelector('.panel-head').append(comparisonNav);
 }
 const styles=make('style');
 styles.textContent=`
 #resource-comparison,#task-resource-allocation{scroll-margin-top:68px}
 #cost-frontier .panel-head:not(.retry-resource-head){flex-wrap:wrap;gap:8px}
 .resource-chart-links{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:12px}
 .resource-comparison .panel-head{flex-wrap:wrap;gap:10px}
 .resource-comparison .retry-resource-head>.cost-buttons{
  grid-area:controls;justify-self:start;display:inline-grid;grid-auto-flow:column;grid-auto-columns:minmax(0,max-content)
 }
 .resource-comparison .retry-resource-head>.cost-buttons button{white-space:normal}
 .resource-comparison .resource-body{padding:0 var(--panel-gutter,24px) var(--panel-spacing,16px)}
 .resource-comparison .resource-cost-layout{display:grid;grid-template-columns:minmax(0,1.35fr) minmax(0,1fr);gap:var(--panel-spacing,16px)}
 .resource-comparison .resource-plot-card{display:flex;flex-direction:column;min-width:0}
 .resource-comparison .resource-scatter{position:relative;flex:1;min-height:295px;color:var(--muted)}
 .resource-comparison .resource-scatter svg{position:absolute;inset:0;display:block;width:100%;height:100%}
 .resource-comparison .resource-axis{font:11px var(--sans,system-ui);fill:var(--muted)}
 .resource-comparison .resource-isoline{stroke:#9ca9bd;stroke-width:1;stroke-dasharray:4 4}
 .resource-comparison .resource-grid{stroke:var(--line,#e6eaf2);stroke-width:1}
 .resource-comparison .resource-dot{cursor:pointer;stroke:var(--paper,#fff);stroke-width:2}
 .resource-comparison .resource-dot.partial{fill:var(--paper,#fff);stroke:var(--resource-color);stroke-dasharray:3 2}
 .resource-comparison .resource-dot:focus-visible,.resource-comparison .resource-dot[aria-pressed=true]{stroke:var(--ink);stroke-width:3;outline:none;r:8}
 .resource-comparison .resource-dot-label{fill:var(--ink);font-size:12px;stroke:var(--paper,#fff);stroke-width:3;paint-order:stroke;pointer-events:none}
 .resource-comparison :is(.resource-detail,.resource-plot-card){min-width:0;border:1px solid var(--line);border-radius:9px;padding:12px 14px}
 .resource-comparison select{font:inherit;border:1px solid var(--line,#e6eaf2);border-radius:6px;padding:4px 8px;background:var(--paper,#fff);color:var(--ink);max-width:100%}
 .resource-comparison .resource-pick{width:100%;font-weight:650}
 .resource-comparison .resource-summary{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;margin:12px 0}
 .resource-comparison .resource-summary div{display:flex;flex-direction:column;justify-content:space-between;min-width:0}
 .resource-comparison dt,.resource-comparison .resource-hint{font-size:11px;color:var(--muted);line-height:1.55}
 .resource-comparison dd{margin:2px 0;font-weight:650;font-variant-numeric:tabular-nums}
 .resource-comparison .resource-table-wrap{overflow:auto;max-width:100%}
 .resource-comparison table{width:100%;border-collapse:collapse;font-size:11px;font-variant-numeric:tabular-nums}
 .resource-comparison th,.resource-comparison td{padding:5px 5px;border-bottom:1px solid var(--line,#e6eaf2);vertical-align:top;text-align:right;white-space:nowrap}
 .resource-comparison th:first-child{text-align:left}
 .resource-comparison thead th{color:var(--muted);font-weight:600;white-space:normal}
 .resource-comparison .resource-tariff{min-width:50px}
 .resource-comparison .resource-tariff-heading small{display:block;color:var(--muted);font-size:10px;font-weight:400}
 .resource-comparison .resource-mix{font-size:12px;margin:12px 0 0}
 .resource-comparison .resource-hint{margin:6px 0}
 .resource-comparison .resource-task-layout{display:grid;grid-template-columns:minmax(0,1fr);gap:var(--panel-spacing,16px)}
 .resource-comparison .resource-legend{display:flex;gap:18px;margin:0 0 8px;font-size:12px;color:var(--muted)}
 .resource-comparison .resource-legend span{display:flex;align-items:center;gap:6px}
 .resource-comparison .resource-legend i{width:10px;height:10px;border-radius:2px}
 .resource-comparison .resource-open{background:var(--resource-open-color,#5267b4)}
 .resource-comparison .resource-directed{background:var(--resource-directed-color,#c8d2eb)}
 .resource-branded-allocation{--resource-open-color:#57677d;--resource-directed-color:#d4dce8}
 .resource-branded-allocation .resource-allocation-row{
  --resource-open-color:var(--allocation-brand,#57677d);
  --resource-directed-color:color-mix(in srgb,var(--resource-open-color) var(--bar-pale-tone,26%),var(--paper,#fff))
 }
 .resource-allocation-line{display:grid;grid-template-columns:var(--chart-model-width,220px) minmax(0,1fr) 56px;align-items:center;gap:var(--chart-column-gap,12px);padding-inline:4px}
 .resource-allocation-axis{grid-column:2;display:flex;justify-content:space-between;padding-bottom:4px;color:var(--muted);font:10px var(--mono,monospace)}
 .resource-comparison .resource-allocation-row{width:100%;min-height:28px;padding-block:3px;border:0;border-top:1px solid var(--line);background:transparent;color:var(--ink);font:inherit;text-align:start;cursor:pointer}
 .resource-comparison .resource-allocation-row:last-child{border-bottom:1px solid var(--line)}
 .resource-comparison .resource-allocation-row:hover,.resource-comparison .resource-allocation-row[aria-pressed=true]{background:var(--accent-soft)}
 .resource-comparison .resource-allocation-row:focus-visible{outline:2px solid var(--accent);outline-offset:-2px}
 .resource-comparison .resource-allocation-name{display:flex;align-items:center;min-width:0;gap:7px;font-size:12px;font-weight:500;line-height:18px}
 .resource-comparison .resource-allocation-name img{flex:none;width:15px;height:15px;object-fit:contain}
 .resource-comparison .resource-allocation-name span{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
 .resource-comparison .resource-bar{display:block;height:10px;border-radius:2px;overflow:hidden}
 .resource-comparison .resource-bar .resource-open{display:block;height:100%}
 .resource-comparison .resource-share{font:500 11px var(--mono,monospace);text-align:end;white-space:nowrap}
 .resource-comparison h3{font-size:14px;margin:0 0 5px}
 @media(max-width:820px){.resource-comparison .resource-cost-layout{grid-template-columns:1fr}}
 @media(max-width:600px){.resource-allocation-line{grid-template-columns:minmax(0,1.35fr) minmax(54px,1fr) 44px;gap:8px}}
 @media(max-width:520px){.resource-comparison :is(.resource-detail,.resource-plot-card){padding-inline:10px}.resource-comparison .resource-scatter{min-height:245px}}
 `;
 spending.element.before(styles);
 const chart=make('div',null,'resource-scatter'),detail=make('div',null,'resource-detail'),plotNote=make('p',null,'resource-hint');
 const pricingLayout=make('div',null,'resource-cost-layout'),plotColumn=make('div',null,'resource-plot-card');
 plotColumn.append(chart,plotNote);pricingLayout.append(plotColumn,detail);spending.body.append(pricingLayout);
 const scopeButtons=make('div',null,'segmented cost-buttons');
 const metricButtons=make('div',null,'segmented cost-buttons');
 scopeButtons.setAttribute('role','group');metricButtons.setAttribute('role','group');
 spending.head.append(scopeButtons);allocation.head.append(metricButtons);
 const taskLayout=make('div',null,'resource-task-layout'),bars=make('div'),matched=make('div',null,'resource-detail');
 taskLayout.append(bars,matched);allocation.body.append(taskLayout);
 const picker=make('select',null,'resource-pick');
 picker.addEventListener('change',()=>choose(picker.value));
 const detailBody=make('div');detail.append(picker,detailBody);
 let label, positions,plotWidth,plotSize;

 function buttons(parent,keys,active,onSelect,labelKey){
  parent.setAttribute('aria-label',t(labelKey));
  parent.replaceChildren(...keys.map(key=>{
   const button=make('button',t(key));button.type='button';button.setAttribute('aria-pressed',String(key===active));
   button.addEventListener('click',()=>{
    for(const other of parent.children)other.setAttribute('aria-pressed',String(other===button));
    onSelect(key);
   });
   return button;
  }));
 }
 function logScale(values,start,end){
  const min=Math.floor(Math.log10(Math.min(...values))),max=Math.max(min+1,Math.ceil(Math.log10(Math.max(...values))));
  return {min:10**min,max:10**max,map:v=>start+(Math.log10(v)-min)/(max-min)*(end-start),
   ticks:Array.from({length:max-min+1},(_,i)=>10**(min+i))};
 }
 function pointLabel(row,point){
  return row.label+' · '+formatTokenUsage(usage[row.model_id][scope],language)+' '+t('tokenUnit')+' · '+
   costText(costs(row,scope))+
   (point.unit==null?'':' · '+money(point.unit)+t('rateUnit')+' '+t('tokenUnit'));
 }
 function annotation(){
  if(!label)return;
  const point=positions.get(selected);
  label.textContent=point?byId.get(selected).label:'';
  if(point){
   const left=point.x+label.getComputedTextLength()+14>plotWidth;
   label.setAttribute('x',String(point.x+(left?-11:11)));
   label.setAttribute('y',String(point.y+(point.y<34?17:-10)));
   label.setAttribute('text-anchor',left?'end':'start');
  }
 }
 function plot(){
  const focusedPoint=chart.contains(document.activeElement)?document.activeElement.dataset.resourcePoint:null;
  const W=chart.clientWidth||550,H=chart.clientHeight||295;
  plotWidth=W;plotSize=W+'x'+H;
  positions=new Map();label=null;
  const points=rows.flatMap(row=>{
   const point=comparisonPoint(row,usage[row.model_id],scope);
   return point?[{row,point}]:[];
  });
  chart.replaceChildren();
  const lowerBound=points.some(({row,point})=>{
   const tokens=usage[row.model_id][scope];
   return !tokens.complete&&!tokens.display_recorded_total||point.partialCost&&!row.display_recorded_total;
  });
  plotNote.hidden=!!receiptNote&&!lowerBound;
  plotNote.textContent=plotNote.hidden?'':t('pointNotes');
  if(!points.length){chart.append(make('p',t('none'),'resource-hint'));return}
  const L=44,R=W-21,T=25,B=H-39;
  const bounds=retries?rows.flatMap(row=>[false,true].map(include=>comparisonPoint(
   retries.cost(row,include),retries.usage(row.model_id,baseUsage[row.model_id],include),scope)).filter(Boolean)):
   points.map(p=>p.point);
  const x=logScale(bounds.map(p=>p.dollars),L,R),y=logScale(bounds.map(p=>p.millionTokens),B,T);
  const layer=svg('svg',{viewBox:'0 0 '+W+' '+H,role:'group','aria-label':t('chart')});
  chart.append(layer);
  for(const value of x.ticks){
   layer.append(svg('line',{x1:x.map(value),x2:x.map(value),y1:T,y2:B,class:'resource-grid'}),
    svg('text',{x:x.map(value),y:B+17,'text-anchor':'middle',class:'resource-axis'},money(value)));
  }
  for(const value of y.ticks){
   layer.append(svg('line',{x1:L,x2:R,y1:y.map(value),y2:y.map(value),class:'resource-grid'}),
    svg('text',{x:L-7,y:y.map(value)+4,'text-anchor':'end',class:'resource-axis'},tokenCount(value*1e6)));
  }
  layer.append(svg('text',{x:L,y:14,class:'resource-axis'},t('tokenAxis')),
   svg('text',{x:(L+R)/2,y:H-10,'text-anchor':'middle',class:'resource-axis'},t('dollars')));
  for(const rate of [0.01,0.1,1,10,100]){
   const low=Math.max(x.min,y.min*rate),high=Math.min(x.max,y.max*rate);
   if(high<=low)continue;
   const x1=x.map(low),y1=y.map(low/rate),x2=x.map(high),y2=y.map(high/rate);
   layer.append(svg('line',{x1,y1,x2,y2,class:'resource-isoline'}),
    svg('text',{x:x2-6,y:y2+(y2<T+8?12:-4),'text-anchor':'end',class:'resource-axis'},money(rate)+t('rateUnit')));
  }
  for(const {row,point} of points){
   const id=row.model_id,px=x.map(point.dollars),py=y.map(point.millionTokens),color=row.theme.color||'#5164a0';
   positions.set(id,{x:px,y:py});
   const marker=svg('circle',{cx:px,cy:py,r:5.5,fill:color,class:'resource-dot'+(!point.complete||point.estimated?' partial':''),
    tabindex:0,role:'button','data-resource-point':id,'aria-label':pointLabel(row,point)});
   marker.style.setProperty('--resource-color',color);
   marker.append(svg('title',{},pointLabel(row,point)));
   marker.setAttribute('aria-pressed',String(id===selected));
   if(receiptNote&&row.display_recorded_total)marker.setAttribute('aria-describedby',receiptNote.id);
   marker.addEventListener('click',()=>choose(id));
   marker.addEventListener('keydown',event=>{
    if(['Enter',' '].includes(event.key)){event.preventDefault();choose(id)}
   });
   layer.append(marker);
   if(focusedPoint===id)marker.focus({preventScroll:true});
  }
  label=svg('text',{class:'resource-dot-label'});layer.append(label);annotation();
 }
 function table(headers,body){
  const element=make('table'),head=make('thead'),header=make('tr'),content=make('tbody');
  for(const value of headers){const cell=make('th');cell.scope='col';cell.append(value);header.append(cell)}
  head.append(header);
  for(const values of body){
   const row=make('tr');
   values.forEach((value,i)=>{
    const cell=make(i===0?'th':'td',value);if(i===0)cell.scope='row';row.append(cell);
   });
   content.append(row);
  }
  element.append(head,content);
  const wrapper=make('div',null,'resource-table-wrap');wrapper.append(element);return wrapper;
 }
 function priceDetails(){
  picker.hidden=!selected;
  if(!selected){detailBody.replaceChildren();return}
  const row=byId.get(selected),record=comparison.models[selected],tokens=usage[selected][scope],charge=costs(row,scope);
  const point=comparisonPoint(row,usage[selected],scope);
  const breakdown=retries?retries.components(selected,scope,record.cost_components[scope]):record.cost_components[scope];
  picker.value=selected;picker.setAttribute('aria-label',t('noModel'));
  const numbers=make('dl',null,'resource-summary');
  if(receiptNote&&row.display_recorded_total)numbers.setAttribute('aria-describedby',receiptNote.id);
  for(const [key,value] of [
   ['tokens',formatTokenUsage(tokens,language)],
   ['cost',costText(charge)],
   ['avgPrice',point?.unit==null?'—':price(point.unit,point.estimated)]
  ]){
   const cell=make('div');cell.append(make('dt',t(key)),make('dd',value));numbers.append(cell);
  }
  const conditions={'Standard base':'baseTariff','long-context':'longContextTariff',
   '1.4 recorded-usage tariff':'recordedTariff'};
  const tariffs=record.tariffs.map(card=>{
   const [name,basis]=card.label.split(' · ',2);
   const modelName=name.replace(/\s+(?:official reference|Standard(?: API| \(short context\))?)$/i,'');
   const label=make(card.link?'a':'span',modelName,'resource-tariff');
   if(card.link){label.href=card.link;label.target='_blank';label.rel='noopener noreferrer'}
   const condition=record.tariffs.length>1&&conditions[basis];
   if(!condition)return label;
   const heading=make('span',null,'resource-tariff-heading');
   heading.append(label,make('small',t(condition)));
   return heading;
  });
  const displayedLegs=legs.filter(key=>key!=='cache_write_input_tokens'||usage[selected].total[key]>0);
  const estimatedSplit=charge.status==='estimated'&&charge.total_usd!==charge.known_usd;
  const values=displayedLegs.map(key=>[t(key),...record.tariffs.map(card=>card.rates[key]==null?'—':money(card.rates[key])),
   ...(breakdown?[(estimatedSplit?'≈ ':'')+money(breakdown[key])]:[])]);
  detailBody.replaceChildren(numbers,make('p',t('quoted')+' · '+t('usdPerMillion'),'resource-hint'),
   table([t('billingItem'),...tariffs,...(breakdown?[t('charged')]:[])],values));
  if(!breakdown)detailBody.append(make('p',t('splitUnknown'),'resource-hint'));
  if(record.same_mix_usd_per_million!=null){
   const mix=usage[comparison.reference_mix.id]?.total??comparison.reference_mix.tokens;
   const unitPrice=retries?legs.reduce((sum,key)=>sum+(mix[key]?mix[key]*record.tariffs[0].rates[key]:0),0)/
    mix.total_tokens:record.same_mix_usd_per_million;
   const price=make('p',null,'resource-mix');
   price.append(t('mix')+' ',make('strong',money(unitPrice)));price.title=t('mixHint');
   detailBody.append(price);
  }
 }
 function taskBars(){
  const legend=make('div',null,'resource-legend');
  for(const key of ['open','directed']){
   const item=make('span'),sample=make('i',null,'resource-'+key);
   sample.setAttribute('aria-hidden','true');item.append(sample,t(key));legend.append(item);
  }
  const matches=rows.flatMap(row=>{
   const data=distribution(row,usage[row.model_id],metric);return data?[{row,data}]:[];
  }).sort((a,b)=>b.data.share-a.data.share||a.row.label.localeCompare(b.row.label));
  bars.replaceChildren(legend);
  if(!matches.length){bars.append(make('p',t('noShares'),'resource-hint'));return}
  const header=make('div',null,'resource-allocation-line'),axis=make('span',null,'resource-allocation-axis');
  header.setAttribute('aria-hidden','true');axis.append(...['0%','50%','100%'].map(tick=>make('span',tick)));
  const list=make('div');header.append(axis);bars.append(header,list);
  for(const {row,data} of matches){
   const id=row.model_id,button=make('button',null,'resource-allocation-line resource-allocation-row');
   button.type='button';button.dataset.resourceAllocation=id;
   if(brandAllocation&&row.theme?.color)button.style.setProperty('--allocation-brand',row.theme.color);
   const name=make('span',null,'resource-allocation-name');
   if(row.logo?.data_url){
    const icon=make('img');icon.src=row.logo.data_url;icon.alt='';name.append(icon);
   }
   name.append(make('span',row.label));
   const track=make('span',null,'resource-bar resource-directed'),open=make('span',null,'resource-open');
   open.style.width=(data.share*100)+'%';
   track.setAttribute('aria-hidden','true');track.append(open);
   const percent=format(data.share*100,1)+'%',rest=format((1-data.share)*100,1)+'%';
   const show=metric==='cost'?money:tokenCount;
   const recorded=data.partial&&receiptNote&&row.display_recorded_total;
   const marker=recorded?receiptNote.marker:!receiptNote&&data.partial?'*':'';
   const explanation=row.label+' · '+t('open')+' '+percent+' ('+show(data.open)+') · '+
    t('directed')+' '+rest+' ('+show(data.directed)+')'+(receiptNote&&data.partial&&!recorded?' · '+t('recordedShare'):marker);
   button.setAttribute('aria-label',explanation);button.title=explanation;
   if(recorded)button.setAttribute('aria-describedby',receiptNote.id);
   window.MG?.markDelivery?.(button,id);
   button.append(name,track,make('span',percent+marker,'resource-share'));
   button.setAttribute('aria-pressed',String(id===selected));
   button.addEventListener('click',()=>choose(id));list.append(button);
  }
  if(!receiptNote&&matches.some(({data})=>data.partial))bars.append(make('p',t('shareLegend'),'resource-hint'));
 }
 function proofDetails(){
  if(!selected){matched.replaceChildren();return}
  const record=comparison.models[selected].matched_proofs;
  const values=['open','directed'].map(key=>{
   const group=record[key];
   return [t(key+'Proofs'),tokenCount(group.median_output),group.measured+'/'+group.planned,
           group.judged?group.passed+'/'+group.judged:'—'];
  });
  matched.replaceChildren(make('h3',byId.get(selected).label),make('p',t('matched'),'resource-hint'),
   table([t('proofGroup'),t('median'),t('measured'),t('passed')],values),make('p',t('matchedHint'),'resource-hint'));
 }
 function choose(id){
  if(!byId.has(id))return;
  selected=id;
  for(const point of chart.querySelectorAll('[data-resource-point]')){
   point.setAttribute('aria-pressed',String(point.dataset.resourcePoint===selected));
  }
  for(const bar of bars.querySelectorAll('[data-resource-allocation]')){
   bar.setAttribute('aria-pressed',String(bar.dataset.resourceAllocation===selected));
  }
  annotation();priceDetails();proofDetails();
 }
 function render(){
  const next=window.MG?.state.lang==='en'?'en':'zh';
  const visible=allRows.filter(row=>window.MG?.modelVisible?.(row.model_id)!==false);
  const key=next+'|'+visible.map(row=>row.model_id).join(',')+'|'+Boolean(retries?.enabled());
  if(key===renderKey)return;
  renderKey=key;rows=visible.map(row=>retries?.cost(row)??row);
  if(retries){
   usage=Object.fromEntries(Object.entries(baseUsage).map(([id,row])=>[id,retries.usage(id,row)]));
   for(const row of rows)byId.set(row.model_id,row);
  }
  if(!rows.some(row=>row.model_id===selected))selected=rows[0]?.model_id??null;
  picker.replaceChildren(...rows.map(row=>{
   const option=make('option',row.label);option.value=row.model_id;return option;
  }));
  language=next;
  if(comparisonNav){
   comparisonNav.setAttribute('aria-label',t('chartsNav'));
   spendingLink.textContent=t('chart');allocationLink.textContent=t('allocationLink');
  }
  const basis=retries?retries.basis()+' · ':'';
  spending.heading.textContent=t('chart');spending.subtitle.textContent=basis+t('chartHint');
  allocation.heading.textContent=t('allocation');allocation.subtitle.textContent=basis+t('allocationHint');
  buttons(scopeButtons,scopes,scope,key=>{scope=key;plot();priceDetails()},'scope');
  buttons(metricButtons,['output','tokens','cost'],metric,key=>{metric=key;taskBars()},'metric');
  plot();priceDetails();taskBars();proofDetails();
 }
 render();
 if(typeof ResizeObserver!=='undefined')new ResizeObserver(()=>{
  if(chart.clientWidth&&chart.clientHeight&&plotSize!==chart.clientWidth+'x'+chart.clientHeight)plot();
 }).observe(chart);
 const requestedPanel=[spending.element,allocation.element].find(element=>window.location.hash==='#'+element.id);
 if(requestedPanel)window.requestAnimationFrame(()=>{
  if(window.location.hash==='#'+requestedPanel.id)requestedPanel.scrollIntoView();
 });
 if(retries){window.addEventListener(retries.event,render);window.addEventListener('popstate',render)}
 window.addEventListener('mg:updated',render);
})();
