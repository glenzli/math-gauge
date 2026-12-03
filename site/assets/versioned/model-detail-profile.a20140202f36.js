/* Present the leaderboard's selected axes for one model. */
(() => {
 const {node,table,state}=MG;
 const t=(zh,en)=>state.lang==='en'?en:zh;
 const locale=value=>value[state.lang==='en'?'en':'zh'];
 const format=value=>Number(value).toFixed(1);
 const svg=(tag,attrs={})=>{
  const item=document.createElementNS('http://www.w3.org/2000/svg',tag);
  Object.entries(attrs).forEach(([key,value])=>item.setAttribute(key,value));
  return item;
 };
 const chartText=(text,attrs)=>{
  const item=svg('text',attrs);item.textContent=text;return item;
 };
 const points=value=>value.x+' '+value.y;
 function renderRadar(profile){
  const {axes,shape,color}=profile;
  const chart=svg('svg',{viewBox:'-24 -10 568 474',role:'img','aria-labelledby':'detail-radar-title'});
  const title=svg('title',{id:'detail-radar-title'});
  title.textContent=t('数学画像雷达图，刻度 0 至 100','Mathematical profile radar, from 0 to 100');chart.append(title);
  const top=axes[0].vertex,center=profile.center;
  for(const tick of [20,40,60,80,100]){
   const radius=(center.y-top.y)*tick/100;
   chart.append(svg('circle',{cx:center.x,cy:center.y,r:radius,class:tick===100?'mp-grid mp-grid-outer':'mp-grid'}));
   chart.append(chartText(String(tick),{x:center.x+9,y:center.y-radius+4,class:'mp-tick'}));
  }
  chart.append(chartText('0',{x:center.x+8,y:center.y+13,class:'mp-tick'}));
  axes.forEach(axis=>{
   const {x,y}=axis.vertex;
   chart.append(svg('line',{x1:center.x,y1:center.y,x2:x,y2:y,class:'mp-axis'}));
   const tx=center.x+(x-center.x)*1.32,ty=center.y+(y-center.y)*1.28;
   const value=locale(axis.label);
   const split=state.lang==='en'&&value.length>17?value.lastIndexOf(' ',17):-1;
   const lines=split>0?[value.slice(0,split),value.slice(split+1)]:[value];
   const text=svg('text',{x:tx,y:ty-(lines.length-1)*7,class:'mp-axis-label'});
   lines.forEach((line,i)=>{
    const span=svg('tspan',{x:tx,dy:i===0?0:16});span.textContent=line;text.append(span);
   });
   chart.append(text);
  });
  const path=shape.complete?'M'+shape.vertices.map(points).join('L')+'Z'
   :shape.segments.map(([start,end])=>'M'+points(start)+'L'+points(end)).join('');
  if(path)chart.append(svg('path',{d:path,class:'mp-model-line',stroke:color,
   fill:shape.complete?color:'none','fill-opacity':0.07}));
  for(const interval of shape.intervals){
   chart.append(svg('line',{x1:interval.from.x,y1:interval.from.y,x2:interval.to.x,y2:interval.to.y,
    class:'mp-interval',stroke:color,'stroke-dasharray':'3 3','data-profile-interval':interval.axis}));
  }
  for(const vertex of shape.vertices){
   if(vertex)chart.append(svg('circle',{cx:vertex.x,cy:vertex.y,r:3,stroke:color,fill:'white',
    class:'mp-marker','data-profile-point':vertex.axis}));
  }
  return chart;
 }

 window.MGDetailProfile=function render(section,profile){
  const layout=node('div',null,'detail-profile-layout');
  const radar=node('div',null,'mp-chart');radar.append(renderRadar(profile));
  const wrap=node('div',null,'table-wrap');
  const values=node('table',null,'compact detail-profile-values');values.id='detail-profile-table';
  values.setAttribute('aria-labelledby',section.id+'-title');
  wrap.tabIndex=0;wrap.append(values);layout.append(radar,wrap);
  const note=t('每轴 0–100','Each axis runs from 0 to 100')+
   (profile.stage==='revision'?t(' · 含续答',' · Includes continuations'):'')+
   (profile.axes.some(axis=>axis.exact==null)?t(' · 证据不足的轴保留区间',' · Ranges reflect limited evidence'):'');
  section.append(node('p',note,'panel-desc detail-inset'),layout);
  table(values.id,[t('维度','Axis'),t('分数','Score')],profile.axes.map(axis=>{
   const name=node('span',locale(axis.label));name.title=locale(axis.description);
   const value=axis.exact!=null?format(axis.exact):
    axis.lower===0&&axis.upper===100?t('未定','Undetermined'):format(axis.lower)+'–'+format(axis.upper);
   return [name,node('span',value,axis.exact==null?'detail-unknown':'mono')];
  }));
 }
})();
