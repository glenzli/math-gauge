/* Format token quantities in the interface without changing their source values. */
(() => {
 'use strict';
 const chineseUnits=[[1e8,' 亿'],[1e7,' 千万'],[1e6,' 百万'],[1e4,' 万'],[1e3,' 千'],[1,'']];
 const englishUnits=[[1e9,'B'],[1e6,'M'],[1e3,'K'],[1,'']];
 const chineseNumber=new Intl.NumberFormat('zh-CN',{maximumFractionDigits:2});
 const englishNumber=new Intl.NumberFormat('en-US',{maximumFractionDigits:2});

 function formatTokens(value,language,lowerBound=false){
  if(!Number.isFinite(value)||value<0)return '—';
  const chinese=language.startsWith('zh');
  const units=chinese?chineseUnits:englishUnits;
  const round=lowerBound?Math.floor:Math.round;
  let index=units.findIndex(([scale])=>value>=scale);
  if(index<0)index=units.length-1;
  let [scale,suffix]=units[index];
  const rounded=divisor=>divisor===1?round(value):round(value/(divisor/100))/100;
  let amount=rounded(scale);
  if(index>0&&amount*scale>=units[index-1][0]){
   [scale,suffix]=units[index-1];
   amount=rounded(scale);
  }
  return (lowerBound?'≥ ':'')+(chinese?chineseNumber:englishNumber).format(amount)+suffix;
 }

 function formatTokenUsage(usage,language){
  return formatTokens(usage?.total_tokens,language,!(usage?.complete||usage?.display_recorded_total));
 }

 function formatTokenNote(text,language){
  return text?.replace(/(^|[^\w.,])(≥\s*)?((?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?)(?=\s+tokens?\b)/gi,
   (_,before,bound,count)=>before+formatTokens(Number(count.replaceAll(',','')),language,Boolean(bound)));
 }

 const format={formatTokens,formatTokenUsage,formatTokenNote};
 if(typeof module!=='undefined'&&module.exports)module.exports=format;
 else globalThis.MathGaugeTokenFormat=format;
})();
