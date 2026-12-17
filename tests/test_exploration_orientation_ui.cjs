/* Synthetic public aggregates only; no model evaluation or mathematical answers. */
const assert=require('node:assert/strict');
const {test}=require('node:test');
const ui=require('../scripts/templates/exploration-orientation.js');
const POLICY='3affe9a8ad2a7e3af36279bac65a04adec242a5453858a57f01f2e01455e4f7b';
const ids=['sol-6.1-max','sol-6.2-max','terra-6.1-max','astra-6-max','astra-6-xhigh','astra-6.2-max','sol-6.1-xhigh','sol-6.2-xhigh','terra-6.1-xhigh','claude-opus-5.5-max','claude-opus-5.5-xhigh','claude-sonnet-5.5-max','kimi-3.1-pro-max','astra-6.2-xhigh','deepseek-v4.1-flash-1017','gemini-4-neon-xhigh','gemini-4-hydrogen-xhigh','gemini-4-carbon-medium','dot-20261125'];
function fixture(){return {benchmark_version:'1.3.0',models:ids.map(id=>({id,label:id})),exploration_orientation:{schema:'math-gauge.exploration-orientation/v1',edition:'1.3.0',policy_sha256:POLICY,axis_order:ui.AXES,scale:[0,4],source_index:{path:'results/exploration-orientation/v0.1.0/index.json',sha256:'a'.repeat(64)},models:ids.map(id=>({model_id:id,policy_sha256:POLICY,is_score:false,higher_is_better:null,axes:Object.fromEntries(ui.AXES.map(a=>[a,{grade:2,state:'reviewed'}])),corroboration:Object.fromEntries(ui.AXES.map(a=>[a,{support:0,difference:0,insufficient:27,observed_fragment_families:0,screened_families:27}]))}))}}}
test('only the exact current cohort and unchanged descriptive policy can register',()=>{
 const d=fixture();assert(ui.prepare(d));d.benchmark_version='1.2.0';assert.equal(ui.prepare(d),null);
 d.benchmark_version='1.3.0';d.exploration_orientation.models.pop();assert.equal(ui.prepare(d),null);
 const other=fixture();other.exploration_orientation.models[0].is_score=true;assert.equal(ui.prepare(other),null);
});
test('a 1.4.1 leaderboard addition preserves inherited levels and leaves its own evidence pending',()=>{
 const data=fixture(),added={id:'new-model',label:'New model'};
 data.benchmark_version='1.4.1';data.ui_base_edition='1.3.0';data.models.push(added);
 const ready=ui.prepare(data);
 assert.deepEqual(ready.models.map(model=>model.id),ids);
 const view=ui.createProject(ready,data.models);
 const axis=ui.AXES[0];
 assert.equal(view.metrics[ids[0]][axis].exact,2);
 assert.equal(view.metrics[added.id][axis].exact,null);
 assert.equal(view.legend(added,'en'),'Review pending');
});
test('an available route cohort can register without style or inherited orientation data',()=>{
 const style=require('../scripts/templates/mathematical-style.js');
 const data={benchmark_version:'1.4.1',ui_base_edition:'1.3.0',
  models:['a','b','new'].map(id=>({id,label:id,ranking_complete:true})),
  local_mathematical_style_route_matrix:{edition:'1.4.1',schema:'math-gauge.mathematical-style-route-matrix/v2',
   tasks:12,goals:24,models:['a','b'],pairs:[{models:['a','b'],tasks:12,goals:24,similarity:70}]}};
 const matrix=style.prepareRouteMatrix(data);
 assert.deepEqual(matrix.models.map(model=>model.id),['a','b']);
 assert.deepEqual(matrix.pending.map(model=>model.id),['new']);
 let registered;
 const win={MG:{d:data,compareScores:()=>0},MGMathematicalStyle:style,
  document:{getElementById:()=>null,createElement:()=>({})},
  MGMathematicalProfile:{controller:{registerProject(value){registered=value;return true}}}};
 assert.equal(ui.mount(win),registered);
 assert.equal(registered.comparison.id,'route-differences');
});
test('the published 1.4.1 board mounts style alongside routes with partial proof coverage',()=>{
 const {data}=require('../site/data/editions/1.4.1/index.json');
 const style=require('../scripts/templates/mathematical-style.js');
 const extras={prepend(){},querySelector(){return null},append(){}};
 let registered;
 const win={MG:{d:data,compareScores:()=>0},MGMathematicalStyle:style,
  document:{getElementById:()=>extras,createElement:()=>({append(){}})},
  MGMathematicalProfile:{controller:{registerProject(project){registered=project;return true}}}};
 const project=ui.mount(win);
 assert.equal(project,registered);
 assert.equal(project.id,'exploration');
 assert.equal(project.combined,true);
 assert.equal(project.comparison.id,'route-differences');
 const {coverage}=project.metrics['deepseek-v4.1-flash-1214'].route_check;
 assert.deepEqual(coverage,{unit:'style_observation',reviewed:8,planned:10});
});
test('route coverage gates the display while retaining genuine zero on comparable pairs',()=>{
 const style=require('../scripts/templates/mathematical-style.js');
 const pairs=[
  {models:['a','b'],tasks:6,goals:12,similarity:30},
  {models:['a','c'],tasks:9,goals:11,similarity:20},
  {models:['b','c'],tasks:9,goals:18,similarity:0},
 ];
 const data={benchmark_version:'1.4.1',models:['a','b','c'].map(id=>({id,ranking_complete:true})),
  local_mathematical_style_route_matrix:{edition:'1.4.1',schema:'math-gauge.mathematical-style-route-matrix/v2',
   tasks:12,goals:24,models:['a','b','c'],pairs}};
 const before=structuredClone(data);
 const matrix=style.prepareRouteMatrix(data);
 assert.deepEqual([...matrix.pairs.values()].map(({coverage,estimate})=>[coverage,estimate]),
  [['limited',70],['insufficient',null],['adequate',100]]);
 assert.deepEqual(data,before);
});
test('the display adapter preserves integer levels, genuine zero and unknown without rewriting the source',()=>{
 const data=fixture(),report=data.exploration_orientation.models[0];report.axes.horizontal_expansion={grade:0,state:'reviewed_absence'};
 report.axes.experimental_exploration={grade:null,state:'missing_source'};
 const before=structuredClone(data),project=ui.createProject(ui.prepare(data));
 assert.equal(project.maximum,4);assert.deepEqual(project.ticks,[1,2,3,4]);
 assert.equal(project.metrics[ids[0]].horizontal_expansion.exact,0);
 assert.equal(project.metrics[ids[0]].experimental_exploration.exact,null);
 assert.equal(project.coverage(project.metrics[ids[0]].horizontal_expansion,'en'),'Not observed here');
 assert.equal(project.coverage(project.metrics[ids[0]].experimental_exploration,'en'),'Source missing');
 assert.deepEqual(data,before);
});
test('mount delegates to the existing profile controller instead of creating another picker or selection state',()=>{
 const data=fixture(),extras={hidden:true},registered=[];
 const win={MG:{d:data},document:{getElementById:()=>extras},MGMathematicalProfile:{controller:{registerProject(project){registered.push(project);return true}}}};
 const project=ui.mount(win);assert.equal(registered[0],project);assert.equal(project.extras,extras);
 assert.equal(ui.readSelection,undefined);assert.equal(ui.selectionUrl,undefined);
 delete win.MGMathematicalProfile;assert.equal(ui.mount(win),null);
});
