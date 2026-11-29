/* Compatible UI editions keep the original evidence-component identities. */
const assert=require('node:assert/strict');
const {test}=require('node:test');
const fs=require('node:fs');
const path=require('node:path');
const profile=require('../scripts/templates/mathematical-profile.js');
const exploration=require('../scripts/templates/exploration-orientation.js');
const research=require('../scripts/templates/research-preview.js');
const baseline=JSON.parse(fs.readFileSync(path.join(__dirname,'../site/versions/1.3.0/data.json')));

test('the next local edition reuses ten axes without relabeling source evidence',()=>{
 const data=structuredClone(baseline);data.benchmark_version='1.4.0';data.ui_base_edition='1.3.0';
 const compare=(a,b)=>a.id.localeCompare(b.id);
 const old=profile.prepare(baseline,compare),next=profile.prepare(data,compare);
 assert.ok(old&&next);assert.equal(next.axes.length,10);
 assert.deepEqual(next.axes,old.axes);
 assert.deepEqual(next.models.map(m=>m.profile_metrics),old.models.map(m=>m.profile_metrics));
 assert.equal(profile.stageFor(data),'revision');
 assert.equal(data.independent_research_abilities.edition,'1.3.0');
 const directions=exploration.prepare(data);
 assert.ok(directions);assert.equal(directions.models.length,19);
 assert.deepEqual(directions.component,baseline.exploration_orientation);
 assert.ok(research.categoryComponents(data));
});

test('a compatible UI base does not bypass evidence-component version checks',()=>{
 const data=structuredClone(baseline);data.benchmark_version='1.4.0';data.ui_base_edition='1.3.0';
 data.exploration_orientation.edition='1.4.0';
 assert.equal(exploration.prepare(data),null);
 data.research_preview.edition='1.4.0';
 assert.equal(research.categoryComponents(data),null);
});

test('local completion directly reads the current strict total, including zero and unknown bounds',()=>{
 const data=structuredClone(baseline);data.benchmark_version='1.4.0';data.ui_base_edition='1.3.0';
 data.completion_axis='official-overall-SMC';
 const ids=data.models.slice(0,3).map(m=>m.id);
 const values=[{exact:0,lower:0,upper:0,confirmed:0},{exact:72,lower:72,upper:72,confirmed:72},
  {exact:null,lower:20,upper:90,confirmed:20}];
 for(let i=0;i<3;i++)data.models[i].strict.nonlogical_retry_3.metrics.earned={...values[i],
  coverage:{planned:5,adjudicated:i===2?2:5,unknown:i===2?3:0}};
 const ready=profile.prepare(data,(a,b)=>a.id.localeCompare(b.id));assert.ok(ready);
 const byId=new Map(ready.models.map(m=>[m.id,m]));
 values.forEach((value,i)=>{const actual=byId.get(ids[i]).profile_metrics.completion;
  for(const key of ['exact','lower','upper','confirmed'])assert.equal(actual[key],value[key]);
  assert.equal(actual.coverage.planned,5);
 });
 assert.equal(baseline.benchmark_version,'1.3.0');
});
