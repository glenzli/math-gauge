const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {test} = require('node:test');
const vm = require('node:vm');
const routeStyle = require('../scripts/templates/mathematical-style.js');

const source = fs.readFileSync(path.join(__dirname, '../scripts/templates/model-detail-summary.js'), 'utf8');

function render(unsubmitted = [], routes, harnessSetup = {policies:{}}) {
  class Element {
    constructor(tag, text, cls) {
      this.tag = tag;
      this.text = text;
      this.classes = new Set(cls?.split(' ') ?? []);
      this.classList = this.classes;
      this.children = [];
      this.style = {setProperty(){}};
      this.dataset = {};
    }
    append(...items) { this.children.push(...items); }
    replaceChildren(...items) { this.children = items; }
    setAttribute() {}
    closest() { return this; }
  }
  const node = (...args) => new Element(...args);
  const main = node('main');
  const peer = {id:'peer', label:'Peer', similarity:20, tone:{}};
  const peers = routes ?? [peer];
  const group = {normal:1, nonnormal:0, planned:1, tasks:1, reviewed:1};
  const scores = Object.fromEntries(['strict','partial','capability'].map(mode=>[mode,{value:10,settled:true}]));
  const d = {benchmark_version:'1.4.1', model_detail:{
    label:'Example', scores, categories:[], routes:peers, supporting_routes:peers, timing:[],
    delivery_groups:{public:group,private:group}, deliveries:{normal:2,planned:2},
    attempts:{}, notes:[], harness_setup:harnessSetup, unsubmitted_reasons:unsubmitted,
  }};
  vm.runInNewContext(source, {
    MG:{d,state:{lang:'zh'},node,f:String,start:show=>show(),
      href:target=>new URL(target,'https://example.test/models/example/index.html').href,table(){}},
    document:{querySelector:()=>main,createDocumentFragment:()=>node('fragment')},
    window:{addEventListener(){},MGMathematicalStyle:routeStyle}, URL,
  });
  return id=>main.children.find(child=>child.id===id);
}

test('both route headings use the inset shared by the other detail content', ()=>{
  const panel = render()('detail-routes');
  const headings = panel.children.filter(child=>child.tag==='h3');
  assert.equal(headings.length,2);
  assert.ok(headings.every(heading=>heading.classes.has('detail-inset')));
  assert.ok(panel.children[1].classes.has('detail-route-intro'));
});

test('detail route groups omit insufficient pairs and mark a limited rating', ()=>{
  const peer = (id,tasks,goals) => ({id, label:id, similarity:20, tone:{}, fixed_sample:true,
    coverage:{tasks,goals,total_tasks:12,total_goals:24}});
  const panel = render([], [peer('unrated',9,11),peer('limited',6,12)])('detail-routes');
  const group = panel.children.find(child=>child.tag==='fragment');
  const labels = group.children[0].children[0].children[1].children;
  assert.deepEqual(labels.map(child=>child.text), ['limited']);
  assert.equal(labels[0].dataset.routeCoverage,'limited');
  const badge = group.children[0].children[0].children[0];
  assert.equal(badge.style.backgroundColor,routeStyle.similarityTone(80).background);
  assert.equal(badge.style.color,routeStyle.similarityTone(80).color);
  assert.ok(group.children[1].classes.has('detail-route-scope'));
});

test('only confirmed missing submissions receive a reason list', ()=>{
  const reason = {label:{zh:'书面证明',en:'Written proof'},reason:{zh:'超时未交卷',en:'Timed out'},count:1};
  const find = panel=>panel.children.find(child=>child.classes.has('detail-inset'));
  const shown = find(render([reason])('model-delivery'));
  assert.equal(shown.children[1].children.length,1);
  assert.equal(shown.children[1].children[0].children[0].text,reason.label.zh);
  assert.equal(find(render()('model-delivery')),undefined);
});

test('missing optional harness policies keep the run details visible', ()=>{
  for (const setup of [{inherited:false}, null]) {
    const panel = render([], undefined, setup)('detail-runtime');
    const runtime = panel.children.find(child=>child.classes.has('detail-runtime-list'));
    assert.ok(runtime.children.some(child=>child.tag==='dt'&&child.text==='重试与排除'));
    assert.ok(!runtime.children.some(child=>child.tag==='dt'&&child.text==='运行环境'));
  }
});
