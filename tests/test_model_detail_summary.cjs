const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {test} = require('node:test');
const vm = require('node:vm');

const source = fs.readFileSync(path.join(__dirname, '../scripts/templates/model-detail-summary.js'), 'utf8');

function render(unsubmitted = []) {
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
  const group = {normal:1, nonnormal:0, planned:1, tasks:1, reviewed:1};
  const scores = Object.fromEntries(['strict','partial','capability'].map(mode=>[mode,{value:10,settled:true}]));
  const d = {benchmark_version:'1.4.1', model_detail:{
    label:'Example', scores, categories:[], routes:[peer], supporting_routes:[peer], timing:[],
    delivery_groups:{public:group,private:group}, deliveries:{normal:2,planned:2},
    attempts:{}, notes:[], harness_setup:{policies:{}}, unsubmitted_reasons:unsubmitted,
  }};
  vm.runInNewContext(source, {
    MG:{d,state:{lang:'zh'},node,f:String,start:show=>show(),
      href:target=>new URL(target,'https://example.test/models/example/index.html').href,table(){}},
    document:{querySelector:()=>main}, window:{addEventListener(){}}, URL,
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

test('only confirmed missing submissions receive a reason list', ()=>{
  const reason = {label:{zh:'书面证明',en:'Written proof'},reason:{zh:'超时未交卷',en:'Timed out'},count:1};
  const find = panel=>panel.children.find(child=>child.classes.has('detail-inset'));
  const shown = find(render([reason])('model-delivery'));
  assert.equal(shown.children[1].children.length,1);
  assert.equal(shown.children[1].children[0].children[0].text,reason.label.zh);
  assert.equal(find(render()('model-delivery')),undefined);
});
