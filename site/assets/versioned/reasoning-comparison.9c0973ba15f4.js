/* The summary-based low-output thinking index. */
(() => {
 'use strict';
 const board = window.MG;
 const data = board?.d.reasoning_comparison;
 const anchor = document.getElementById('task-resource-allocation') || document.getElementById('cost-frontier');
 if (data?.schema !== 'math-gauge.reasoning-comparison/v3' ||
     board.d.benchmark_version !== data.edition || !anchor) return;

 const weights = data.output_weights;
 const effort = data.effort_weights;
 const labels = {
  title: ['雷霆大思考', 'Thunderous thinking'],
  total: ['全卷', 'Whole benchmark'],
  directed: ['定向任务', 'Directed tasks'],
  open: ['开放任务', 'Open tasks'],
  scope: ['任务范围', 'Task group'],
  model: ['模型', 'Model'],
  index: ['雷霆值（估算）', 'Thinking index (estimate)'],
  mean: ['样本平均耗时（分钟）', 'Sample mean time (min)'],
  totalTokens: ['总 token', 'Total tokens'],
  reasoningTokens: ['思考 token', 'Reasoning tokens'],
  scores: ['RMC / SMC', 'RMC / SMC'],
  credit: ['加权产出', 'Weighted output'],
  lowerBound: ['下限', 'Lower bound'],
  caps: ['已核实触顶回执', 'Confirmed output-cap receipts'],
  capSize: ['单次上限（token）', 'Generation cap (tokens)'],
  capTime: ['触顶作答耗时（分钟）', 'Attempt time (min)'],
  attempt: ['作答', 'Attempt'],
  selected: ['采用作答', 'Adopted attempt'],
  other: ['同题其他有效作答', 'Other effective attempt on this task'],
  empty: ['当前筛选下暂无可显示的模型。', 'No configurations match these filters.'],
  hint: [`雷霆值等于相对投入乘以（100 − 加权产出）。产出取 ${weights.rmc}% RMC ＋ ${weights.smc}% SMC，最低计 0。耗时和总 token 各除以其中位数，再按 ${effort.time}∶${effort.tokens} 取加权几何平均。`,
   `The index is relative effort × (100 − weighted output). Output is ${weights.rmc}% RMC and ${weights.smc}% SMC, floored at zero. Effort is the weighted geometric mean of time and total tokens after dividing each by its median, with a ${effort.time}:${effort.tokens} weighting.`],
  foot: ['耗时沿用「答题耗时参考」的共同样本均值。总 token 是所选范围内每次调用记录的输入（含缓存读取和写入）加输出。中位数只取记录完整的配置。用量不齐时，按已记录用量估算下限。',
   'Time uses the common sample mean from the timing reference. Total tokens sum recorded input, including cache reads and writes, and output across calls in the selected scope. Medians use complete configurations. Partial usage gives a lower bound.'],
  capFoot: ['仅列有回执支持的实际触顶事件。', 'Only output caps confirmed by a retained receipt appear here.'],
 };
 let scope = 'total';
 let renderKey;
 const tr = key => labels[key][board.state.lang === 'en' ? 1 : 0];
 const fmt = (value, digits = 0) => value == null ? '—' : new Intl.NumberFormat(
  board.state.lang === 'en' ? 'en-US' : 'zh-CN', {maximumFractionDigits: digits},
 ).format(value);
 const make = (tag, value, className) => {
  const node = document.createElement(tag);
  if (value != null) node.textContent = value;
  if (className) node.className = className;
  return node;
 };

 const panel = make('section', null, 'panel reasoning-board');
 panel.id = 'reasoning-comparison';
 const head = make('header', null, 'panel-head');
 const intro = make('div');
 const title = make('h2');
 title.id = 'reasoning-comparison-title';
 panel.setAttribute('aria-labelledby', title.id);
 const hint = make('p', null, 'panel-desc');
 intro.append(title, hint);
 head.append(intro);
 const body = make('div', null, 'reasoning-body');
 const toolbar = make('div', null, 'reasoning-toolbar');
 const groupSwitch = make('div', null, 'reasoning-switch');
 groupSwitch.setAttribute('role', 'group');
 const controls = new Map(['total', 'directed', 'open'].map(key => {
  const button = make('button');
  button.type = 'button';
  button.onclick = () => { scope = key; render(); };
  groupSwitch.append(button);
  return [key, button];
 }));
 const coverage = make('span', null, 'reasoning-coverage');
 coverage.setAttribute('aria-live', 'polite');
 toolbar.append(groupSwitch, coverage);
 const scroll = make('div', null, 'reasoning-scroll');
 scroll.tabIndex = 0;
 scroll.setAttribute('role', 'region');
 scroll.setAttribute('aria-labelledby', title.id);
 const foot = make('p', null, 'reasoning-foot');
 const capDetails = make('details', null, 'reasoning-caps');
 const capSummary = make('summary');
 const capBody = make('div', null, 'reasoning-cap-body');
 capDetails.append(capSummary, capBody);
 body.append(toolbar, scroll, foot, capDetails);
 panel.append(head, body);
 anchor.after(panel);
 const link = make('a');
 link.href = '#reasoning-comparison';
 document.querySelector('.resource-chart-links')?.append(link);

 const style = make('style');
 style.textContent = `
 .reasoning-board{scroll-margin-top:var(--masthead-offset,90px)}
 .reasoning-body{padding:0 24px 18px;min-width:0}
 .reasoning-toolbar{display:flex;gap:8px 12px;align-items:center;flex-wrap:wrap;margin-bottom:12px}
 .reasoning-switch{display:inline-flex;align-items:center;flex-wrap:wrap;gap:2px;padding:3px;border:1px solid var(--line);border-radius:9px;background:var(--bg)}
 .reasoning-switch button{border:0;border-radius:6px;background:transparent;color:var(--muted);padding:6px 10px;font-family:inherit;font-size:12px;font-weight:600;line-height:1.4;cursor:pointer;white-space:nowrap}
 .reasoning-switch button[aria-pressed=true]{background:var(--paper);color:var(--ink);box-shadow:0 1px 3px #18233514}
 .reasoning-switch button:focus-visible,.reasoning-scroll:focus-visible,.reasoning-caps summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
 .reasoning-coverage{margin-inline-start:auto;font-size:12px;color:var(--muted);white-space:nowrap}
 .reasoning-scroll{max-width:100%;overflow:auto}
 .reasoning-board table{border-collapse:collapse;width:100%;font-size:12px;font-variant-numeric:tabular-nums}
 .reasoning-board :is(th,td){padding:8px 10px;border-bottom:1px solid var(--line);white-space:nowrap;vertical-align:middle;text-align:right}
 .reasoning-board thead th{font-size:11px;color:var(--muted);white-space:normal}
 .reasoning-board :is(th,td):first-child{text-align:left;white-space:nowrap;padding-left:3px}
 .reasoning-board tbody tr:hover{background:var(--accent-soft)}
 .reasoning-model{display:inline-flex;align-items:center;gap:7px}
 .reasoning-model img{flex:none;width:17px;height:17px;object-fit:contain}
 .reasoning-value{display:grid;grid-template-columns:minmax(72px,1fr) max-content;gap:8px;align-items:center}
 .reasoning-number{display:inline-grid;grid-template-columns:5.5ch auto;align-items:baseline;gap:5px}
 .reasoning-bound{color:var(--muted);font-size:10px;font-weight:500}
 .reasoning-bound[aria-hidden=true]{visibility:hidden}
 .reasoning-track{height:7px;border-radius:2px;background:var(--bg)}
 .reasoning-fill{display:block;height:100%;border-radius:2px;background:var(--accent);width:var(--reasoning-value)}
 .reasoning-empty,.reasoning-foot,.reasoning-cap-body p{font-size:12px;color:var(--muted);margin:9px 0 0}
 .reasoning-caps{border-top:1px solid var(--line);padding-top:10px;margin-top:14px;font-size:12px}
 .reasoning-caps summary{font-weight:650;cursor:pointer;width:max-content;max-width:100%}
 .reasoning-cap-body{overflow:auto}
 @media(max-width:640px){.reasoning-body{padding-inline:14px}.reasoning-board :is(th,td){padding-inline:8px}.reasoning-coverage{margin-inline-start:0}}
 `;
 panel.prepend(style);

 function table(headers, rows) {
  const table = make('table');
  const head = table.createTHead().insertRow();
  for (const key of headers) {
   const th = make('th', tr(key));
   th.scope = 'col';
   head.append(th);
  }
  const body = table.createTBody();
  for (const cells of rows) {
   const row = body.insertRow();
   const th = make('th');
   th.scope = 'row';
   row.append(th);
   cells.forEach((value, i) => (i === 0 ? th : row.insertCell()).append(value));
  }
  return table;
 }

 function name(model) {
  const label = make('span', null, 'reasoning-model');
  if (model.logo?.data_url) {
   const logo = make('img');
   logo.src = model.logo.data_url;
   logo.alt = '';
   label.append(logo);
  }
  label.append(model.label);
  return label;
 }

 function bar(row, maximum) {
  const item = make('span', null, 'reasoning-value');
  const track = make('span', null, 'reasoning-track');
  track.setAttribute('aria-hidden', 'true');
  track.style.setProperty('--reasoning-value', (100 * row.index / maximum) + '%');
  track.append(make('span', null, 'reasoning-fill'));
  const number = make('span', null, 'reasoning-number');
  const bound = make('small', tr('lowerBound'), 'reasoning-bound');
  if (!row.lower_bound) bound.setAttribute('aria-hidden', 'true');
  number.append(make('strong', fmt(row.lower_bound ? Math.floor(row.index * 10) / 10 : row.index, 1)), bound);
  item.append(track, number);
  return item;
 }

 function render() {
  const visible = board.d.models.filter(model => board.modelVisible(model.id));
  const key = [scope, board.state.lang, ...visible.map(model => model.id)].join('|');
  if (key === renderKey) return;
  renderKey = key;
  title.textContent = tr('title');
  link.textContent = tr('title');
  groupSwitch.setAttribute('aria-label', tr('scope'));
  for (const [group, button] of controls) {
   button.textContent = tr(group);
   button.setAttribute('aria-pressed', String(scope === group));
  }
  const stats = data.scopes[scope];
  const groupModels = stats.models;
  const ranked = visible.filter(model => groupModels[model.id]).sort((a, b) =>
   groupModels[b.id].index - groupModels[a.id].index || a.label.localeCompare(b.label));
  const count = Object.keys(groupModels).length;
  const en = board.state.lang === 'en';
  const bounds = ranked.filter(model => groupModels[model.id].lower_bound).length;
  coverage.textContent = en
   ? `${ranked.length}/${count} configurations · ${stats.timing_items} timing items` + (bounds ? ` · ${bounds} lower bounds` : '')
   : `${ranked.length}/${count} 个配置 · ${stats.timing_items} 个计时项` + (bounds ? ` · ${bounds} 个下限` : '');
  hint.textContent = tr('hint');
  foot.textContent = tr('foot');
  const maximum = Math.max(1, ...Object.values(groupModels).map(row => row.index));
  const values = ranked.map(model => {
   const row = groupModels[model.id];
   return [name(model), bar(row, maximum), fmt(row.mean_seconds / 60, 1), fmt(row.total_tokens),
           fmt(row.reasoning_tokens), fmt(row.rmc, 2) + ' / ' + fmt(row.smc, 2), fmt(row.output_credit, 2)];
  });
  scroll.replaceChildren(values.length
   ? table(['model', 'index', 'mean', 'totalTokens', 'reasoningTokens', 'scores', 'credit'], values)
   : make('p', tr('empty'), 'reasoning-empty'));
  const shown = new Map(visible.map(model => [model.id, model]));
  const events = data.confirmed_output_caps.filter(event =>
   shown.has(event.model_id) && (scope === 'total' || event.scope === scope));
  capDetails.hidden = events.length === 0;
  capSummary.textContent = `${tr('caps')} · ${events.length}`;
  capBody.replaceChildren(table(['model', 'scope', 'capSize', 'capTime', 'attempt'], events.map(event =>
   [name(shown.get(event.model_id)), tr(event.scope), fmt(event.limit_tokens), fmt(event.elapsed_seconds / 60, 1),
    tr(event.selected_attempt ? 'selected' : 'other')])),
  make('p', tr('capFoot')));
 }

 render();
 window.addEventListener('mg:updated', render);
 if (location.hash === '#' + panel.id) requestAnimationFrame(() => panel.scrollIntoView());
})();
