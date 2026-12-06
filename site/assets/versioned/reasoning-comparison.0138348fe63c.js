/* Standalone view of the fixed timing and matched reasoning samples. */
(() => {
 'use strict';
 const board = window.MG;
 const data = board?.d.reasoning_comparison;
 const anchor = document.getElementById('task-resource-allocation') || document.getElementById('cost-frontier');
 const timing = document.getElementById('timing-reference-data');
 if (data?.schema !== 'math-gauge.reasoning-comparison/v1' ||
     board.d.benchmark_version !== data.edition || !anchor || !timing) return;

 const clocks = new Map(JSON.parse(timing.textContent).models.map(row => [row.id, row.summaries]));
 const models = board.d.models.filter(model => clocks.has(model.id));
 if (!models.length) return;
 const labels = {
  title: ['雷霆大思考', 'Thunderous thinking'],
  time: ['耗时与交卷', 'Time and delivery'],
  reasoning: ['雷霆值', 'Thinking index'],
  total: ['全部任务', 'All tasks'],
  allProofs: ['全部共同证明', 'All matched proofs'],
  directed: ['定向任务', 'Directed tasks'],
  open: ['开放任务', 'Open tasks'],
  scope: ['任务范围', 'Task group'],
  missing: ['仅看缺卷', 'With missing finals'],
  model: ['模型', 'Model'],
  mean: ['平均耗时（分钟）', 'Mean time (min)'],
  median: ['耗时中位数（分钟）', 'Median time (min)'],
  tokens: ['思考 token 中位数', 'Median reasoning tokens'],
  size: ['终稿字符数中位数', 'Median final characters'],
  submitted: ['交卷', 'Finals'],
  clocks: ['计时覆盖', 'Clock coverage'],
  marks: ['全卷 RMC / SMC', 'Overall RMC / SMC'],
  caps: ['已核实触顶回执', 'Confirmed output-cap receipts'],
  capSize: ['单次上限（token）', 'Generation cap (tokens)'],
  capTime: ['触顶作答耗时（分钟）', 'Attempt time (min)'],
  attempt: ['作答', 'Attempt'],
  selected: ['采用作答', 'Adopted attempt'],
  other: ['同题其他有效作答', 'Other effective attempt on this task'],
  empty: ['当前筛选下没有可比较的模型。', 'No comparable models match these filters.'],
  noMissing: ['这组共同证明都已交卷。耗时与交卷视图覆盖的任务更多。', 'Every proof in this sample was submitted. Time and delivery covers a broader set of tasks.'],
  timingHint: ['按固定计时样本的每题平均有效耗时排列。', 'Ordered by mean active time per item on the fixed timing sample.'],
  reasonHint: ['每题将耗时与思考 token 各除以同题中位数，取几何平均。雷霆值为各题结果的中位数，固定基准为 100。', 'Each proof uses the geometric mean of its time and reasoning tokens relative to the per-proof medians. The index is the median across proofs, with a fixed reference of 100.'],
  timingFoot: ['开放研究三轮合计为一个计时项。计时样本缺少记录时显示覆盖，平均耗时留空。', 'The three open-research rounds count as one timing item. Incomplete clocks show coverage with the mean left blank.'],
  reasonFoot: ['终稿长度按 Unicode 字符数统计，缺卷计入交卷分母。', 'Final length counts Unicode characters. Missing finals stay in the delivery denominator.'],
  capFoot: ['仅列有回执支持的实际触顶事件。', 'Only output caps confirmed by a retained receipt appear here.'],
 };

 let mode = 'time';
 const groups = {time: 'open', reasoning: 'total'};
 let missingOnly = false;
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
 const views = make('div', null, 'reasoning-switch');
 views.setAttribute('role', 'group');
 head.append(intro, views);
 const body = make('div', null, 'reasoning-body');
 const toolbar = make('div', null, 'reasoning-toolbar');
 const groupSwitch = make('div', null, 'reasoning-switch');
 groupSwitch.setAttribute('role', 'group');
 const missing = make('button', null, 'reasoning-filter');
 missing.type = 'button';
 missing.onclick = () => { missingOnly = !missingOnly; render(); };
 const coverage = make('span', null, 'reasoning-coverage');
 coverage.setAttribute('aria-live', 'polite');
 toolbar.append(groupSwitch, missing, coverage);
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
 .reasoning-board>.panel-head{gap:16px;align-items:center;flex-wrap:wrap}
 .reasoning-board>.panel-head>div:first-child{flex:1 1 22rem}
 .reasoning-body{padding:0 24px 18px;min-width:0}
 .reasoning-toolbar{display:flex;gap:8px 12px;align-items:center;flex-wrap:wrap;margin-bottom:12px}
 .reasoning-switch{display:inline-flex;align-items:center;flex-wrap:wrap;gap:2px;padding:3px;border:1px solid var(--line);border-radius:9px;background:var(--bg)}
 .reasoning-switch button,.reasoning-filter{border:0;border-radius:6px;background:transparent;color:var(--muted);padding:6px 10px;font-family:inherit;font-size:12px;font-weight:600;line-height:1.4;cursor:pointer;white-space:nowrap}
 .reasoning-filter{border:1px solid var(--line);border-radius:8px}
 .reasoning-switch button[aria-pressed=true],.reasoning-filter[aria-pressed=true]{background:var(--paper);color:var(--ink);box-shadow:0 1px 3px #18233514}
 .reasoning-filter[aria-pressed=true]{background:var(--accent-soft)}
 .reasoning-switch button:focus-visible,.reasoning-filter:focus-visible,.reasoning-scroll:focus-visible,.reasoning-caps summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
 .reasoning-coverage{margin-inline-start:auto;font-size:12px;color:var(--muted);white-space:nowrap}
 .reasoning-scroll{max-width:100%;overflow:auto}
 .reasoning-board table{border-collapse:collapse;width:100%;font-size:12px;font-variant-numeric:tabular-nums}
 .reasoning-board :is(th,td){padding:8px 10px;border-bottom:1px solid var(--line);white-space:nowrap;vertical-align:middle;text-align:right}
 .reasoning-board th{font-size:11px}
 .reasoning-board thead th{color:var(--muted);white-space:normal}
 .reasoning-board :is(th,td):first-child{text-align:left;white-space:nowrap;padding-left:3px}
 .reasoning-board tbody tr:hover{background:var(--accent-soft)}
 .reasoning-model{display:inline-flex;align-items:center;gap:7px}
 .reasoning-model img{flex:none;width:17px;height:17px;object-fit:contain}
 .reasoning-value{display:grid;grid-template-columns:minmax(82px,1fr) 3.8em;gap:8px;align-items:center}
 .reasoning-track{position:relative;height:7px;border-radius:2px;background:var(--bg)}
 .reasoning-fill{display:block;height:100%;border-radius:2px;background:var(--accent);width:var(--reasoning-value)}
 .reasoning-reference{position:absolute;inset-block:-2px;left:var(--reasoning-reference);border-left:1px solid var(--muted)}
 .reasoning-empty,.reasoning-foot,.reasoning-cap-body p{font-size:12px;color:var(--muted);margin:9px 0 0}
 .reasoning-caps{border-top:1px solid var(--line);padding-top:10px;margin-top:14px;font-size:12px}
 .reasoning-caps summary{font-weight:650;cursor:pointer;width:max-content;max-width:100%}
 .reasoning-cap-body{overflow:auto}
 @media(max-width:640px){.reasoning-body{padding-inline:14px}.reasoning-board :is(th,td){padding-inline:8px}.reasoning-coverage{margin-inline-start:0}}
 `;
 panel.prepend(style);

 function buttons(container, options, selected, change, display = tr) {
  const existing = new Map([...container.children].map(button => [button.dataset.value, button]));
  for (const key of options) {
   const button = existing.get(key) || make('button');
   if (!existing.has(key)) {
    button.type = 'button';
    button.dataset.value = key;
    button.onclick = () => { change(key); render(); };
    container.append(button);
   }
   button.textContent = display(key);
   button.setAttribute('aria-pressed', String(key === selected));
  }
 }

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

 function marks(model) {
  const retry = 'nonlogical_retry_3';
  const values = [model.retry?.combined?.metrics?.overall, model.strict?.[retry]?.metrics?.overall];
  return values.map(metric => metric?.exact != null ? fmt(metric.exact, 2) :
   metric?.lower != null && metric?.upper != null ? fmt(metric.lower, 2) + '–' + fmt(metric.upper, 2) : '—').join(' / ');
 }

 function bar(value, maximum, reference) {
  if (value == null) return '—';
  const item = make('span', null, 'reasoning-value');
  const track = make('span', null, 'reasoning-track');
  track.setAttribute('aria-hidden', 'true');
  track.style.setProperty('--reasoning-value', (100 * value / maximum) + '%');
  track.append(make('span', null, 'reasoning-fill'));
  if (reference != null) {
   track.style.setProperty('--reasoning-reference', (100 * reference / maximum) + '%');
   track.append(make('span', null, 'reasoning-reference'));
  }
  item.append(track, make('strong', fmt(value, reference == null ? 1 : 0)));
  return item;
 }

 function render() {
  const scope = groups[mode];
  const reasoning = mode === 'reasoning';
  const visible = models.filter(model => board.modelVisible(model.id));
  const key = [mode, scope, missingOnly, board.state.lang, ...visible.map(model => model.id)].join('|');
  if (key === renderKey) return;
  renderKey = key;
  title.textContent = tr('title');
  link.textContent = tr('title');
  views.setAttribute('aria-label', tr('title'));
  groupSwitch.setAttribute('aria-label', tr('scope'));
  buttons(views, ['time', 'reasoning'], mode, key => { mode = key; });
  buttons(groupSwitch, ['total', 'directed', 'open'], scope, key => { groups[mode] = key; },
   key => tr(reasoning && key === 'total' ? 'allProofs' : key));
  missing.textContent = tr('missing');
  missing.setAttribute('aria-pressed', String(missingOnly));
  const sample = reasoning ? data.sample_counts[scope] : clocks.get(models[0].id)[scope].planned;
  const rows = (reasoning ? visible.filter(model => data.models[model.id]) : visible).map(model => {
   const row = reasoning ? data.models[model.id][scope] : clocks.get(model.id)[scope];
   return {model, row, value: reasoning ? row.index : row.complete_mean_seconds == null ? null : row.complete_mean_seconds / 60,
    missing: reasoning ? row.delivered < sample : row.nondelivery > 0};
  });
  const ranked = rows.filter(entry => !missingOnly || entry.missing).sort((a, b) =>
   (b.value ?? -Infinity) - (a.value ?? -Infinity) || a.model.label.localeCompare(b.model.label));
  const maximum = reasoning
   ? Math.max(100, ...Object.values(data.models).map(row => row[scope].index))
   : Math.max(1, ...[...clocks.values()].map(row => (row[scope]?.complete_mean_seconds ?? 0) / 60));
  coverage.textContent = board.state.lang === 'en'
   ? `${ranked.length} configurations · ${sample} ${reasoning ? 'proofs' : 'items'}`
   : `${ranked.length} 个配置 · ${sample} ${reasoning ? '道证明' : '个计时项'}`;
  hint.textContent = tr(reasoning ? 'reasonHint' : 'timingHint');
  foot.textContent = tr(reasoning ? 'reasonFoot' : 'timingFoot');
  if (reasoning) {
   const count = Object.keys(data.models).length;
   foot.append(board.state.lang === 'en'
    ? ` The reference uses ${count} configurations across all filters.`
    : `筛选模型时，基准始终使用原定的 ${count} 个配置。`);
  }
  const values = ranked.map(({model, row, value}) => reasoning
   ? [name(model), bar(value, maximum, 100), fmt(row.median_seconds / 60, 1),
      fmt(row.median_reasoning_tokens), `${row.delivered}/${sample}`,
      fmt(row.median_final_characters), marks(model)]
   : [name(model), bar(value, maximum), `${row.timed - row.nondelivery}/${sample}`,
      `${row.timed}/${sample}`, marks(model)]);
  scroll.replaceChildren(values.length
   ? table(reasoning ? ['model', 'reasoning', 'median', 'tokens', 'submitted', 'size', 'marks']
                     : ['model', 'mean', 'submitted', 'clocks', 'marks'], values)
   : make('p', tr(reasoning && missingOnly && rows.length ? 'noMissing' : 'empty'), 'reasoning-empty'));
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
