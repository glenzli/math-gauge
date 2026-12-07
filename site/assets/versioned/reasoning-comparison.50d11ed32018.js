/* The single thinking index for tasks with verifiable solutions. */
(() => {
 'use strict';
 const board = window.MG;
 const data = board?.d.reasoning_comparison;
 const anchor = document.getElementById('task-resource-allocation') || document.getElementById('cost-frontier');
 if (data?.schema !== 'math-gauge.reasoning-comparison/v4' ||
     board.d.benchmark_version !== data.edition || !anchor) return;
 const {formatTokens} = globalThis.MathGaugeTokenFormat;

 const weights = data.output_weights;
 const effort = data.effort_weights;
 const sample = data.sample;
 const repeatedCaps = data.repeated_cap_collections;
 const capWeight = data.output_cap_weight;
 const capRepeatWeight = data.output_cap_repeat_weight;
 const capStopWeight = data.output_cap_stop_weight;
 const timingItems = sample.directed_timing_items + sample.solved_open_proofs;
 const sampleNote = sample.solved_open_proofs
  ? [`耗时取 ${sample.directed_timing_items} 个定向样本和 1 道已核验完整解的开放证明。用量和产出汇总全部定向任务及该开放证明，开放证明按原榜的 ${sample.open_proof_weight} 分权重计入产出。`,
    `Time uses ${sample.directed_timing_items} directed samples and one open proof with a verified complete solution. Usage and scores cover all directed tasks and that open proof, which retains its original weight of ${sample.open_proof_weight} points.`]
  : [`耗时取 ${sample.directed_timing_items} 个定向样本。用量和产出汇总全部定向任务。`,
    `Time uses ${sample.directed_timing_items} directed samples. Usage and scores cover all directed tasks.`];
 const collectionNote = data.collection_basis === 'directed-retries-and-adopted-open'
  ? [' 定向题最多计最后两次有效作答。开放题计采用作答和该次规则内收卷。尾段缺回执按已记录消耗近似。',
    ' Directed tasks count up to the last two effective attempts. Open tasks use their adopted attempt and its eligible collection. Estimates use recorded resources when a tail receipt is missing.']
  : data.collection_basis === 'last-two-effective-attempts'
  ? [' 每题最多计最后两次有效作答，收卷归所属作答。回执缺失按已记录消耗估算。',
    ' Counts up to the last two effective attempts per task, with collection attached to its attempt. Estimates use recorded resources.']
  : data.collection_basis === 'last-timeout-and-collection'
  ? [' 超时后开启收卷的题，计最后一次超时作答和紧接的实际收卷消耗。',
    ' When a timeout opens collection, time and usage include the last timed-out attempt and its subsequent collection activity.']
  : ['', ''];
 const labels = {
  title: ['雷霆大思考', 'Thunderous thinking'],
  model: ['模型', 'Model'],
  index: ['雷霆值（估算）', 'Thinking index (estimate)'],
  champion: ['雷神', 'Thunder God'],
  mean: ['样本平均耗时（分钟）', 'Sample mean time (min)'],
  totalTokens: ['总 token', 'Total tokens'],
  scores: ['RMC / SMC', 'RMC / SMC'],
  credit: ['加权产出', 'Weighted output'],
  outputCaps: ['输出触顶', 'Output caps'],
  capRepeats: ['多次触顶', 'Repeated caps'],
  capStops: ['触顶停答', 'Cap-stopped tasks'],
  repeatedCaps: ['重复触顶收卷', 'Collection after repeated caps'],
  caps: ['已核实触顶回执', 'Confirmed output-cap receipts'],
  capSize: ['单次上限（token）', 'Generation cap (tokens)'],
  capTime: ['触顶作答耗时（分钟）', 'Attempt time (min)'],
  attempt: ['作答', 'Attempt'],
  selected: ['采用作答', 'Adopted attempt'],
  other: ['同题其他有效作答', 'Other effective attempt on this task'],
  empty: ['当前筛选下暂无可显示的模型。', 'No configurations match these filters.'],
  hint: [`${capWeight == null ? '' : '基础'}雷霆值等于相对投入乘以（100 − 加权产出）。产出取 ${weights.rmc}% RMC ＋ ${weights.smc}% SMC，最低计 0。耗时和总 token 各除以其中位数，再按 ${effort.time}∶${effort.tokens} 取加权几何平均。`,
   `The ${capWeight == null ? '' : 'base '}index is relative effort × (100 − weighted output). Output is ${weights.rmc}% RMC and ${weights.smc}% SMC, floored at zero. Effort is the weighted geometric mean of time and total tokens after dividing each by its median, with a ${effort.time}:${effort.tokens} weighting.`],
  foot: [`${sampleNote[0]}${collectionNote[0]} 总 token 汇总已记录的输入（含缓存）与输出。中位数取记录完整的配置。`,
   `${sampleNote[1]}${collectionNote[1]} Total tokens sum recorded input, including cache, and output. Medians use complete configurations.`],
  outputCapsFoot: [`在计时样本内，原生触顶使该次作答的已记录 token 上调 ${100 * capWeight}% 后计入雷霆投入。续接后完成也计。表中显示已核实的题数，悬停可查看核验覆盖。— 表示暂无核验记录。`,
   `For sampled tasks, a native cap adds ${100 * capWeight}% of the affected attempt's recorded tokens to the index's effort term, including attempts that later complete. The table shows confirmed counts. Hover for verification coverage. A dash indicates unverified coverage.`],
  capCoverage: ['已核验 {verified}/{total} 项','Verified {verified}/{total} samples'],
  capRepeatsFoot: [`同一次作答至少两次触顶时，该次作答的上调比例增加 ${100 * capRepeatWeight} 个百分点。`,
   `Two or more caps in the same attempt add ${100 * capRepeatWeight} percentage points to that attempt's token adjustment.`],
  capStopsFoot: [`因触顶进入收卷或终止作答时，再增加 ${100 * capStopWeight} 个百分点。三列按题计数。`,
   `A cap that triggers collection or terminates the attempt adds ${100 * capStopWeight} percentage points. The columns count tasks.`],
  repeatedCapsFoot: ['重复触顶收卷列为受影响题数／可核验计时样本数。同一次有效作答至少两次触顶并因此转入收卷，每题最多计一次。— 表示证据不足。这一列用于交付诊断。',
   'The repeated-cap column shows affected tasks / verifiable timing samples. A task counts once if two or more generation caps in one effective attempt triggered collection. A dash indicates insufficient evidence. This column measures delivery behavior.'],
  capFoot: ['仅列有回执支持的实际触顶事件。', 'Only output caps confirmed by a retained receipt appear here.'],
 };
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
 const coverage = make('p', null, 'reasoning-coverage');
 coverage.setAttribute('aria-live', 'polite');
 const scroll = make('div', null, 'reasoning-scroll');
 scroll.tabIndex = 0;
 scroll.setAttribute('role', 'region');
 scroll.setAttribute('aria-labelledby', title.id);
 const foot = make('p', null, 'reasoning-foot');
 const capDetails = make('details', null, 'reasoning-caps');
 const capSummary = make('summary');
 const capBody = make('div', null, 'reasoning-cap-body');
 capDetails.append(capSummary, capBody);
 body.append(coverage, scroll, foot, capDetails);
 panel.append(head, body);
 anchor.after(panel);

 const style = make('style');
 style.textContent = `
 .reasoning-board{scroll-margin-top:var(--masthead-offset,90px)}
 .reasoning-body{padding:0 24px 18px;min-width:0}
 .reasoning-scroll:focus-visible,.reasoning-caps summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
 .reasoning-coverage{margin:0 0 8px;font-size:12px;color:var(--muted)}
 .reasoning-scroll{--table-edge-gutter:max(var(--panel-gutter),22px);max-width:100%;overflow:auto}
 .reasoning-board table{border-collapse:collapse;width:100%;font-size:12px;font-variant-numeric:tabular-nums}
 .reasoning-board :is(th,td){padding:8px 10px;border-bottom:1px solid var(--line);white-space:nowrap;vertical-align:middle;text-align:right}
 .reasoning-board thead th{font-size:11px;color:var(--muted);white-space:normal}
 .reasoning-board :is(th,td):first-child{text-align:left;white-space:nowrap;padding-left:3px}
 .reasoning-board tbody tr:hover{background:var(--accent-soft)}
 .reasoning-model{display:inline-flex;align-items:center;gap:7px}
 .reasoning-model img{flex:none;width:17px;height:17px;object-fit:contain}
 .reasoning-champion{position:relative}
 .reasoning-award{
   display:inline-block;margin-inline-start:2px;vertical-align:3px;
   padding:1px 4px;border:1px solid #bb8b39;border-radius:4px;
   color:var(--rank-gold-ink);font-size:9px;font-weight:700;line-height:1.1;white-space:nowrap
 }
 .thunder-hammer{
   position:absolute;inset-block-start:50%;inset-inline-end:calc(100% + 4px);
   width:14px;height:14px;transform:translateY(-50%) rotate(-28deg);
   filter:drop-shadow(0 0 1px #a3adb9)
 }
 .thunder-hammer::before,.thunder-hammer::after{content:"";position:absolute}
 .thunder-hammer::before{
   inset:2px 1px auto;height:6px;border:1px solid #737c87;border-radius:1.5px;
   background:linear-gradient(#f6f8fb,#a5aeb9)
 }
 .thunder-hammer::after{
   inset:8px auto auto 6px;width:2.5px;height:5px;border-radius:0 0 1px 1px;background:#77828f
 }
 .thunder-spark{
   position:absolute;inset:-5px -2px auto auto;width:9px;height:13px;
   background:linear-gradient(#ffe777,#eca000);transform:rotate(18deg);
   clip-path:polygon(70% 0,14% 55%,47% 51%,20% 100%,98% 33%,61% 39%)
 }
 .reasoning-value{display:grid;grid-template-columns:minmax(72px,1fr) 6ch;gap:8px;align-items:center}
 .reasoning-track{height:7px;border-radius:2px;background:var(--bg)}
 .reasoning-fill{display:block;height:100%;border-radius:2px;background:var(--accent);width:var(--reasoning-value)}
 .reasoning-empty,.reasoning-foot,.reasoning-cap-body p{font-size:12px;color:var(--muted);margin:9px 0 0}
 .reasoning-caps{border-top:1px solid var(--line);padding-top:10px;margin-top:14px;font-size:12px}
 .reasoning-caps summary{font-weight:650;cursor:pointer;width:max-content;max-width:100%}
 .reasoning-cap-body{overflow:auto}
 @media(max-width:640px){.reasoning-body{padding-inline:14px}.reasoning-board :is(th,td){padding-inline:8px}}
 `;
 panel.prepend(style);

 function table(headers, rows, highlightLeader = false) {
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
  if (highlightLeader) body.rows[0]?.classList.add('rank-leader');
  return table;
 }

 function name(model, champion = false) {
  const label = make('span', null, champion ? 'reasoning-model reasoning-champion' : 'reasoning-model');
  if (model.logo?.data_url) {
   const logo = make('img');
   logo.src = model.logo.data_url;
   logo.alt = '';
   label.append(logo);
  }
  const modelName = make('span', model.label, 'reasoning-name');
  if (champion) {
   const hammer = make('span', null, 'thunder-hammer');
   hammer.setAttribute('aria-hidden', 'true');
   hammer.append(make('span', null, 'thunder-spark'));
   label.prepend(hammer);
   modelName.append(' ', make('sup', tr('champion'), 'reasoning-award'));
  }
  label.append(modelName);
  return label;
 }

 function bar(row, maximum) {
  const item = make('span', null, 'reasoning-value');
  const track = make('span', null, 'reasoning-track');
  track.setAttribute('aria-hidden', 'true');
  track.style.setProperty('--reasoning-value', (100 * row.index / maximum) + '%');
  track.append(make('span', null, 'reasoning-fill'));
  item.append(track, make('strong', fmt(row.index, 1)));
  return item;
 }

 function capSample(affected, verified, total) {
  if (!verified) return fmt(null);
  const value = make('span', fmt(affected));
  value.title = tr('capCoverage').replace('{verified}', fmt(verified)).replace('{total}', fmt(total));
  value.setAttribute('aria-label', `${fmt(affected)} · ${value.title}`);
  return value;
 }

 function render() {
  const visible = board.d.models.filter(model => board.modelVisible(model.id));
  const key = [board.state.lang, ...visible.map(model => model.id)].join('|');
  if (key === renderKey) return;
  renderKey = key;
  title.textContent = tr('title');
  const groupModels = data.models;
  const ranked = visible.filter(model => groupModels[model.id]).sort((a, b) =>
   groupModels[b.id].index - groupModels[a.id].index || a.label.localeCompare(b.label));
  const count = Object.keys(groupModels).length;
  const en = board.state.lang === 'en';
  coverage.textContent = en
   ? `${ranked.length}/${count} configurations · ${timingItems} timing samples`
   : `${ranked.length}/${count} 个配置 · ${timingItems} 个计时样本`;
  hint.textContent = tr('hint');
  foot.textContent = tr('foot') + (capWeight != null ? ` ${tr('outputCapsFoot')}` : '') +
   (capRepeatWeight != null ? ` ${tr('capRepeatsFoot')}` : '') +
   (capStopWeight != null ? ` ${tr('capStopsFoot')}` : repeatedCaps ? ` ${tr('repeatedCapsFoot')}` : '');
  const maximum = Math.max(1, ...Object.values(groupModels).map(row => row.index));
  const headers = ['model', 'index', 'mean', 'totalTokens', 'scores', 'credit'];
  if (capWeight != null) headers.push('outputCaps');
  if (capRepeatWeight != null) headers.push('capRepeats');
  if (capStopWeight != null) headers.push('capStops');
  else if (repeatedCaps) headers.push('repeatedCaps');
  const values = ranked.map((model, index) => {
   const row = groupModels[model.id];
   const cells = [name(model, index === 0), bar(row, maximum), fmt(row.mean_seconds / 60, 1),
                  formatTokens(row.total_tokens, board.state.lang),
                  fmt(row.rmc, 2) + ' / ' + fmt(row.smc, 2), fmt(row.output_credit, 2)];
   const caps = row.output_cap_counts;
   if (capWeight != null) cells.push(capSample(caps?.affected, caps?.verified, caps?.sample_size));
   if (capRepeatWeight != null) cells.push(capSample(caps?.repeated, caps?.repeated_verified, caps?.sample_size));
   if (capStopWeight != null) {
    cells.push(capSample(caps?.stopped, caps?.stopped_verified, caps?.sample_size));
   } else if (repeatedCaps) {
    const counts = repeatedCaps[model.id];
    cells.push(counts ? `${fmt(counts.affected)} / ${fmt(counts.verified)}` : fmt(null));
   }
   return cells;
  });
  scroll.replaceChildren(values.length
   ? table(headers, values, true)
   : make('p', tr('empty'), 'reasoning-empty'));
  const shown = new Map(visible.map(model => [model.id, model]));
  const events = data.confirmed_output_caps.filter(event => shown.has(event.model_id));
  capDetails.hidden = events.length === 0;
  capSummary.textContent = `${tr('caps')} · ${events.length}`;
  capBody.replaceChildren(table(['model', 'capSize', 'capTime', 'attempt'], events.map(event =>
   [name(shown.get(event.model_id)), formatTokens(event.limit_tokens, board.state.lang), fmt(event.elapsed_seconds / 60, 1),
    tr(event.selected_attempt ? 'selected' : 'other')])),
  make('p', tr('capFoot')));
 }

 render();
 window.addEventListener('mg:updated', render);
 if (location.hash === '#' + panel.id) requestAnimationFrame(() => panel.scrollIntoView());
})();
