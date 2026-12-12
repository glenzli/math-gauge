# 当前结果页面

1.4.1 有独立的榜单、模型详情和下载数据。Luna、Kimi 和 Sonnet 的已评补测已计入本版榜单。Kimi 的 GR021 催收稿和中性续答均已评审，题分按 80／20 合成。页面由 `scripts/project_retest_edition.py` 装配。 [补测记录](versions/1.4.1/adoption.json) · [本版执行协议](../protocol/execution-policy-v1.4.1.md)

Astra 6.3 的 xHigh 和 Max 各有 50 份按时首次交卷，分别结算 9 份和 10 份中性续答。Max 采用一次完整独立重考。模型详情汇总计时、用量覆盖、研究分项和画像复核范围。 [xHigh 详情](models/astra-6.3-xhigh/index.html) · [Max 详情](models/astra-6.3-max/index.html) · [1.4.1 数据](versions/1.4.1/data.json)

由 `scripts/render_results_site.py` 从用户选定的正式档案生成，离线打开 `index.html` 或使用本地静态服务器均可阅读。页面不调用模型，不实现评分公式。

- `index.html`：默认按 SMC 排序的排行榜、MC／RMC／SMC 三口径和大类贡献。大类点击后就地展开子类。
- `models/<model>/index.html`：合并成绩、专项贡献、自查与三轮轨迹、公开逐题成绩、扣罚与来源。
- `models/<model>/cases/<case>.html`：公开题的判定理由及逐项评审；题面、原答及长附件按需展开。
- `method.html`：计分、工具、重跑、未知值与公开证据边界。

页面统一采用 `nonlogical_retry_3` 的规则选定成绩。1.4.1 的交付列显示「主动交卷／催收交卷／总卷数」。催收交卷计入窗口内的有效终稿，可获 MC 和 RMC，SMC 记 0。导航使用 `?score=capability|partial|strict` 保留口径选择。总榜和分类榜按模型排列横柱，三项分别采用浅品牌色 MC、中等浓度的品牌色 RMC 和深色缎面 SMC。SMC 读数加重，三柱共用零线，组内间隙为 2px，数值在右侧对齐。成本和耗时散点图用粗虚线标 Pareto 前沿，用细实线连接需要指认的型号和点。

SMC（Strict Mathematical Completion）为严格数学交付的展示简称，归档模式仍为 `strict`。三口径共用同一原答，未知保持未知；SMC使用原始整题判定，不能把底层部分完成度显示成SMC分数。

当前评测满分 100，权重为书面证明 30、Lean 25、辅助研究 25、独立开放研究 10、开放证明 10。公开 20 题、私有 25 题，共 45 题、41 个数学家族及 50 次规定交付。私有题只呈现合并贡献与数量。`versions/1.4.1/downloads/` 提供各模型三种口径和两种尝试条件的合并成绩及资源参考。

公开逐题成绩来自正式记录附带的 `public-task-scores.json`，仅复制共享评分器已保存报告的公开任务字段，并绑定与合并结果相同的父报告哈希。网站生成只访问公开仓库；来源更新时先由 `scripts/score_current_records.py` 保留或投影，再生成网站。

生成：`python3 scripts/render_results_site.py`。需要 Python3 与本地 Node；构建期 Markdown／公式渲染使用 `scripts/vendor/` 内固定的 markdown-it 与 KaTeX（版本、哈希及 MIT 许可随包留存）。输出为静态 HTML 与原生 MathML，运行时无需第三方请求或字体下载。公式阅读视图不替代原始答卷字节。

`generated-pages.json` 只登记生成器拥有的文件，重建时可清理退役页面；其他文件与本地图标会保留。验证见 `test_results_site.py`、`test_result_details.py`、`test_public_task_scores.py`，以及公开／私有正式档案检查。

## 展示生成结构

完整成绩仍由 `build_data()` 汇集，并原样导出至 `data.json` 和各口径下载文件。
`scripts/results_presentation.py` 单独拥有首页、模型、公开题和方法页的浏览器投影：
直接复制运行时需要的已存值、区间和固定分母，不重新计分。模型页保留 `metrics.overall`，
因此未知结果和可能区间不会被精简掉。
浏览器投影标记为 `math-gauge.browser-presentation/v1`，并保留 `source_schema`；完整导出的原格式不变。

`scripts/results_publication.py` 统一拥有资源、现有公开代码摘录与文件发布。
JS、CSS 和提供方 SVG 按最终字节生成内容指纹，页面使用与自身位置相对的资源地址；
脚本依赖按顺序通过 `defer` 加载。未版本化的 JS/CSS 同字节入口继续供已有工具读取。
构建先解析全部证据与依赖，再以原子文件替换发布资源和页面，首页最后更新；
只清理由清单或明确的旧导出合同拥有的文件。

模型页折叠区已有的大段代码按需加载为纯文本，原文逐字符保持，失败时保留直接查看入口。
这些文件仅拆自原页面已包含的公开片段；不增加题库、归档或私有材料的复制。
直接使用 `file://` 阅读时可通过普通文件链接查看片段，HTTP 静态服务器支持展开加载。

前端只在显示依赖变化时重建相应数据视图：语言切换与指标显隐复用现有表格，
分类分别维护自己的口径与筛选缓存，图表顺序不变时保留节点。翻译只处理新增子树或真实语言切换；
URL 历史恢复排序、分类和筛选，模型链接保留分类自身选择的口径。
独立站点接入中的导航、缓存响应头和 GitHub 资料跳转由站点负责，本生成器不绑定个人站点路径。

Benchmark0.6.0封版／RMC0.8.0／MC0.2.0／Strict0.2.0；AI审核，人审待定，正式比较资格未确立。图标来源与许可见 `assets/providers/`。发布包见[0.6.0发布说明](../releases/v0.6.0/README.md)，接入方式见[其他Harness运行指南](../docs/harness-guide.md)。

模型列表列出Harness；具体版本、版本对应题目与实际工具使用在模型详情。site/harnesses.json绑定正式记录与相应CLI身份散列，仅保存可公开的展示信息，生成器仍只读取公库。

Dot Underlying Model（2026-11-08）采用OpenAI图标与色系，运行方式单列为Dot native harness。原生子代理记录使用独立的native-observation.json，不变更CLI导入门槛；数学评分、完整目标与固定分母复用共享评分器。底层SKU未核实，不映射为其他已验证型号。原38+3批次不变，另绑定一份观察后选定的历史原生首答，当前39+3计分交付；未知执行字段保持未知。来源与审核见[原生运行记录说明](../protocol/native-observations.md)。

首页另有可靠差RG（RMC−MC）与交付差DG（SMC−MC）一张分组差值图，直接使用规则成绩的已确认贡献，单位为百分点，共用正负横轴并保留正差。每模型显示RG实心柱与DG粗斜纹横条，按独立选择的RG或DG距0大小排序；不重复显示柱底口径或已评数量，未测完模型以*标记，首页统一注明“尚未测完”；具体覆盖留在模型详情。差值不替代RMC主排名，也不改变源评分。

首页另列内容可靠率与目标达成率，读取各正式档案的content-rates.json；由共享scoring.py从逐目标补审计算，不在页面实现算术。未测完模型只加*和统一注释，具体区间与子类留在模型页；原三项主分不变。斜纹使用同一模型色的深浅交替粗条纹，不画柱子外框。

首页两率区按模型分行，横向展示内容可靠率（实心）与目标达成率（粗斜纹），共用0–100%刻度，可独立按可靠率或达成率降序排列。图中直接读取当前正式档案的已审可靠率与已确认目标达成率，不另算分。

两率组件0.2.0：内容可靠率评价实际内容是否正确且有论证支持；目标达成率验收按题意交付的完整独立数学成果。MC计部分进展，SMC要求整题及规定轨迹全部达标。旧0.1.0细项覆盖率保留为版本归档，不改名展示；当前报告使用v2与goal-attainment-policy.json，共用697个承诺单元与149个完整目标。

界面支持 `lang=zh|en`；原题、原答及评审证据保留原始语言。`complete=1` 仅显示整套评测已完成的模型，完成评测不代表答题全对；默认关闭，所有首页图表、表格、贡献和下载入口使用同一显示筛选，分数、权重与分母不变。总榜口径只控制总榜和贡献；三个分类分别使用 `sort-written|sort-lean|sort-research`，差值使用 `sort-gap=RG|DG`，两率使用 `sort-rates=reliability|attainment`，各选择独立保存在URL中。

The interface supports Chinese and English. Original mathematical evidence retains its source language. Completed-only filtering changes display coverage, never scores or denominators. All charts are horizontal; categories, gaps and rates have independent URL-persisted sort controls. Distribution 0.6.1 preserves the sealed benchmark 0.6.0 identity and its earlier release.
