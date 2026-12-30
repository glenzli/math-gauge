# Math Gauge

[简体中文](README.md) · [English](README.en.md)

**Measure the capability, not just the answer.**

Math Gauge 是一套面向数学工作的模型评测，涵盖书面证明、Lean 形式化和数学研究任务。当前评测版本为 **[1.4.1](docs/scoring-guide.md#141-评测口径)**。最新已发布题包为 **[1.0.0](https://github.com/glenzli/math-gauge/releases/tag/v1.0.0)**。

[在线榜单](https://glenzli.com/benchmarks/math-gauge/?lang=zh) · [完整结果](docs/results.md) · [公开题目](cases/README.md) · [运行指南](docs/harness-guide.md)

本库公开题面、随题材料、评测方法和成绩。原始答卷、参考解、逐题评审与原生执行日志由私有证据仓库留存。 [公开与私有材料](docs/source-publication.md)

## 为什么做 Math Gauge

> 我最先想到的比喻，是把核桃浸在某种能让它软化的液体里——为什么不干脆用水呢？
>
> （引自格罗滕迪克《收获与播种》，据 Colin McLarty〈[The Rising Sea](https://www.landsburg.com/grothendieck/mclarty1.pdf)〉所引英译转译。）

我很喜欢“泡核桃”这个表述。

现在的前沿模型，数学能力已经很强。[FrontierMath](https://epoch.ai/frontiermath)、[BrokenArXiv](https://matharena.ai/?comp=overall--brokenarxiv) 等评测，也为了解它们提供了很好的参考。不过，在编写 [OET（算子演化论）](https://glenzli.com/books/oet/) 的过程中，我还是会遇到一些问题：有的推导写得流畅，仔细检查却少了条件；有的回答看似正确，实际上已经把问题换成了模型更熟悉的样子。

连 RH（黎曼猜想）的 AI 辅助证明，也已通过 [Lean 与 Mathlib 社区对命题和证明的独立核验](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)。在这样的进展下，我觉得 benchmark 若只是不断提高题目难度，意义已经很有限；我更想知道模型能否稳定、忠实、严谨地参与实际数学工作。

在我自己的数学工作中，往往是先有一个想法，再慢慢理清概念、寻找合适的表示，把推导和证明展开。有些思路未必走在模型熟悉的套路上，我会更看重它能否跟住原来的问题，认真检查每一步，守住条件和意图。它可以质疑、举反例，也可以提出别的做法，但要把理由和与原问题的关系讲清楚。

这一路，我的主力也从早期的 Gemini、Claude 逐渐换成了 GPT 系列。使用中，我慢慢摸到了不同模型的强项、盲点和风格；但模型还在不断进步，过去的经验也需要更新。我于是想做一套贴近自己数学工作的 benchmark，把日常需要的推导、审阅、背景核查和 Lean 形式化整理成题，看各个模型实际做得怎样，再决定接下来选谁做主力、怎样分工。Math Gauge 就是这样来的。

## 测什么

| 方向 | 满分 | 主要任务 |
|---|---:|---|
| 书面证明 | 30 | 书面论证、反例与边界分析，以及对已有论证的审阅。 |
| Lean | 25 | 语义审计、形式化与连续三轮自查，分别检查代码、数学对应和纠错。 |
| 辅助研究 | 25 | 背景核查、命题拓展，以及把一个数学想法展开成严谨手稿。 |
| 独立开放研究 | 10 | 在同一研究会话中连续交付三稿，考察数学品味、研究能力和自审取舍。 |
| 开放证明 | 10 | 五道独立证明题，分别核验有效进展、核心结题和交付。 |

1.4.1 沿用 **45 个逻辑任务、41 个数学家族、50 次规定交付**。其中有 39 道基础初答题、三轮整章 Lean 自查、三轮独立开放研究和五道开放证明。各模型选定的中性续答另计。公开题 20 道，非公开题 25 道。

可以从一道[矩阵估计想法的手稿化任务](cases/manuscript-completion/MG-MCP003/task.md)读起。题目目录附分项与选题依据。 [公开题目](cases/README.md) · [选题说明](docs/selection.md)

## 怎么读分数

| 分数 | 含义 |
|---|---|
| **SMC · Strict Mathematical Completion** | 基础题按整题或完整 Lean 三轮轨迹验收。开放证明须按时交付经核验的完整解，独立开放研究计入经严格验收的净成果。 |
| **RMC · Reliable Mathematical Capability** | 在有效成果上扣除错误断言、误判等造成的损失，衡量可靠的数学成果。 |
| **MC · Mathematical Capability** | 只计经过核实的有效数学贡献，包括未完成任务中的有效进展。 |

三种分数使用同一批按规则选定的答卷，均以 **100 分为满分**，未测项保留未知范围。辅助研究的 25 分由背景核查 7.5 分、想法手稿化 7.5 分和命题拓展 10 分组成。1.4.1 的有效补交稿可评 MC 与 RMC，SMC 记 0。收卷窗结束仍无有效终稿，该项三分均为 0。继承的答卷保留其实际运行和接纳规则。

非 Lean 基础题中，任一分数确认未满的题续答一次，三种分数均按 **80% 首答＋20% 续答**折算。独立开放研究先按**数学品味与研究能力 2∶1**合成，再计入总分。 [规则与评分索引](docs/scoring-guide.md) · [续答规则](protocol/neutral-revision.md)

> [!NOTE]
> Math Gauge 根据题型和难度设定作答时限，并规定何时可以重试以及最多重试几次。依赖长时间推理才能交卷的模型，可能因超时而得分较低，尤其是 SMC。作答预算的差异，是 Math Gauge 与通用榜单排名可能不同的一个原因。 [作答与重试规则](protocol/execution-policy-v1.4.1.md)

## 当前结果

[Kimi 3.2 Flash (max)](https://glenzli.com/benchmarks/math-gauge/models/kimi-3.2-flash-max/?edition=1.4.1&lang=zh) 的测试和评审已完成。1.4.1 榜单列出 **29 个已结算配置**。结果经 AI 审核，部分由人工抽审。补测采用统一的重试、续接和 15 分钟收卷规则。 [完整结果](docs/results.md) · [补测协议](protocol/execution-policy-v1.4.1.md) · [审核方式](docs/review-process.md)

### 总榜

各张截图统一选择**近期模型**和**各型号最高已测档位**，共 19 个配置。总榜按 SMC 排序。

[![Math Gauge 1.4.1 总榜，近期模型与最高已测档位](docs/screenshots/leaderboard-zh.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=zh&model-view=recent&model-effort=highest&view-overall=chart#leaderboard)

### 数学画像

十一轴排名轨迹使用与总榜相同的 19 个配置，对照各轴的相对名次。

[![Math Gauge 1.4.1 十一轴数学画像](docs/screenshots/mathematical-profile-zh.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=zh&model-view=recent&model-effort=highest&profile-project=overview&profile-view=paths&profile-models=sol-6.1-max%2Csol-6.2-max%2Cterra-6.1-max%2Castra-6.2-max%2Cclaude-opus-5.5-max%2Cclaude-sonnet-5.5-max%2Ckimi-3.1-pro-max%2Cdeepseek-v4.1-flash-1017%2Cgemini-4-hydrogen-xhigh%2Cluna-6-max%2Cclaude-hy4-high%2Cgemini-4-neon-xhigh%2Cglm-5.4-max%2Cminimax-m4-max%2Castra-6.3-max%2Cgemini-4-carbon-medium%2Cdeepseek-v4.1-flash-1214%2Cgemini-4-helium-xhigh%2Ckimi-3.2-flash-max#mathematical-profile)

### 耗时与成绩

横轴是 22 个固定样本的全部均时，纵轴是总榜 SMC，虚线标出 Pareto 前沿。 [计时口径](docs/answer-timings.md)

[![Math Gauge 1.4.1 耗时与 SMC 前沿](docs/screenshots/time-frontier-zh.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=zh&model-view=recent&model-effort=highest&cost-axis=time&cost-score=strict#cost-frontier)

### 雷霆大思考

雷霆值结合耗时、总 token 和数学产出。已核实的输出触顶按受影响作答的已记录用量加权。截图显示近期模型的最高已测档位，共 19 个配置。

[![Math Gauge 1.4.1 雷霆值与输出触顶](docs/screenshots/reasoning-comparison-zh.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=zh&model-view=recent&model-effort=highest#reasoning-comparison)

全部配置、分类成绩、数学风格、路线对照和用量与参考成本可在网站切换查看。 [打开交互榜单](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=zh)

## 本地查看与运行评测

在仓库根目录启动本地服务，再打开 <http://127.0.0.1:8000/site/>：

```bash
python3 -m http.server 8000 --bind 127.0.0.1
```

所有正式题目均**允许本地工具及预置公共依赖，禁止联网检索和工具联网**。模型服务与认证连接另行记录。 [运行与交付指南](docs/harness-guide.md)

## 继续阅读

[评测协议](protocol/evaluation.md) · [正式结果记录](protocol/result-record.md) · [版本说明](docs/edition-views.md) · [证据留存](docs/evidence-retention.md)
