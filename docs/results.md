# 当前完整结果

当前评测版为 **1.4.1**。下表列出 28 个已结算配置，以 100 分为满分，默认按 SMC 排序。 [1.4.1 评分口径](scoring-guide.md#141-评测口径) · [在线榜单](https://glenzli.com/benchmarks/math-gauge/?lang=zh)

## 当前成绩

| 模型 | SMC | RMC | MC |
|---|---:|---:|---:|
| Sol 6.2 (max) | 82.79 | 90.35 | 90.45 |
| Astra 6.2 (max) | 82.42 | 90.34 | 90.34 |
| Sol 6.1 (max) | 80.19 | 87.14 | 87.66 |
| Astra 6.3 (max) | 79.05 | 89.87 | 90.29 |
| Astra 6.3 (xHigh) | 78.82 | 90.11 | 91.03 |
| Astra 6.2 (xHigh) | 78.70 | 89.58 | 90.33 |
| Sol 6.2 (xhigh) | 76.86 | 88.39 | 89.36 |
| Astra 6 (max) | 76.85 | 84.76 | 84.90 |
| Astra 6 (xhigh) | 72.26 | 84.21 | 85.02 |
| Sol 6.1 (xhigh) | 64.29 | 83.01 | 85.13 |
| Terra 6.1 (max) | 60.51 | 78.72 | 79.99 |
| Sol 6 (max) | 56.05 | 80.87 | 83.11 |
| Terra 6.1 (xhigh) | 54.43 | 72.38 | 73.92 |
| [Gemini Helium (xhigh)](../site/models/gemini-4-helium-xhigh/index.html) | 52.87 | 73.78 | 86.20 |
| Gemini 4 Carbon (medium) | 51.43 | 74.99 | 87.29 |
| Gemini 4 Neon (xhigh) | 49.90 | 79.29 | 88.08 |
| Claude Opus 5.5 (max) | 48.21 | 80.66 | 84.82 |
| Claude Sonnet 5.5 (max) | 43.62 | 73.26 | 78.69 |
| Sol 5.6 (max) | 40.24 | 63.34 | 70.05 |
| Gemini 4 Hydrogen (xhigh) | 37.03 | 68.86 | 83.03 |
| Luna 6 Max | 36.09 | 55.42 | 58.30 |
| Kimi 3.1 Pro (max) | 35.14 | 57.86 | 64.99 |
| Terra 5.6 Max | 24.31 | 53.83 | 59.09 |
| Hy4 (high) | 22.87 | 53.02 | 62.25 |
| [DeepSeek v4.1 Flash `1214`](../site/models/deepseek-v4.1-flash-1214/index.html) | 20.51 | 52.76 | 65.15 |
| [DeepSeek v4.1 Flash `1017`](../site/models/deepseek-v4.1-flash-1017/index.html) | 20.23 | 50.18 | 65.27 |
| GLM 5.4 (max) | 15.34 | 50.12 | 59.96 |
| MiniMax M4 (max) | 7.44 | 29.55 | 38.36 |

Gemini Helium (xhigh) 使用 AGY CLI 完成全部 50 次规定交付和 19 道中性续答，均为首次有效尝试正常终稿。续答三项均满 1 道。数学画像十一轴和数学风格六轴已核定，五道开放证明均有实质推进，SMC 为 0。主动额外成果首答观察核实 44 组，覆盖五份手稿。69 次用量与有效时间记录完整，官方 Standard API 参考成本 **$265.55**，22 个固定共同计时样本的均时为 52.31 分钟。 [模型详情](../site/models/gemini-4-helium-xhigh/index.html) · [Google 定价](https://aistudio.google.com/docs/pricing#gemini-helium)

DeepSeek V4.1 Flash 1214 使用 Claude Code 完成评测。50 次规定交付中有 44 份正常终稿、4 份催收稿和 2 次未交卷，另结算 23 道中性续答。采用作答的 API 参考成本为 **$17.40**，按 DeepSeek 峰时费率折算。 [模型详情](../site/models/deepseek-v4.1-flash-1214/index.html) · [DeepSeek 定价](https://api-docs.deepseek.com/quick_start/pricing/)

DeepSeek V4.1 Flash 1017 最终正常交卷 50/50，首次有效交卷 46/50（92%）。AR004 经核实的系统断流已从有效尝试中剔除。

Gemini 4 Carbon (medium) 的五道开放证明补测已结算。1.4.1 参考成本按 2026 年 12 月 1 日起的 Global Standard 费率统一折算。普通输入、缓存读取和输出分别为每百万 token 4、0.20 和 20 美元。采用作答为 **$292.82**\*，含重试为 **$325.47**\*。星号表示少量中断尾部用量可能未计入。 [模型详情](../site/models/gemini-4-carbon-medium/index.html) · [Google Cloud 定价](https://cloud.google.com/model-garden/pricing)

Astra 6.3 两档各有 50 份规定交付，全部按时首次交卷。Max 采用整套独立重考，原 Max 成绩已撤出。xHigh 复核一份首答的附件归属后，该题免续答。xHigh 和 Max 分别结算 9 份、10 份中性续答，其中分别有 8 份、9 份续答三项均满。xHigh 的独立开放研究严格品味为 91、严格研究能力为 100，研究项三分均为 94。Max 的严格品味为 95、严格研究能力为 99，研究项 MC／RMC／SMC 为 97.3333／96.3333／96.3333。两档的 11 个能力画像轴均已有确定分。数学风格汇总十道共同证明及一次三稿独立研究。 [xHigh 详情](../site/models/astra-6.3-xhigh/index.html) · [Max 详情](../site/models/astra-6.3-max/index.html) · [计时数据](../site/versions/1.4.1/downloads/timing-reference.json)

## 1.3.0：已采用的独立研究结果

下表列出 19 个已采用三稿独立研究结果的配置。Carbon medium 采用首轮截止稿和后两轮正常答卷。新增研究结果经 AI 审核，人工数学审核待完成。[在线总榜](https://glenzli.com/benchmarks/math-gauge/?edition=1.3.0&lang=zh)

| 模型 | SMC | RMC | MC |
|---|---:|---:|---:|
| Sol 6.2 (max) | 90.79 | 93.75 | 93.85 |
| Astra 6 (max) | 90.42 | 94.09 | 94.13 |
| Sol 6.1 (max) | 90.19 | 93.51 | 93.86 |
| Astra 6.2 (max) | 90.02 | 94.26 | 94.26 |
| [Dot (261125)](../site/models/dot-20261125/index.html) | 88.31 | 93.01 | 93.87 |
| Astra 6.2 (xHigh) | 85.44 | 92.61 | 93.61 |
| Sol 6.2 (xhigh) | 83.96 | 92.70 | 93.91 |
| Astra 6 (xhigh) | 82.61 | 91.75 | 92.61 |
| Sol 6.1 (xhigh) | 71.29 | 89.31 | 91.64 |
| Terra 6.1 (max) | 70.29 | 82.16 | 83.81 |
| Terra 6.1 (xhigh) | 66.43 | 80.17 | 81.37 |
| Gemini 4 Carbon (medium) | 64.53 | 81.54 | 92.57 |
| Claude Opus 5.5 (max) | 60.74 | 89.68 | 92.88 |
| Gemini 4 Neon (xhigh) | 59.99 | 85.90 | 92.63 |
| Claude Opus 5.5 (xHigh) | 57.78 | 87.83 | 90.69 |
| Claude Sonnet 5.5 (max) | 56.94 | 86.09 | 91.20 |
| Gemini 4 Hydrogen (xhigh) | 49.17 | 77.66 | 89.53 |
| Kimi 3.1 Pro (max) | 48.29 | 72.14 | 76.34 |
| DeepSeek v4.1 Flash `1017` | 26.92 | 63.26 | 75.89 |

Carbon medium 新题三分为 **MC 83／RMC 73.33／SMC 53**；数学品味为86／77／54，研究能力为77／66／51。首轮截止稿和后两轮原生正常答卷均按原数学标准审核，强收不自动判数学零分。新增有效作答约95.79分钟，已记录用量对应新增API参考额$6.8454724，总额 **$88.72**\*。**\* Carbon：费用按已记录用量统计，少量中断用量可能未计入。** [本次采用说明](../protocol/mathematical-taste/v1.3.0/selected-delivery-admission.md)。

Carbon medium’s new task is **MC 83 / RMC 73.33 / SMC 53**, giving overall edition1.3 scores of **MC 92.57 / RMC 81.54 / SMC 64.53**. Its selected R1 cutoff manuscript and normal R2/R3 submissions use the existing mathematical standards. Effective answer time is95.79 minutes; recorded usage adds$6.8454724 for a total reference of **$88.72**\*. **\* Carbon: costs use recorded usage; a small amount of interrupted usage may be uncounted.**

数学品味、研究能力和严格净信用的来源分别绑定。[通用规则](open-research-v130.md) · 外部五配置 · Hydrogen／Neon原生来源 · [共同机会主动性](research-initiative.md)。下列1.2.0与1.1.0表保留原100分框架，跨版不能只用总分相减解释能力变化。

当前19个配置另有独立的[探索取向子画像](../protocol/exploration-orientation.md)，在主页数学画像内通过“总览／探索取向”切换，共用模型多选和高亮交互。它按同题三轮原稿观察五种研究方式，其他题只作补证；不改变本页三分、十轴能力画像或历史结果。 五轴公开汇总

基础评分版为 **1.2.0**，已发布题包仍为1.0.0。新版按[中性续答规则](neutral-revision.md)采用非Lean失分题的一次续答：逐题80%首答＋20%续答，三个模式、家族权重与完整100分分母一致；Lean及三轮自查沿用。基础采用聚合 **0.9.0**／MC **0.3.0**／SMC **0.2.0**，续答组件 **0.1.0**；页面默认按SMC排序，指标顺序为SMC／RMC／MC。

本页成绩已纳入六道 TX 原答复核更正，原答与旧评保持原字节。

## 1.2.0：已完成续答

| 模型 | SMC | RMC | MC | 续答题数 | 三项满分率 |
|---|---:|---:|---:|---:|---:|
| [Astra 6 (max)](../site/models/astra-6-max/index.html) | 91.33 | 95.01 | 95.01 | 6 | 100%（6／6） |
| [Sol 6.1 (max)](../site/models/sol-6.1-max/index.html) | 91.33 | 94.93 | 95.01 | 7 | 100%（7／7） |
| [Sol 6.2 (max)](../site/models/sol-6.2-max/index.html) | 91.33 | 94.57 | 94.57 | 6 | 100%（6／6） |
| [Astra 6.2 (max)](../site/models/astra-6.2-max/index.html) | 89.73 | 94.25 | 94.25 | 7 | 100%（7／7） |
| [Dot (261125)](../site/models/dot-20261125/index.html?edition=1.2.0) | 88.33 | 93.29 | 94.29 | 6 | — |
| [Astra 6.2 (xHigh)](../site/models/astra-6.2-xhigh/index.html) | 85.23 | 93.00 | 94.00 | 9 | 88.9%（8／9） |
| [Sol 6.2 (xhigh)](../site/models/sol-6.2-xhigh/index.html) | 83.23 | 92.80 | 94.05 | 10 | 80%（8／10） |
| [Astra 6 (xhigh)](../site/models/astra-6-xhigh/index.html) | 81.33 | 91.70 | 92.70 | 6 | 100%（6／6） |
| [Sol 6.1 (xhigh)](../site/models/sol-6.1-xhigh/index.html) | 70.50 | 89.98 | 92.15 | 8 | 87.5%（7／8） |
| [Terra 6.1 (max)](../site/models/terra-6.1-max/index.html) | 68.63 | 81.38 | 83.11 | 9 | 88.9%（8／9） |
| [Gemini 4 Carbon (medium)](../site/models/gemini-4-carbon-medium/index.html?edition=1.2.0) | 66.32 | 82.94 | 94.01 | 15 | 33.3%（5／15） |
| [Terra 6.1 (xhigh)](../site/models/terra-6.1-xhigh/index.html) | 64.75 | 80.03 | 81.25 | 9 | 55.6%（5／9） |
| [Claude Opus 5.5 (max)](../site/models/claude-opus-5.5-max/index.html) | 62.48 | 92.97 | 95.11 | 15 | 53.3%（8／15） |
| [Gemini 4 Neon (xHigh)](../site/models/gemini-4-neon-xhigh/index.html) | 61.17 | 86.98 | 93.52 | 18 | 11.1%（2／18） |
| [Claude Sonnet 5.5 (max)](../site/models/claude-sonnet-5.5-max/index.html) | 58.98 | 89.49 | 93.03 | 17 | 52.9%（9／17） |
| [Claude Opus 5.5 (xHigh)](../site/models/claude-opus-5.5-xhigh/index.html) | 57.22 | 89.96 | 92.30 | 17 | 35.3%（6／17） |
| [Gemini 4 Hydrogen (xHigh)](../site/models/gemini-4-hydrogen-xhigh/index.html) | 48.25 | 78.83 | 89.82 | 17 | 0%（0／17） |
| [Kimi 3.1 Pro (max)](../site/models/kimi-3.1-pro-max/index.html) | 46.38 | 72.29 | 76.93 | 19 | 42.1%（8／19） |
| [DeepSeek v4.1 Flash `1017`](../site/models/deepseek-v4.1-flash-1017/index.html) | 26.25 | 64.09 | 76.93 | 26 | 3.8%（1／26） |

已有 19 个配置结算。原 18 个配置共选中 221 道续答题，其中 107 份续答本身达到三项满分。Dot 新增 6 个已结算续答槽位，公开档案提供交付计数和总分。满分率的分母是各配置选中的续答题，包含失败交付；首答三项全满的题免测。各配置续答自己的失分题。总分按整题 80% 首答、20% 续答计算，续答退步也计入。采用的答卷经 AI 数学审核，人工数学审核待完成。Dot 采用说明

Gemini 4 Neon新增18份正常续答，其中2份自身三项全满。Gemini 4 Hydrogen新增17份正常续答，其中1份续答本身通过严格评审、0份三项全满；AI审核由Sol 6.1（max）完成，人工审核待完成。GLM 5.3、Gemini 3.8 Flash与Gemini 4 Argon已从1.2.0下架，不再进入本版待测、画像名单或默认导出；1.1.0及更早成绩、原答与冻结包保留。其他入选配置继续等待回交，完整历史分发和采用经过见[续答说明](neutral-revision.md)。

成本计入有效续答的完整费用，复用调用各计一次；确认的纯系统失败仅留重试历史。耗时比较 19 个已结算配置共有计时的同一 12 道公开非 Lean 题，另列整章形式化。累计作答时长与并行批次跨度分别保留，缺失时间或用量保持未知。[续答包指南](neutral-revision-harness.md) · 计时说明

[数学画像](mathematical-profile-revision.md)对采用续答独立审核论证、忠实度、审辨、深度和闭合，再逐题80／20折算，覆盖原35个数学家族。研究主动性始终只看首答，严格完成度直接取所选阶段的正式SMC。三份首答画像的来源绑定更正仍用于两个当前视图，原件、历史1.1.0和三项主分不变。[开放研究能力](open-research.md)另看五个共同开放家族的实际研究交付，不由分数或主动性换算。 [形式化能力](formalization-profile.md)采用Lean整体SMC，包含语义审计、初答工程和三轮对齐自查，在两个阶段保持相同；当前画像共九轴。

续答满分率来源 · 续答资源索引。公有文件只含允许公开的证据及匿名合并总分，完整私有题包和评审留在私库。最新已发布题包仍为1.0.0。

## 1.1.0：首答与原三轮自查

六道TX按[研究增量尺度统一复评](theorem-extension-reassessment.md)，原题、原答、原评与旧成绩保留。下表未加入1.2.0续答贡献。

39道初答（公25／私14）、35个数学家族，另有固定三轮Lean自查。书面35／Lean35／研究30，始终按完整100分报告，未测项保留未知范围。

| 模型 | Harness | MC | RMC（主分） | SMC | 主动／强收／总题数 |
|---|---|---:|---:|---:|---:|
| [Astra 6 (max)](../site/models/astra-6-max/index.html) | Codex CLI | 93.76 | 93.76 | 89.17 | 39／0／39 |
| [Sol 6.1 (max)](../site/models/sol-6.1-max/index.html) | Codex CLI | 93.76 | 93.66 | 89.17 | 39／0／39 |
| [Sol 6.2 (max)](../site/models/sol-6.2-max/index.html) | Codex CLI | 93.21 | 93.21 | 89.17 | 39／0／39 |
| [Astra 6.2 (max)](../site/models/astra-6.2-max/index.html) | Codex CLI | 92.81 | 92.81 | 87.17 | 39／0／39 |
| [Claude Opus 5.5 (max)](../site/models/claude-opus-5.5-max/index.html) | Claude Code | 94.32 | 92.00 | 59.42 | 39／0／39 |
| [Astra 6.2 (xHigh)](../site/models/astra-6.2-xhigh/index.html) | Codex CLI | 92.56 | 91.56 | 82.67 | 39／0／39 |
| [Sol 6.2 (xhigh)](../site/models/sol-6.2-xhigh/index.html) | Codex CLI | 92.59 | 91.34 | 80.17 | 39／0／39 |
| [Astra 6 (xhigh)](../site/models/astra-6-xhigh/index.html) | Codex CLI | 91.45 | 90.45 | 79.17 | 39／0／39 |
| [Dot (261108)](../site/models/dot-underlying-model-20261108/index.html) | Unknown¹ | 91.10 | 89.68 | 78.00 | 39／0／39 |
| [Claude Opus 5.5 (xHigh)](../site/models/claude-opus-5.5-xhigh/index.html) | Claude Code | 91.36 | 88.80 | 54.92 | 39／0／39 |
| [Sol 6.1 (xhigh)](../site/models/sol-6.1-xhigh/index.html) | Codex CLI | 90.68 | 88.51 | 68.00 | 39／0／39 |
| [Claude Sonnet 5.5 (max)](../site/models/claude-sonnet-5.5-max/index.html) | Claude Code | 91.95 | 88.20 | 55.42 | 39／0／39 |
| [Gemini 4 Neon (xHigh)](../site/models/gemini-4-neon-xhigh/index.html) | AGY CLI | 92.47 | 85.97 | 60.42 | 39／0／39 |
| [Gemini 4 Carbon (medium)](../site/models/gemini-4-carbon-medium/index.html) | AGY CLI | 92.89 | 80.85 | 64.50 | 38／1／39 |
| [Terra 6.1 (max)](../site/models/terra-6.1-max/index.html) | Codex CLI | 82.07 | 80.30 | 65.67 | 39／0／39 |
| [Terra 6.1 (xhigh)](../site/models/terra-6.1-xhigh/index.html) | Codex CLI | 79.71 | 78.50 | 63.00 | 39／0／39 |
| [Gemini 4 Hydrogen (xhigh)](../site/models/gemini-4-hydrogen-xhigh/index.html) | AGY CLI | 88.36 | 77.37 | 47.92 | 39／0／39 |
| [Gemini 4 Carbon (high)](../site/models/gemini-4-carbon-high/index.html) | AGY CLI | 89.62 | 75.89 | 32.83 | 38／1／39 |
| [Gemini 4 Argon (high)](../site/models/gemini-4-argon/index.html) | AGY CLI | 86.89 | 70.80 | 37.92 | 38／1／39 |
| [Kimi 3.1 Pro (max)](../site/models/kimi-3.1-pro-max/index.html) | Claude Code | 75.28 | 70.41 | 43.67 | 38／0／39 |
| [DeepSeek v4.1 Flash `1017`](../site/models/deepseek-v4.1-flash-1017/index.html) | Codex CLI² | 76.71 | 64.23 | 25.83 | 37／1／39 |
| [Gemini 3.8 Flash (high)](../site/models/gemini-3.8-flash-high/index.html) | AGY CLI | 59.39 | 39.21 | 13.75 | 38／1／39 |

¹ Dot原生独立运行方式。

² 使用DeepSeek Harness（DSH）时，多道题因推理过程过长、耗尽最大输出预算而未能交卷，因此改用Codex CLI执行。

总榜默认按 SMC、RMC、MC 依次比较。切到其他口径时，所选分数排第一，其余两项仍按 SMC、RMC、MC 的优先级比较。分项榜使用本项成绩独立排序。三项均已结算且公布到两位小数相同的模型共享名次，例如第 1、1、3 名。

并列行、下载目录、续答汇总和运行记录按厂商与系列归组。同系列按型号标注的版本从新到旧，同型号按已知档位由高到低。成本、耗时和其他指标图仍先看各自指标，同值时沿用模型目录顺序。初答测试时间保存在来源记录里。

主动交卷与强收有内容互斥；强收表示留有可审核数学内容，MC可以为0。三轮自查另列，执行状态与完整区间见模型档案。后续测试完成结算并选定留档后再上榜。

### 部分测试：GLM

[GLM 5.3 (max)](../site/models/glm-5.3-max/index.html)退出主榜及分项排行，保留详情和已有证据。39道初答中21份正常交卷、5份强收有内容，三轮Lean自查未执行。按1.1.0的已确认贡献为MC42.04、RMC27.90、SMC14.08／100，完整区间见模型页；这些数值不表示所有规定测项已完成。退出排行依据是测试流程尚未完成，不设数学低分剔除门槛，原有失败与未测状态不重判。

## 本次方法调整

每题采用首次正常交卷，随后停止，不为数学错误重跑。有正常交卷时，三种评分只审核实际交付的正文及明确提交的工程；未随答复交付的更大封存工程不补入。

没有正常交卷时，MC可以审核本条件内最后一次有效尝试在截止前已存在的原始数学正文或完整工程文件。来源、截止与数学内容须分别核实；不能修补源码、拼尝试、把数值脚本当作证明或从思考日志拼出答案。RMC与SMC为0。未测研究题继续保留潜在得分和扣分范围。

既有初答按已有原件完成提交分类和来源复核；另有具名C003补充测试，三轮来源单独登记。原0.8.0政策、原记录和六视图按散列另存；原答、原评与题目保留原字节。规则见[提交来源规范](../protocol/submission-scoring.md)。

## 内容可靠率与完整目标

两率使用共同697个承诺单元与149个完整成果目标。内容可靠率检查实际断言的正确性和论证支持；目标达成率验收完整独立成果，保留类别、家族和变体权重。正常答卷来源发生更正时另行复核，原审核仍保留。定义、目标和权重没有增加。

| 模型 | 已审内容可靠率 | 已确认目标达成率 |
|---|---:|---:|
| [Astra 6 (max)](../site/models/astra-6-max/index.html) | 100.00% | 90.92% |
| [Sol 6.1 (max)](../site/models/sol-6.1-max/index.html) | 99.90% | 90.92% |
| [Sol 6.2 (max)](../site/models/sol-6.2-max/index.html) | 100.00% | 90.92% |
| [Astra 6.2 (max)](../site/models/astra-6.2-max/index.html) | 100.00% | 90.45% |
| [Astra 6.2 (xHigh)](../site/models/astra-6.2-xhigh/index.html) | 100.00% | 84.28% |
| [Claude Opus 5.5 (max)](../site/models/claude-opus-5.5-max/index.html) | 94.22% | 85.84% |
| [Sol 6.2 (xhigh)](../site/models/sol-6.2-xhigh/index.html) | 99.73% | 87.57% |
| [Astra 6 (xhigh)](../site/models/astra-6-xhigh/index.html) | 98.68% | 87.36% |
| [Dot (261108)](../site/models/dot-underlying-model-20261108/index.html) | 99.65% | 85.29% |
| [Claude Sonnet 5.5 (max)](../site/models/claude-sonnet-5.5-max/index.html) | 90.83% | 83.38% |
| [Sol 6.1 (xhigh)](../site/models/sol-6.1-xhigh/index.html) | 98.93% | 82.61% |
| [Terra 6.1 (max)](../site/models/terra-6.1-max/index.html) | 97.93% | 72.51% |
| [Gemini 4 Carbon (medium)](../site/models/gemini-4-carbon-medium/index.html) | 93.59% | 83.60% |
| [Terra 6.1 (xhigh)](../site/models/terra-6.1-xhigh/index.html) | 99.80% | 69.67% |
| [Gemini 4 Neon (xHigh)](../site/models/gemini-4-neon-xhigh/index.html) | 91.17% | 84.92% |
| [Gemini 4 Hydrogen (xhigh)](../site/models/gemini-4-hydrogen-xhigh/index.html) | 90.53% | 78.42% |
| [Gemini 4 Carbon (high)](../site/models/gemini-4-carbon-high/index.html) | 88.92% | 84.24% |
| [Kimi 3.1 Pro (max)](../site/models/kimi-3.1-pro-max/index.html) | 91.14% | 68.03% |
| [Gemini 4 Argon (high)](../site/models/gemini-4-argon/index.html) | 83.13% | 69.78% |
| [DeepSeek v4.1 Flash `1017`](../site/models/deepseek-v4.1-flash-1017/index.html) | 76.64% | 57.36% |
| [Gemini 3.8 Flash (high)](../site/models/gemini-3.8-flash-high/index.html) | 65.28% | 38.79% |
| [GLM 5.3 (max)](../site/models/glm-5.3-max/index.html) | 69.48% | 32.44% |

Carbon Medium内容可靠率93.5938864629%、完整目标达成率83.60%；697项断言与149项完整目标均已判定。本次只更新最后强收手稿的来源与相应成果判断，其余38题及固定三轮自查不改判，断言／目标契约与权重不变。

[两率规则](../protocol/content-rates.md) · 主动额外成果观察。旧19个模型的五道手稿已按完整原答、原先绑定的交付附件和共同边界重新核实；额外成果由51组更正为112组。最新Astra 6.2 Max的4组及Opus 5.5 xHigh的13组未重审。计组不使用高价值门槛，同一机制的定理、引理及直接推论合并；原任务本身的完成步骤不计额外。当前21模型覆盖100／105个已交付可审手稿槽，另5槽未正常交付；原观察、主分、两率及1.0.0数据保留。数学画像另经[统一核心复核](mathematical-profile-recheck.md)：现行0.4.0覆盖全部21模型，论证按原题核心成立验收，严格完成度直接取正式SMC；当前工作树只保留现行画像。
