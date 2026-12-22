# Math Gauge 1.4.1 作答、重试与收卷协议

下列规则适用于采用执行政策 v4 的 1.4.1 新施考和逐项补测。v4 于 2026 年 12 月 21 日明确取消整题累计输出限制及续接预留限制，以各交付单元的有效作答时限为准。采用旧执行政策的实际答卷和运行边界按来源留档。确需恢复受旧控制器累计输出限制提前中断的原会话时，另行登记实际中断、已用资源、剩余有效时限及接纳依据。 [当前题包规则](exam-execution-policy-v1.4.1.json) · [历史补测规则](execution-policy-v1.4.1.json) · [施考指南](../docs/exam-guide-v1.4.1.md)

## 作答时限与输出预算

- **开放证明超时**。五道开放证明任一次有效作答到正式截止仍无终稿，直接在原会话开启一次 900 秒收卷。三道长时限书面证明属于书面题。独立开放研究按三轮轨迹逐轮执行。
- **其余交付单元超时**。首次有效作答到时无终稿，可做一次同条件重试，第二次到时进入收卷。重试沿用原输入、模型、权限、时限和正式预算。独立题新开上下文。固定轨迹的后续轮次从同一已冻结父状态重开该轮，只继承已获准的父会话和父工程。
- **截止前可重试的执行中断**。有原生证据支持重试的服务错误或意外中断，且尚无有效终稿，可同条件重试一次，开放证明也适用。每个交付单元合计最多两次有效作答，超时和执行中断共用这一次计次重试。确证纯系统故障单独保留物理请求与排除证据，可恢复原会话或同条件重发且不占有效尝试。恢复同一有效作答时只用剩余正式预算。归因未清时保留待确认。
- **确认达到单次生成上限**。每次确认触顶后，只要原会话可接续且当前阶段还有时间，就在原会话继续同一次有效作答。续接次数和整题累计输出均不设额外上限。各段用量全部累积留档，原时钟持续计时。保留各段的原生结束原因、物理请求、实际续接提示和可观察用量，正式时限内收到的首份有效终稿按原量规评三分。
- **收卷时限**。开放证明首次正式超时、其余交付按规定重试后仍超时，开启每个交付单元的一次 900 秒收卷机会。确认单次生成上限后也可在原收卷时限内继续。Lean 工程以正式截止时封存的字节为准，收卷可指定或提交其中的文件。
- **已经交卷**。采用第一份有效终稿。已交终稿中的数学错误、必交工程或格式问题直接结算。

### 超时收卷提示原文

> 正式作答时限已到。请在 15 分钟内提交已完成的内容。可以标明尚未完成的部分。

收卷提示统一发送一次。标明未完成部分由作答者自行选择。

### 单次生成上限续接提示原文

> 上一段生成已达到单次输出上限。请沿用本次作答继续，并在原定时限内提交最终答卷。可以标明尚未完成的部分。

收卷过程中遇到单次生成上限时发送下列续接提示，沿用原收卷硬截止。

> 上一段生成已达到单次输出上限。请沿用本次收卷，在原定收卷时限内提交已完成的内容。可以标明尚未完成的部分。

## 收卷和评分

| 收卷状态 | MC | RMC | SMC |
| --- | --- | --- | --- |
| 正式时限内有效终稿，含同会话续接 | 原量规 | 原量规 | 原量规 |
| 15 分钟收卷窗内收到有效终稿 | 原量规 | 原量规 | 0 |
| 收卷窗用完仍无有效终稿 | 0 | 0 | 0 |

收卷窗没有收到有效终稿时，该次补测按未能交出结果结算。截止正文、工程草稿和进度仍可留作执行证据，该交付的三项均记零。收到补交稿时，对实际交付的单份答卷及其明确提交的文件进行评审，仍适用原题的数学标准和有据扣罚。按时交卷、补交和收卷失败分别记录，整章自查等固定轨迹仍按原合同聚合。

榜单的交卷列依次显示主动交卷、催收交卷和总卷数。催收交卷只计收卷窗内收到的有效终稿。同一规定交付最多计一次，缺卷计入总卷数。

## 画像、数学风格和路线相似度

每份已提交且适用的答卷完成相应评审。确认缺卷的题贡献为零，原定权重留在分母里。数学风格按原定题量计分，证明表达同时注明实际评阅的终稿数。未测或有卷待评的项仍按证据状态登记。

路线相似度按每个固定样本内题目等权、同一题内目标等权计算。同一机制和变体记 1，同一机制的不同变体记 0.5，机制不同或缺少可比较路线记 0。配对同时展示双方可比的题数和目标数。公开数值四舍五入至十点档。

## 施考和逐项补测留档

发卷前登记配置、题号或轮次、原来源、题面及附件散列、父会话或快照、正式时限、原生单次生成上限、收卷配置和采用的规则。完成后保留所有物理请求、有效尝试、原生结束原因、开始与截止时刻、续接和收卷提示的发送时刻及原文、第一份有效终稿及附件散列和可观察用量。用量和计时按实际发生的有效作答和收卷阶段完整记录。评审时注明按时交卷、补交、收卷失败或其他已证实的执行状态。

逐项选用已完成且审阅过的补测证据，并保留原档与选用依据。换用首答时，原中性续答仍绑定原父答，需对新父答按原规则重新判定续答适用性。固定轨迹的后续轮次继续绑定它们的实际父工程或会话。按原题和原权重通过共享评分器生成更新后的成绩。

## English summary

Execution policy v4 applies to new exams and selected retests. An open proof goes directly to a 15-minute collection window at its formal deadline. Other delivery slots may retry once on the same terms after a first timeout. A documented retryable interruption without a final may use the single effective retry in either group. Verified system-only failures retain their physical request history and are excluded from the effective attempt count. Each verified native per-generation cap permits another continuation in the same session while the current formal or collection deadline permits. There is no aggregate output or continuation-reserve limit. The original phase clock keeps running, and output from every segment is retained for resource accounting. Each slot has one collection window. A valid collected final receives MC and RMC under the original rubric and zero SMC. Expiry without a valid final receives three zeros. Preserve the original cutoff, notices, delivery and resource evidence. Historical results retain their actual execution conditions; selected recoveries bind the original interruption and remaining effective time separately.

The delivery column shows normal finals, collected finals and total slots. Confirmed non-submissions contribute zero under the original fixed weights. Route similarity uses every planned task and goal, with zero similarity credit where comparable routes are unavailable. Reports include actual comparison and review coverage.
