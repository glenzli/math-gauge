# 评价版本与共用界面

首页默认打开 **1.4.1**，页头可切换 **1.4.0**、**1.3.0**、**1.2.0**、**1.1.0**、**1.0.0**。分享链接中的 `edition` 固定所选版本。不带版本的首页读取最新版并默认按 SMC 排序。

例如，本地页面的 `index.html?edition=1.0.0&lang=zh` 显示1.0.0成绩。切换版本会保留当前阅读位置，进入模型、题目或方法页时，版本、语言、计分方式和各图表的选择一并保留。

## 各版本包含什么

1.4.1 的评测指南说明重试、输出续接和 15 分钟收卷。单项成绩在完成评审与来源接纳后更新。 [1.4.1 评测口径](scoring-guide.md#141-评测口径)

1.4.0 按书面证明 30、Lean 25、辅助研究 25、独立开放研究 10、开放证明 10 汇总，公开榜单列出已结算配置。新增十一轴画像、同题证明路线差异、三轮研究路线对照及用量与参考费用图。下载内容为已审核的公开汇总。 [1.4.0 评测口径](scoring-guide.md#140-评测口径)

1.3.0在1.2基底上按书面30／Lean30／辅助研究30／独立开放研究10汇总。新题数学品味与研究能力按2∶1成题；SMC使用严格净成果信用。数学画像为十轴，使用已接纳续答阶段，研究主动性另按28个共同机会评审。 [全部规则](scoring-guide.md) · [已采用结果](results.md)

1.3主榜、独立研究分类与版本化下载使用本版数据；模型原答和公开逐题证据入口仍保留实际支持的来源版，不把1.2原答页标为新研究成绩。历史版本及未测新研究的配置保留原有入口。

1.0.0 提供完整的总榜、分类、模型详情、公开题评审和下载，直接读取该版已采用的成绩及来源更正。原0.6.0／1.0.0的实际答题身份继续随答卷保留。

1.1.0 使用该版的评分结果与评审。总榜、模型分项、TX单题评分、图形几何、成本成绩图和下载读取同一选版数据。评分调整的范围及依据见[1.1.0评分说明](theorem-extension-reassessment.md)。

1.2.0加入一次非Lean失分题中性续答，逐题80%首答＋20%续答。已结算配置列入排行，其他配置保留待回交状态及原版成绩入口。续答题数、满分率、分数变化和合并资源读取同一来源绑定记录；内容两率与额外成果观察仍是首答诊断；数学画像独立切换首答／含续答阶段。GLM 5.3、Gemini 3.8 Flash与Gemini 4 Argon不在1.2.0模型集合或待测名单中；其1.1.0及更早的排行／部分测试展示、原答与评审保留。无显式edition的历史详情链接默认打开仍可用的1.1.0，不删除历史模型或题目目录。详见[续答说明](neutral-revision.md)。

切换只改变所查看的版本；模型选择、语言、计分方式和图表排序仍按当前链接保留。发布题包、实际答题版本和评分版本分别记录。

当前1.2.0数学画像为九轴，包含独立评审的[开放研究能力](open-research.md)和采用Lean整体SMC的[形式化能力](formalization-profile.md)。“研究主动性”放在最后并保持首答行为含义；形式化两个阶段同值。1.1.0沿用原七轴，1.0.0不增加画像；首答／含续答的选择独立于总榜计分方式。

主页各分类榜的“子类成绩”默认收起，沿用该分类独立选择的SMC／RMC／MC口径与模型顺序，显示原始总榜贡献分及满分。权重与计分入口打开评测指南；模型详情保留完整贡献明细，主页不再另列重复的分类贡献表。

## 数据与界面如何分开

- `site/editions.json` 列出可用评价版本及来源。
- `site/data/editions/<版本>/` 保存各页面需要的公开结构化数据；历史整表和成绩下载在 `site/versions/<版本>/`。
- 总榜、模型页和题目页共用显示程序，不为每个版本复制一整套HTML。
- 原题、原答和评审的数学排版内容按内容散列共享，展开时加载。原始文件的链接继续保留。

浏览器使用由同一数据生成的登记文件，因此本机直接打开文件也可切换版本。若所选数据不完整，页面明确显示加载失败，不拿另一版的数字填充。公开数据只含公开题及匿名合并结果；私有题、原答、逐题评审和具体标准继续留在私库。

## English

The homepage opens edition 1.4.1. Its assessment guide covers retries, output continuation and the 15-minute submission window. The 1.4.0 view remains available in the edition selector. [Edition 1.4.1 method](scoring-guide.md#edition-141)

Edition 1.3.0 adds one three-manuscript independent-research task to the 1.2 baseline, using 30/30/30/10 category weights and a 2:1 ratio of taste to research capacity within the new task. Its SMC retains strict net credit. The ten-axis profile uses the adopted-revision stage, with initiative independently reviewed over 28 equal opportunities. The homepage, research category and downloads use 1.3 results. Evidence links retain their source edition. [Current rules](scoring-guide.md#english) · [Adopted results](results.md)

The homepage defaults to the latest assessment edition, with SMC selected unless the link specifies another score. Controls are ordered SMC / RMC / MC. The selector shows bare version numbers such as1.3.0,1.2.0,1.1.0 and1.0.0. Switching editions preserves the reading position; versioned links retain language, score modes and board choices. The leaderboard, category charts, model details, public task judgments, score–cost plots and downloads all use the selected data.

Edition 1.0.0 provides the complete rankings, categories, model pages, public task reviews and downloads using its adopted scores and source corrections. Edition 1.1.0 uses its own scores and reviews; the [1.1.0 scoring notes](theorem-extension-reassessment.md) explain the changes. Published distributions, execution versions and scoring editions are recorded separately.

Edition1.2.0 blends each selected non-Lean loss task as80% first answer and20% one neutral revision. The ranking lists settled configurations. Pending configurations retain links to their earlier scores. Revision counts, full-score rates, deltas and combined resource totals share source-bound evidence. Content rates and surplus observations remain first-answer diagnostics; profiles have separate first-answer and revision-inclusive stages. GLM 5.3, Gemini 3.8 Flash and Gemini 4 Argon are withdrawn from the1.2.0 model cohort and pending list by user selection. Their1.1.0 and earlier rankings or partial-test displays, original answers and reviews are retained. Historical detail links without an explicit edition open the available1.1.0 data; model and case directories are not deleted.

Structured public page data is versioned separately from shared UI code. Mathematical prose is content-addressed and loaded as needed; historical editions do not duplicate full HTML sites. Direct local-file viewing uses safe data registration. Missing or mismatched data produces an explicit error instead of substituting another edition. Private task evidence remains private.

The current 1.2.0 profile has nine axes, adding independently reviewed [open research capability](open-research.md) and a full-Lean-SMC [formalization projection](formalization-profile.md). First-answer research initiative remains last; formalization is identical across stages. Edition 1.1.0 retains seven axes; 1.0.0 has no profile. Profile stage is independent of the leaderboard score mode.

Each homepage category has a collapsed **Subcategory scores** disclosure. It follows that category’s own SMC/RMC/MC choice and saved model order, showing original overall contributions and available points. The weights link opens the assessment guide; model pages retain full contribution details without a duplicate homepage contribution table.
