# Math Gauge

[简体中文](README.md) · [English](README.en.md)

**Measure the capability, not just the answer.**

Math Gauge evaluates models on written proofs, Lean formalization and mathematical research. The current assessment edition is **[1.4.1](docs/scoring-guide.md#edition-141)**. The latest published task distribution is **[1.0.0](https://github.com/glenzli/math-gauge/releases/tag/v1.0.0)**.

[Live leaderboard](https://glenzli.com/benchmarks/math-gauge/?lang=en) · [Full results](docs/results.md) · [Public tasks](cases/README.md) · [Harness guide](docs/harness-guide.md)

## Why I built Math Gauge

> The first analogy that came to my mind is of immersing the nut in some softening liquid, and why not simply water?
>
> (Alexander Grothendieck, *Récoltes et Semailles*, translated by Colin McLarty in [*The Rising Sea*](https://www.landsburg.com/grothendieck/mclarty1.pdf).)

I really like the phrase "soaking the nut."

Today's frontier models already have very strong mathematical abilities, and benchmarks such as [FrontierMath](https://epoch.ai/frontiermath) and [BrokenArXiv](https://matharena.ai/?comp=overall--brokenarxiv) offer useful points of reference. Yet while writing [OET (Operator Evolution Theory)](https://glenzli.com/books/oet/), I still run into problems: an argument can read smoothly but omit a necessary assumption, or an answer can look correct after quietly changing the question into something more familiar to the model.

Even an AI-assisted proof of the Riemann hypothesis (RH) has now passed [independent checks of both its statement and proof by the Lean and Mathlib communities](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/). Against that backdrop, I see limited value in a benchmark that only keeps raising problem difficulty. I want to know how reliably, faithfully and rigorously a model can participate in actual mathematical work.

In my own mathematical work, I often start with an idea, then gradually clarify the concepts, find a useful representation and work through the derivations and proofs. Some of these ideas do not follow routes familiar to a model. I care about whether it can keep track of the original question, check each step carefully and preserve the assumptions and intent. It can challenge an idea, give a counterexample or suggest another approach, but it needs to explain its reasons and how that approach relates to the original problem.

Over the course of this work, I moved from mainly using Gemini and Claude to GPT models for most tasks. I gradually got a feel for their different strengths, blind spots and styles. But models keep improving, so those impressions need to be revisited. That gave me the idea for a benchmark tailored to my own mathematical work. I could turn the derivations, argument reviews, background checks and Lean formalization I need help with into tasks, compare what the models actually deliver, and use the results to choose my main model and decide how to divide the work. That is how Math Gauge began.

## What the suite tests

| Area | Points | Main tasks |
|---|---:|---|
| Written proof | 30 | Arguments, counterexamples, boundary analysis and review of existing arguments. |
| Lean | 25 | Semantic audits, formalization and three successive self-checks, assessing code, mathematical alignment and error correction. |
| Supporting research | 25 | Background checks, theorem extensions and developing an idea into a rigorous manuscript. |
| Independent open research | 10 | Three successive manuscripts in one research session, assessing mathematical taste, research capacity and self-review. |
| Open proofs | 10 | Five standalone proof tasks with separate checks for verified progress, core resolution and delivery. |

Edition 1.4.1 retains **45 logical tasks, 41 mathematical families and 50 prescribed deliveries**. This includes 39 base answers, three whole-chapter Lean self-checks, three independent research manuscripts and five open proofs. Selected neutral revisions are additional. Of the 45 logical tasks, 20 are public and 25 are nonpublic.

For a first example, read the [matrix-estimate idea-to-manuscript task](cases/manuscript-completion/MG-MCP003/task.md). The catalog and selection notes explain the subcategories and task choices. [Public tasks](cases/README.md) · [Selection rationale](docs/selection.md)

## Reading the scores

| Score | Meaning |
|---|---|
| **SMC · Strict Mathematical Completion** | Base tasks use whole-task or full three-round Lean acceptance. Open proofs require a timely, verified full solution. Independent open research counts strictly accepted net mathematical credit. |
| **RMC · Reliable Mathematical Capability** | Reliable mathematical work after deductions for false claims, misjudgments and related errors. |
| **MC · Mathematical Capability** | Verified positive mathematical contributions, including valid progress on unfinished tasks. |

All three scores use the same answers selected by the rules and a **100-point scale**. Unrun tasks retain unknown ranges. Valid late submissions in 1.4.1 can earn MC and RMC and receive zero SMC. If the collection window closes without a valid final, all three scores for that delivery are zero. Inherited results retain their actual execution and admission conditions. The 25 supporting research points comprise 7.5 for background checks, 7.5 for idea-to-manuscript tasks and 10 for theorem extensions.

A non-Lean base task gets one neutral revision when any of its three scores is confirmed below full credit. Each score then uses **80% of the first answer plus 20% of the revision**. Independent open research combines **mathematical taste and research capacity at 2:1** before entering the overall score. [Scoring guide](docs/scoring-guide.md#english) · [Revision protocol](protocol/neutral-revision.md)

> [!NOTE]
> Math Gauge sets time limits by task type and difficulty and specifies when and how often a model can retry. Models that need long reasoning runs to finish may miss the deadline and score lower, particularly on SMC. Differences in time and retry budgets can help explain why rankings differ from those on general-purpose leaderboards. [Time limits and retry rules](protocol/execution-policy-v1.4.1.md#english-summary)

## Current results

[Kimi 3.2 Flash (max)](https://glenzli.com/benchmarks/math-gauge/models/kimi-3.2-flash-max/?edition=1.4.1&lang=en) has completed testing and review, bringing edition 1.4.1 to **29 settled configurations**. Results use AI review with some human spot checks. Retests use common rules for retries, continuations and the 15-minute submission window. [Full results](docs/results.md) · [Retest protocol](protocol/execution-policy-v1.4.1.md#english-summary) · [Review process](docs/review-process.md)

### Overall leaderboard

All screenshots show the same 19 **recent models at their highest tested effort**. The main chart ranks them by SMC.

[![Math Gauge 1.4.1 leaderboard, recent models at highest tested effort](docs/screenshots/leaderboard-en.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=en&model-view=recent&model-effort=highest&view-overall=chart#leaderboard)

### Mathematical profile

The eleven-axis rank paths compare the same 19 configurations across the profile axes.

[![Math Gauge 1.4.1 eleven-axis mathematical profile](docs/screenshots/mathematical-profile-en.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=en&model-view=recent&model-effort=highest&profile-project=overview&profile-view=paths&profile-models=sol-6.1-max%2Csol-6.2-max%2Cterra-6.1-max%2Castra-6.2-max%2Cclaude-opus-5.5-max%2Cclaude-sonnet-5.5-max%2Ckimi-3.1-pro-max%2Cdeepseek-v4.1-flash-1017%2Cgemini-4-hydrogen-xhigh%2Cluna-6-max%2Cclaude-hy4-high%2Cgemini-4-neon-xhigh%2Cglm-5.4-max%2Cminimax-m4-max%2Castra-6.3-max%2Cgemini-4-carbon-medium%2Cdeepseek-v4.1-flash-1214%2Cgemini-4-helium-xhigh%2Ckimi-3.2-flash-max#mathematical-profile)

### Time versus score

The chart plots mean time across 22 fixed samples against overall SMC. The dashed line marks the Pareto frontier. [Timing method](docs/answer-timings.md)

[![Math Gauge 1.4.1 time–SMC frontier](docs/screenshots/time-frontier-en.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=en&model-view=recent&model-effort=highest&cost-axis=time&cost-score=strict#cost-frontier)

### Thunderous thinking

The index combines time, total tokens and mathematical output. Verified cap events add weight to the recorded tokens of the affected attempt. The screenshot shows 19 recent configurations at their highest tested effort.

[![Math Gauge 1.4.1 thinking index and output caps](docs/screenshots/reasoning-comparison-en.jpg)](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=en&model-view=recent&model-effort=highest#reasoning-comparison)

The website has all configurations, category scores, mathematical styles, route comparisons, token use and reference costs. [Open the interactive leaderboard](https://glenzli.com/benchmarks/math-gauge/?edition=1.4.1&lang=en)

## Viewing locally and running the assessment

From the repository root, start a local server and open <http://127.0.0.1:8000/site/>:

```bash
python3 -m http.server 8000 --bind 127.0.0.1
```

All formal tasks **allow local tools and preinstalled public dependencies**. External retrieval and tool networking are prohibited. Model-service and authentication traffic are recorded separately. [Harness and delivery guide](docs/harness-guide.md)

## Further reading

[Evaluation protocol](protocol/evaluation.md) · [Result-record contract](protocol/result-record.md) · [Edition guide](docs/edition-views.md) · [Evidence retention](docs/evidence-retention.md)
