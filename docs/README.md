# Research guide

[论证形式化与语义核验](methods/README.md) · [模型选择](methods/Toolkit.md) · [有限联合读值测试](methods/Checks.md) · [研究依据](methods/Research.md)

[Overview](../README.md) · [Lean](#lean) · [中文索引](#按问题查找证明)

The proof map below follows three different quantifiers. Satisfiability allows the model to depend on the formula. Universality fixes the frame and the point but varies the valuation with the formula. Recognition also fixes the queries, or lets the next query depend on earlier answers. These distinctions explain why a bound for a decision procedure alone does not give a test of universality.

## Satisfiability over interpreted systems

[Rong and Ding, definitions 1, 3 and 4](https://arxiv.org/pdf/2510.22175v3#page=5) give the target semantics. Their [§4.4](https://arxiv.org/pdf/2510.22175v3#page=19) obtains a space bound by enumerating candidate premodels. The [semantics in Lean](../src/RetainSemantics.lean) uses the given histories. Completing the bundle with all paths would change the problem. The agent count is part of the encoded input.

[Halpern, van der Meyden and Vardi, Table 1](https://arxiv.org/pdf/cs/0208033#page=7) already supplies the complexity background for validity with synchronous perfect recall. Duality and the [pure-history embedding](../src/Recall.lean) give the ordinary lower bound. Their alternation measure counts changes of agent. Repeating the same agent's operator can leave that measure unchanged. Here every copy in the expanded tree costs one occurrence.

* **Upper bound.** Starting from the [single-agent tableau literature](https://doi.org/10.1007/978-3-642-36039-8_8), the [DTDS tableau](notes/Tableau.md) checks a whole table of simultaneous choices, including independence and the intersection condition. The [machine proof](../src/DTDSComplete.lean#L43) connects the resulting decision to interpreted satisfiability, including rejection of malformed strings. See the [cost accounting](notes/Complete.md).
* **Restricted hardness.** Inspect [the reduction contract](../src/AlternationResult.lean#L13) together with [the producing machine](../src/DTDSComplete.lean#L22). The [game reduction](../src/ThreeResult.lean#L14) has a negation on the satisfiability side. The final contract gives the decision bit in the required direction. [One-letter encoding](notes/OneLetter.md) · [Branching lower bound](notes/Sharp.md) · [Scope of earlier results](notes/PriorArtAudit.md)
* **Two occurrences.** The upper bound permits both positions anywhere in the formula, with the history relation refining over time. The [one-letter theorem](../src/ExpSpace.lean#L22) and [variants](../src/ExpSpace.lean#L33) distinguish the at-most-two, exactly-two and other languages. See the [space proof](notes/ExpSpace.md) and the [semantic threshold](notes/SampleThreshold.md).

## A single pointed frame

[Universal covers in modal logic](https://www.aiml.net/volumes/volume11/Balbiani-FernandezDuque.pdf#page=7) and [finite-variable frame definability](https://arxiv.org/abs/2612.35917) provide two comparisons. Here we ask for realizability at one point under a fresh valuation for each formula. The resource is the number of historical operators, with no bound on temporal length. The k in a test of universality limits the fragment being tested. A query itself may exceed that budget.

**Capacity.** For branching degree at most $d$ with $d\\ge 2$, the largest budget supported by some frame is $d+\\lfloor\\log_2 d\\rfloor$. Requiring eventual separation of distinct histories changes it to $d+\\lfloor\\log_2(d-1)\\rfloor$. At degree one the two maxima are 1 and 0. See [both implications](../src/SevenSpectrum.lean) and the [bridge to recognition](../src/SeparationCriterion.lean#L33). For a binary frame at budget three, prescribed finite multiplicities $b(n)$ on all paths departing at step $n$ are feasible exactly when $b(n)\\ge n+1$ for every $n$. [Exact construction](notes/TightExact.md) · [General argument](notes/HistorySpectrum.md)

**Observation.** The [negative proof](../src/ThreeProbe.lean) preserves all jointly realizable truth vectors for each finite query list. One valuation must realize the whole vector. A positive frame and a negative frame can therefore return the same answers along a finite accepting run. This model of observation gives no direct access to the nodes. See [adaptive recognition](../src/Recognition.lean) and [positive criteria](notes/Higher.md).

**Optimal cost.** At each recognizable budget one can use [at most two queries](../src/Design.lean) with maximum cost $k$. For a *single* formula the optimum is $k$ at 0, 1, 2 and immediately after each failure. At every other recognizable budget it is $k+1$. Thus the extra occurrence at budget five pays for combining tests. [The generator](../src/SingleTest.lean) also achieves the minimum historical depth of two for recognizable $k\\ge 2$. Neither temporal length nor alphabet size is minimized here. [Proof of optimality](../src/HigherOptimal.lean) · [Earlier work](notes/HistoryPriorArt.md)

## Two independent checks

**S5.** [Lagniez et al., IJCAI-17, Counter-Example 1](https://www.ijcai.org/proceedings/2017/0094.pdf#page=4) had already found a failure of the degree bound for K. Their witness is unsatisfiable in S5. Our [S5 family](notes/S5Degree.md) has degree one and depth two while its minimum model size is unbounded. In unflattened NNF, a local disjunction can take the larger of two witness budgets. Under a universal requirement, different worlds may force both branches and the corrected recurrence adds their costs. [S5Degree.budget_iff](../src/S5Degree.lean) characterizes uniform validity of the printed bound under three upper limits. It holds exactly when at least one of alphabet size, modal depth and total diamond count is capped at one or less. The [independent translation check](notes/S5Review.md) and [finite enumeration](../src/s5_check.py) concern the printed claim. They do not establish how the authors' software behaves after preprocessing.

**Translations.** [Fidelity](notes/Fidelity.md) takes a set of required joint readings $L$, a set of permitted ones $H$ and the realized set $T$. It checks $L\\subseteq T\\subseteq H$ and can [minimize](../src/FidelityHit.lean) the number of observed coordinates needed to witness failure. The choice of observations and the two bounds is an input. [Conservation](notes/Conservation.md) studies whether adding new definitions preserves old consequences and whether every old model admits an expansion on its own frame. [Other research directions](notes/Frontiers.md) · [Scope of priority claims](notes/Priority.md)

## Lean

The [source directory](../src/) contains the Lean modules and the independent Python checks. File names in the [theorem index](../results/theorems.csv) are relative to that directory. The [proof notes](notes/) link to individual modules.

From a fresh clone, with Lean 4.8.0 and Python 3.10+ on the path, run in the repository root. The build uses the standard Lean installation and local modules.

```sh
lean --version
python -B verify.py
LEAN_PATH=.build/checked lean -DwarningAsError=true examples/Check.lean
```

PowerShell

```powershell
lean --version
python -B verify.py
if ($LASTEXITCODE -ne 0) { throw "Verification failed" }
$env:LEAN_PATH = (Resolve-Path .build/checked).Path
lean -DwarningAsError=true examples/Check.lean
```

[Check.lean](../examples/Check.lean) imports the compiled modules. Use `#check` to read a proposition, `#print` to unfold a definition, and `#print axioms` to audit a theorem. For instance, inspect `Foundations.Machine.DTDS.Complete` alongside `Foundations.Machine.DTDS.end_to_end`. The last two evaluations give

```text
[(2, some 2), (3, none), (4, some 4), (5, some 6), (6, none), (7, some 7), (11, none), (12, some 12)]
[3, 6, 11, 20, 37, 70]
```

The second line covers budgets 0 through 70. The general statement is [Spectrum.classification](../src/HistorySpectrum.lean#L22). The [verifier](../verify.py) rebuilds the proof modules, inventories named theorems and rejects dependencies outside `propext`, `Quot.sound` and `Classical.choice`. An empty field in the [index](../results/theorems.csv) means that Lean reported no axioms. Read hypotheses separately. The [runtime tests](../results/runtime.json) illustrate the theorems. Source comparisons and priority judgments require separate review.

## 按问题查找证明

[单字母编码](notes/OneLetter.md) · [固定满二叉树](notes/BinaryTree.md) · [主体编号与语法掩码](notes/SourceMasks.md)

| 要检验的判断 | 从这里开始 | 对应声明 |
|---|---|---|
| 哪些层级可以有限检验，单式最少用几处 | [一般分类](notes/HistorySpectrum.md) · [最优单式](../src/HigherOptimal.lean) | `Spectrum.classification`、`Spectrum.end_to_end`、`Higher.Compact.optimal` |
| 历史重数与分叉度如何互相制约 | [精确重数](../src/TightFibre.lean) · [模型容量](../src/SevenSpectrum.lean) | `Tight.Exact.spectrum`、`Branching.power_minima`、`Spectrum.bridge` |
| 自适应查询能否识别固定框架的普适性 | [门槛与支线重数](notes/UniversalBoundaries.md) | `ThreeProbe.first_failure`、`ThreeProbe.no_adaptive_one_letter`、`ThreeProbe.DemandSharp.all_exits` |
| 限制负极性或要求共用赋值的效果 | [单式判准](../src/NegativeBudget.lean) · [单字母检验族](../src/OneLetterBasis.lean) | `NegativeBudget.criterion`、`OneLetterBasis.sharp`、`UniversalBoundaries.order_matters` |
| 新增条件是否改变旧结论，能否扩张每个旧模型 | [保守扩张](notes/Conservation.md) | `analyze_iff`、`Obstruction.minimal`、`Examples.boundary` |
| S5 的有限布尔展开需要多少世界 | [反例与上界](notes/S5Degree.md) | `S5Degree.translation_fails`、`S5Degree.corrected`、`S5Degree.budget_iff` |
| 两处判定与归约的机器界 | [总定理](notes/ExpSpace.md) · [编译与纸带](notes/Cell.md) · [印字与筛选](notes/Column.md) | `Bounded.end_to_end`、`clean_variants`、`joint_reduction` |
| 固定框架、路径与分叉 | [统一框架](notes/FixedFrame.md) · [精确宽度](notes/FibSplit.md) · [分离](notes/FibExt.md) · [补全](notes/FibFull.md) | `FixedFrame.probe_budget`、`FibExt.fixed_ext`、`FibCompletion.exact_gap` |
| 形式化会漏掉或引入哪些联合读值 | [双向检查](notes/Fidelity.md) | `Fidelity.all_contexts`、`Fidelity.diagnose`、`Fidelity.minimal` |
| 输入位串表示可满足公式，或须以坏输入、不可满足分别处理 | [解析](notes/Parser.md) · [搜索与计数](notes/Preparation.md) · [局部费用](notes/LocalCost.md) | `Pipeline.specification`、`Parser.parse_iff` |
| 双指数时限的机器如何产生单字母公式 | [确定时间与交替](notes/Alternation.md) · [五式](notes/Tape.md) · [三处](notes/Sharp.md) | `Alternation.finite_lower`、`Three.reduction` |
| 持续细分与复杂度分别需要几次历史检验 | [最少次数](notes/Sharp.md) · [两处](notes/Two.md) · [按列](notes/TwoColumn.md) · [公平性](notes/Breakpoint.md) | `Sharp.minimum`、`Sharp.mixed`、`TwoColumn.sharp`、`Layers.finite_certificate_signed` |
| 输入与输出程序能否在同一机器模型上实现 | [单带机](notes/Retain.md) · [输出机](notes/Front.md) · [总定理](../src/DTDSComplete.lean) | `DTDS.end_to_end`、`DTDS.exact_lower` |
| 历史分叉能否超过每个线性界，取见证用了什么选择 | [宽度](notes/SampleThreshold.md) · [可数选择](notes/SampleChoice.md) | `SampleThreshold.threshold`、`LinearSplit.fan_iff_countable` |
| 任意替换一个坐标何时保证整体实现 | [有限性与反例](../src/RectangularLimit.lean) · [判定中的应用](notes/Complete.md) | `Rectangular.exact_scope`、`Rectangular.joint_compact` |
| 主类和静态类如何共用搜索程序 | [模型与搜索](notes/Two.md) · [逐步执行与位长](notes/SearchEngine.md) | `Engine.two`、`Engine.workspace`、`Engine.signed` |
| 从前提检验局部后承，选出区分两套前提的观察 | [局部后承](notes/Consequence.md) · [观察表](notes/Knowledge.md) | `Consequence.strong_original`、`Knowledge.synthesis`、`Knowledge.minimal` |
| 单主体公式在原系统可证，或须额外认同个人与联合行动 | [反例](notes/Singleton.md) · [独立完备性](notes/Repair.md) · [可执行判定](notes/Fine.md) | `Fine.fast_iff`、`Fine.fast_repaired_iff`、`Repair.elimination`、`Canonical.repaired_complete` |
| 多个行动、时间和义务条件能否同时成立 | [完整判定与代价](notes/Tableau.md) · [公式的浅层定义与回查](notes/Definitions.md) | `Tableau.decideDTDS_iff`、`Definitions.conservative`、`Definitions.locate` |
| 模态与下一步能否换序，换序缺少哪个条件 | [路径包含与反赋值](notes/Shift.md) · [历史细分的必要性](notes/Flatten.md) | `Shift.transfer_iff`、`Shift.neither`、`Flatten.Boundary.memory_iff_test` |
| 对所有环境回应是否都有办法让某个有限前缀成功 | [确定性和时限](notes/Determinacy.md) · [综合归约与证明系统](notes/Synthesis.md) | `TraceGame.uniform_horizon`、`Integration.synth_correct`、`Integration.check_agrees` |
| 注记半连接是否能统一表达，增加空数据是否影响输出 | [查询翻译](notes/Guarded.md) · [全部多项式解](notes/Split.md) · [单点测试](notes/Domain.md) | `Guarded.equiexpressive_iff`、`Split.classify_all`、`DomainChange.one_test` |
| 改变形状与按列改名时允许哪些注记 | [形状与改名](notes/Keyed.md) | `Keyed.arity_periodic_iff`、`Keyed.independent_iff` |
| 检查原始输入和检查中间结果分别能表达什么 | [非零象限分类](notes/Support.md) · [有限链](notes/Chains.md) | `Support.classification`、`Chains.raw_iff`、`Chains.one_extra_suffices` |
| 汇总后的等级是否有共同实现见证 | [时间覆盖、删表与公平历史](notes/Coverage.md) | `Levels.attainment_iff`、`Grade.synthesis`、`Examples.contrast` |

## 研究目录

| 方向 | 已取得的结果 | 证明与入口 |
|---|---|---|
| 时间、行动与义务 | DTDS 解释系统的双指数时间上界与深度二下界，单主体完备性反例 | [上界](notes/Agency.md) · [下界](notes/Recall.md) · [反例](notes/Singleton.md) |
| 表达所需的最小观察 | 四值部分表上的表达判据，构造公式与无解证书，判断新点上的不确定性 | [证明](notes/Separation.md) · [工具](../src/separate.py) |
| 规则的例外与分层 | 单见证与双见证的 NL、P 完全性分类，小属性集算法及条件时间下界 | [说明](notes/ContextRank.md) · [证明](../src/ContextRank.lean) |
| 带注记的关系 | 无序选择的充要条件、有限格的乘法项分类、正存在保护片段的表达判据 | [置换与表达](notes/Symmetry.md) · [多项式与保护](notes/Polynomial.md) |
| 模态逻辑 | 可行见证升级为可保证结果的条件。给出赋值受限时的对应定理、四点反模型和表格判定器 | [说明](notes/Modal.md) · [Modal.lean](../src/Modal.lean) |
| 四值逻辑 | 有限原子消去保留对剩余语言的全部后承。判定失败时输出反赋值 | [说明](notes/FourValued.md) · [FourValued.lean](../src/FourValued.lean) |
| 非单调推理 | 有限 ObjectRank 轮数的紧界。严格比例语义下谨慎单调性失效的基数谱 | [说明](notes/Defaults.md) · [Defaults.lean](../src/Defaults.lean) |
| 结构证明论 | 写出两种自然演绎系统，证明上下文替换、切规则可容许性和带前提的否定翻译等价 | [说明](notes/Translation.md) · [Translation.lean](../src/Translation.lean) |
| 逻辑后承 | 按包含关系极小的充分集何时有逐项反模型证书。附[有限截集计算](../src/transversals.py) | [说明](notes/Certificates.md) · [Certificates.lean](../src/Certificates.lean) |
| 关系与模型 | 局部相容到整体解的坐标条件。自然数重数上有序半连接的显式公式、唯一性条件及共同见证 | [说明](notes/Gluing.md) · [Gluing.lean](../src/Gluing.lean) |
| 可表达性 | 有限表达式的总重数上界及标量表达式的扰动界，给出不能实现乘法的条件 | [说明](notes/Growth.md) · [Growth.lean](../src/Growth.lean) |
| 良基性 | 区分沿可选路径下降和沿所有边下降。求出两类秩的逐点最小值，给出无限分支反例 | [说明](notes/Descent.md) · [Descent.lean](../src/Descent.lean) |
| 组合原理与构造性 | 受限二染色下所有正目标大小的精确阈值，无限版与有限全知原则 LPO 的等价 | [说明](notes/Ramsey.md) · [Ramsey.lean](../src/Ramsey.lean) |
| 加法数论 | 连续整数生成的加法半群，成员判定、表示长度、导子及最大缺口 | [说明](notes/Coins.md) · [Coins.lean](../src/Coins.lean) |

## 公开问题与已推进的部分

### 半连接的显式公式与表达能力

[Kolaitis，第 17 页第 1、2 问](https://arxiv.org/pdf/2603.00448#page=17)没有固定“闭式”和“利用半连接计算”的形式语言。本库分别固定可用结构与运算。若每个纤维内已有顺序，左侧各行重数为 $r_i$，右侧总额为 $B$，则第 $i$ 项取

$$
\min\left(r_i,\max\left(0,B-\sum_{j \lt i} r_j\right)\right).
$$

前缀稳定性使这个解唯一。去掉该条件后四条要求不能保证唯一。反过来，两条完全对称的单位行分配一个单位时，完全置换不变的输出无法满足所要求的总量。详见 [Gluing](notes/Gluing.md)。

通常的半环半连接要把两个唯一匹配元组的重数相乘。在有限表达式中，若每步输出总重数不超过输入总重数之和，两个输入各重 $n$，整个表达式的输出至多为 $cn$，故无法普遍实现乘积。即使一侧只取 0 或 1，标量加、截断减、最小和最大组成的语言仍有另一种限制。加入阈值测试后可以处理有界的一侧。详见 [Growth](notes/Growth.md)。这些结果保留全部附加条件。

### 原问题与处理范围

| 来源 | 进展与边界 |
|---|---|
| [Le Houérou、Levy Patey、Yokoyama，修订本问题 1.1](https://arxiv.org/pdf/2404.18974v3#page=2) | 需区分原基底上的受限保守性和加强基底后的结果。这里的受限染色定理没有解决一般的保守性问题。[版本与证明范围](notes/Ramsey.md) |
| [Rong 与 Ding，§4.4](https://arxiv.org/pdf/2510.22175v3#page=19) | 原文给出双指数空间上界。本库给出[单带判定与匹配的单带归约](notes/Complete.md)，另有[单主体修订](notes/Repair.md)及[双主体片段](notes/Fine.md)的机检。 |
| [Carr 等，§7](https://arxiv.org/pdf/2504.16938v1#page=15) | 会议稿已有多项式时间上界。区分[显式表](notes/Defaults.md)与[属性及规则输入](notes/ContextRank.md)，给出判定复杂度分类。 |

## 项目与文献入口

- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) 有一阶逻辑、算术与可证性方面的工作。本库对命题片段给出独立构造，未移植其代码。
- [LogiKEy 的 STIT 实现](https://github.com/cbenzmueller/LogiKEy/blob/30cdc2ea6f1411d4f1affdeb105c71280635683c/Deontic-Logics/IOL/IO_out2_STIT.thy) 以关系上的全称量词解释选择。对应条件见模态笔记。
- [fde-lean](https://github.com/cyborg-garden/fde-lean) 为四值逻辑提供序列演算研究入口。这里的判定器检验语义后承，失败见证是一个赋值。
- 复核日期为 2026 年 12 月 30 日。问题状态以各笔记注明的版本和查阅范围为限。机检只保证形式命题在所列依赖下成立，首创性还要另做文献核查。

## 复核

[声明清单](../results/theorems.csv)中的文件名均相对于 [src/](../src/)。[逐题笔记](notes/)可直接跳转到相应源文件。以下命令从仓库根目录执行。

安装 [Lean 4.8.0](../lean-toolchain) 和 Python 3.10 或更新版本。本库可以独立构建，无需 mathlib 或网络下载数据。按[本地导入表](../results/imports.json)分层构建。在仓库根目录执行以下命令，一次完成 Lean 编译、公理依赖审计、运行示例和五项独立的 Python 检查。

```sh
python -B verify.py
```

单独重跑示例或独立检查时可用以下命令。

```sh
lean -DwarningAsError=true src/Growth.lean
python src/transversals.py
python src/separate.py
python src/temporal_check.py
python src/rank_check.py
python -I -B -S src/s5_check.py
```

全库核验覆盖 453 个 Lean 模块、5,334 个命名定理，其中 655 个未报告公理依赖，3,942 个使用 `Classical.choice`。[142 项 Lean 运行检查](../results/runtime.json) 包含历史必然分类与最优公式的示例。另以 Python 独立枚举 S5 反例的 340 组赋值。

[检查程序](../verify.py) 在本地临时目录生成副本，以警告为错误编译，逐条加入 `#print axioms`，检查依赖并更新[统计](../results/verification.json)和[逐条清单](../results/theorems.csv)。清单包括私有辅助定理，按源码中的命名声明计数。临时目录为 `.build/checked`。启用 Lean 4.8.0 后，可在该目录中用 `LEAN_PATH=.`（PowerShell 为 `$env:LEAN_PATH=(Get-Location).Path`）执行测试文件 `lean TrialHistorySpectrum.lean`、`lean TrialExpSpace.lean`、`lean TrialFidelity.lean`、`lean TrialKnowledge.lean`、`lean TrialParser.lean`、`lean TrialPreparation.lean` 或 `lean TrialTableau.lean`。空依赖栏表示 Lean 未列出公理。仅允许 Lean 的 `propext`、`Quot.sound`、`Classical.choice`，不用新增公理或占位证明。若研究构造性，应回到具体声明检查参数中是否已显式假设某项逻辑原则。
