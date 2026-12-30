# 逻辑与数学基础研究

**Logic and Mathematical Foundations** · 私有研究库 · Lean 4.8.0

这里研究形式系统的推理能力、模型构造及其算术条件。每一篇笔记都以定义和假设限定结论的范围。定理名可在同名 Lean 文件和[证明清单](results/theorems.csv)中检索。优先按问题进入，证明依赖与检查方法见文末。

**[历史必然的完整门槛与模型容量](HistorySpectrum.md)** 证明逐式普适性恰在 $k=2^p+p$（$p\ge1$）失去有限检验，允许自适应查询时分界相同。[三处通用二叉框架的最优历史重数](TightExact.md) 在每个出口 $n$ 同时达到 $n+1$。[区间判准与最优单式](Higher.md) 配有[检验生成器](SingleTest.lean)。[分离性判准](SeparationCriterion.lean) 将有限检验与保持分叉度上限时能否免去历史重名联系起来。

**[AAAI-17 的 S5 最小模型界复核](S5Review.md)** 对读英文和法文的表规则，直接验证定理 2 的两世界展开，区分已有的 K 反例和这里的 S5 反例。附[离线枚举](s5_check.py)及第三方求解器复现方法。

**[固定框架的三处门槛与单字母压缩](UniversalBoundaries.md)** 证明总出现次数从二增到三时，逐式普适性首次失去有限检验。限制负极性次数则有一般的单公式判准。任意理论的共同检验可压到单字母、每式两处、深度二。另有[新增定义的保守性检查器与反模型](Conservation.md)、[S5 菱形度数上界的反例与修正](S5Degree.md)及[先例核查](HistoryPriorArt.md)。

**[两处历史必然的 EXPSPACE 完全性](ExpSpace.md)** 给出逐步计量的单带机和多项式时间归约。**[完整 DTDS 的 2-EXPTIME 完全性](Complete.md)** 处理行动、联合行动和义务。相关研究见[文献核查](PriorArtAudit.md)与[反审](Review.md)。

**[用一条公式检查固定框架](FixedFrame.md)** 连接可满足性、分叉宽度和路径补全。**[双向语义检查](Fidelity.md)** 从模型读值差异找到最小观察项组，配合[区分公式](Knowledge.md)使用。另见[公共列和零列关系的分类](Keyed.md)。

**[三项研究的既有结果与原创性判断](Priority.md)** 汇总直接先例、核对范围和优先送审的命题。[问题原貌和其他进展](Frontiers.md) 保留原文版本及各方向的边界。

## 当前结果的使用入口

| 要检验的判断 | 从这里开始 | 对应声明 |
|---|---|---|
| 哪些层级可以有限检验，单式最少用几处 | [一般分类](HistorySpectrum.md) · [最优单式](HigherOptimal.lean) | `Spectrum.classification`、`Spectrum.end_to_end`、`Higher.Compact.optimal` |
| 历史重数与分叉度如何互相制约 | [精确重数](TightFibre.lean) · [模型容量](SevenSpectrum.lean) | `Tight.Exact.spectrum`、`Branching.power_minima`、`Spectrum.bridge` |
| 自适应查询能否识别固定框架的普适性 | [门槛与支线重数](UniversalBoundaries.md) | `ThreeProbe.first_failure`、`ThreeProbe.no_adaptive_one_letter`、`ThreeProbe.DemandSharp.all_exits` |
| 限制负极性或要求共用赋值的效果 | [单式判准](NegativeBudget.lean) · [单字母检验族](OneLetterBasis.lean) | `NegativeBudget.criterion`、`OneLetterBasis.sharp`、`UniversalBoundaries.order_matters` |
| 新增条件是否改变旧结论，能否扩张每个旧模型 | [保守扩张](Conservation.md) | `analyze_iff`、`Obstruction.minimal`、`Examples.boundary` |
| S5 的有限布尔展开需要多少世界 | [反例与上界](S5Degree.md) | `S5Degree.translation_fails`、`S5Degree.corrected`、`S5Degree.budget_iff` |
| 两处判定与归约的机器界 | [总定理](ExpSpace.md) · [编译与纸带](Cell.md) · [印字与筛选](Column.md) | `Bounded.end_to_end`、`clean_variants`、`joint_reduction` |
| 固定框架、路径与分叉 | [统一框架](FixedFrame.md) · [精确宽度](FibSplit.md) · [分离](FibExt.md) · [补全](FibFull.md) | `FixedFrame.probe_budget`、`FibExt.fixed_ext`、`FibCompletion.exact_gap` |
| 形式化会漏掉或引入哪些联合读值 | [双向检查](Fidelity.md) | `Fidelity.all_contexts`、`Fidelity.diagnose`、`Fidelity.minimal` |
| 输入位串表示可满足公式，或须以坏输入、不可满足分别处理 | [解析](Parser.md) · [搜索与计数](Preparation.md) · [局部费用](LocalCost.md) | `Pipeline.specification`、`Parser.parse_iff` |
| 双指数时限的机器如何产生单字母公式 | [确定时间与交替](Alternation.md) · [五式](Tape.md) · [三处](Sharp.md) | `Alternation.finite_lower`、`Three.reduction` |
| 持续细分与复杂度分别需要几次历史检验 | [最少次数](Sharp.md) · [两处](Two.md) · [按列](TwoColumn.md) · [公平性](Breakpoint.md) | `Sharp.minimum`、`Sharp.mixed`、`TwoColumn.sharp`、`Layers.finite_certificate_signed` |
| 输入与输出程序能否在同一机器模型上实现 | [单带机](Retain.md) · [输出机](Front.md) · [总定理](DTDSComplete.lean) | `DTDS.end_to_end`、`DTDS.exact_lower` |
| 历史分叉能否超过每个线性界，取见证用了什么选择 | [宽度](SampleThreshold.md) · [可数选择](SampleChoice.md) | `SampleThreshold.threshold`、`LinearSplit.fan_iff_countable` |
| 任意替换一个坐标何时保证整体实现 | [有限性与反例](RectangularLimit.lean) · [判定中的应用](Complete.md) | `Rectangular.exact_scope`、`Rectangular.joint_compact` |
| 主类和静态类如何共用搜索程序 | [模型与搜索](Two.md) · [逐步执行与位长](SearchEngine.md) | `Engine.two`、`Engine.workspace`、`Engine.signed` |
| 从前提检验局部后承，选出区分两套前提的观察 | [局部后承](Consequence.md) · [观察表](Knowledge.md) | `Consequence.strong_original`、`Knowledge.synthesis`、`Knowledge.minimal` |
| 单主体公式在原系统可证，或须额外认同个人与联合行动 | [反例](Singleton.md) · [独立完备性](Repair.md) · [可执行判定](Fine.md) | `Fine.fast`、`Repair.elimination`、`Canonical.repaired_complete` |
| 多个行动、时间和义务条件能否同时成立 | [完整判定与代价](Tableau.md) · [公式的浅层定义与回查](Definitions.md) | `Tableau.decideDTDS_iff`、`Definitions.conservative`、`Definitions.locate` |
| 模态与下一步能否换序，换序缺少哪个条件 | [路径包含与反赋值](Shift.md) · [历史细分的必要性](Flatten.md) | `Shift.transfer_iff`、`Shift.neither`、`Flatten.Boundary.memory_iff_test` |
| 对所有环境回应是否都有办法让某个有限前缀成功 | [确定性和时限](Determinacy.md) · [综合归约与证明系统](Synthesis.md) | `TraceGame.uniform_horizon`、`Integration.synth_correct`、`Integration.check_agrees` |
| 注记半连接是否能统一表达，增加空数据是否影响输出 | [查询翻译](Guarded.md) · [全部多项式解](Split.md) · [单点测试](Domain.md) | `Guarded.equiexpressive_iff`、`Split.classify_all`、`DomainChange.one_test` |
| 改变形状与按列改名时允许哪些注记 | [形状与改名](Keyed.md) | `Keyed.arity_periodic_iff`、`Keyed.independent_iff` |
| 检查原始输入和检查中间结果分别能表达什么 | [非零象限分类](Support.md) · [有限链](Chains.md) | `Support.classification`、`Chains.raw_iff`、`Chains.one_extra_suffices` |
| 汇总后的等级是否有共同实现见证 | [时间覆盖、删表与公平历史](Coverage.md) | `Levels.attainment_iff`、`Grade.synthesis`、`Examples.contrast` |

完整语言与两处片段均已接到任意位串上的单带机。前者给出[时间界](Complete.md)。后者的[空间定理](ExpSpace.md)逐步约束机头，并把早先的[抽象工作帧](SearchEngine.md)和实际带格分开。大输入依靠证明，直接求值只适合小例。

## 研究目录

| 方向 | 已取得的结果 | 证明与入口 |
|---|---|---|
| 时间、行动与义务 | DTDS 解释系统的双指数时间上界与深度二下界，单主体完备性反例 | [上界](Agency.md) · [下界](Recall.md) · [反例](Singleton.md) |
| 表达所需的最小观察 | 四值部分表上的表达判据，构造公式与无解证书，判断新点上的不确定性 | [证明](Separation.md) · [工具](separate.py) |
| 规则的例外与分层 | 单见证与双见证的 NL、P 完全性分类，小属性集算法及条件时间下界 | [说明](ContextRank.md) · [证明](ContextRank.lean) |
| 带注记的关系 | 无序选择的充要条件、有限格的乘法项分类、正存在保护片段的表达判据 | [置换与表达](Symmetry.md) · [多项式与保护](Polynomial.md) |
| 模态逻辑 | 可行见证升级为可保证结果的条件。给出赋值受限时的对应定理、四点反模型和表格判定器 | [说明](Modal.md) · [Modal.lean](Modal.lean) |
| 四值逻辑 | 有限原子消去保留对剩余语言的全部后承。判定失败时输出反赋值 | [说明](FourValued.md) · [FourValued.lean](FourValued.lean) |
| 非单调推理 | 有限 ObjectRank 轮数的紧界。严格比例语义下谨慎单调性失效的基数谱 | [说明](Defaults.md) · [Defaults.lean](Defaults.lean) |
| 结构证明论 | 写出两种自然演绎系统，证明上下文替换、切规则可容许性和带前提的否定翻译等价 | [说明](Translation.md) · [Translation.lean](Translation.lean) |
| 逻辑后承 | 按包含关系极小的充分集何时有逐项反模型证书。附[有限截集计算](transversals.py) | [说明](Certificates.md) · [Certificates.lean](Certificates.lean) |
| 关系与模型 | 局部相容到整体解的坐标条件。自然数重数上有序半连接的显式公式、唯一性条件及共同见证 | [说明](Gluing.md) · [Gluing.lean](Gluing.lean) |
| 可表达性 | 有限表达式的总重数上界及标量表达式的扰动界，给出不能实现乘法的条件 | [说明](Growth.md) · [Growth.lean](Growth.lean) |
| 良基性 | 区分沿可选路径下降和沿所有边下降。求出两类秩的逐点最小值，给出无限分支反例 | [说明](Descent.md) · [Descent.lean](Descent.lean) |
| 组合原理与构造性 | 受限二染色下所有正目标大小的精确阈值，无限版与有限全知原则 LPO 的等价 | [说明](Ramsey.md) · [Ramsey.lean](Ramsey.lean) |
| 加法数论 | 连续整数生成的加法半群，成员判定、表示长度、导子及最大缺口 | [说明](Coins.md) · [Coins.lean](Coins.lean) |

## 公开问题与已推进的部分

### 半连接的显式公式与表达能力

[Kolaitis，第 17 页第 1、2 问](https://arxiv.org/pdf/2603.00448#page=17)没有固定“闭式”和“利用半连接计算”的形式语言。本库分别固定可用结构与运算。若每个纤维内已有顺序，左侧各行重数为 $r_i$，右侧总额为 $B$，则第 $i$ 项取

$$
\min\left(r_i,\max\left(0,B-\sum_{j<i} r_j\right)\right).
$$

前缀稳定性使这个解唯一。去掉该条件后四条要求不能保证唯一。反过来，两条完全对称的单位行分配一个单位时，完全置换不变的输出无法满足所要求的总量。详见 [Gluing](Gluing.md)。

通常的半环半连接要把两个唯一匹配元组的重数相乘。在有限表达式中，若每步输出总重数不超过输入总重数之和，两个输入各重 $n$，整个表达式的输出至多为 $cn$，故无法普遍实现乘积。即使一侧只取 0 或 1，标量加、截断减、最小和最大组成的语言仍有另一种限制。加入阈值测试后可以处理有界的一侧。详见 [Growth](Growth.md)。这些结果保留全部附加条件。

### 其他仍需跟进的问题

| 来源 | 进展与边界 |
|---|---|
| [Le Houérou、Levy Patey、Yokoyama，修订本问题 1.1](https://arxiv.org/pdf/2404.18974v3#page=2) | 需区分原基底上的受限保守性和加强基底后的结果。这里的受限染色定理没有解决一般的保守性问题。[版本与证明范围](Ramsey.md) |
| [Rong 与 Ding，§4.4](https://arxiv.org/pdf/2510.22175v3#page=19) | 原文给出空间上界。本库给出[单带判定与匹配的单带归约](Complete.md)，另有[单主体修订](Repair.md)及[双主体片段](Fine.md)的机检。 |
| [Carr 等，§7](https://arxiv.org/pdf/2504.16938v1#page=15) | 会议稿已有多项式时间上界。区分[显式表](Defaults.md)与[属性及规则输入](ContextRank.md)，给出判定复杂度分类。 |

## 项目与文献入口

- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) 有一阶逻辑、算术与可证性方面的工作。本库对命题片段给出独立构造，未移植其代码。
- [LogiKEy 的 STIT 实现](https://github.com/cbenzmueller/LogiKEy/blob/30cdc2ea6f1411d4f1affdeb105c71280635683c/Deontic-Logics/IOL/IO_out2_STIT.thy) 以关系上的全称量词解释选择。对应条件见模态笔记。
- [fde-lean](https://github.com/cyborg-garden/fde-lean) 为四值逻辑提供序列演算研究入口。这里的判定器检验语义后承，失败见证是一个赋值。
- 复核日期为 2026 年 12 月 30 日。问题状态以各笔记注明的版本和查阅范围为限。机检只保证形式命题在所列依赖下成立，首创性还要另做文献核查。

## 复核

安装 [Lean 4.8.0](lean-toolchain) 和 Python 3.10 或更新版本。本库可以独立构建，无需 mathlib 或网络下载数据。按[本地导入表](results/imports.json)分层构建。命令在本目录执行。

```sh
python verify.py
lean -DwarningAsError=true Growth.lean
python transversals.py
python separate.py
python temporal_check.py
python rank_check.py
python -I -B -S s5_check.py
```

全库核验覆盖 452 个 Lean 模块、5,325 个命名定理，其中 646 个未报告公理依赖，3,942 个使用 `Classical.choice`。本轮增加 85 个模块、643 项声明，含辅助引理。[142 项 Lean 运行检查](results/runtime.json) 包含本轮 9 项历史必然检查。另以 Python 独立枚举 S5 反例的 340 组赋值。

[检查程序](verify.py) 在本地临时目录生成副本，以警告为错误编译，逐条加入 `#print axioms`，检查依赖并更新[统计](results/verification.json)和[逐条清单](results/theorems.csv)。清单包括私有辅助定理，按源码中的命名声明计数。临时目录为 `.build/checked`。启用 Lean 4.8.0 后，可在该目录中用 `LEAN_PATH=.`（PowerShell 为 `$env:LEAN_PATH=(Get-Location).Path`）执行测试文件 `lean TrialExpSpace.lean`、`lean TrialFidelity.lean`、`lean TrialKnowledge.lean`、`lean TrialParser.lean`、`lean TrialPreparation.lean` 或 `lean TrialTableau.lean`。空依赖栏表示 Lean 未列出公理。仅允许 Lean 的 `propext`、`Quot.sound`、`Classical.choice`，不用新增公理或占位证明。若研究构造性，应回到具体声明检查参数中是否已显式假设某项逻辑原则。

**English.** Independent research notes and machine-checked proofs in logic, arithmetic and combinatorics. Each module states its assumptions. The notes identify the precise restrictions used for partial answers to published questions. Run `python verify.py` for the declaration-level audit.
