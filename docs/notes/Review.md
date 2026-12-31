# DTDS 复杂度、历史算子次数与反审结果

2026 年 12 月 30 日 · [单带总定理](Complete.md) · [三处](Sharp.md) · [两处](Two.md) · [源机与生成](Alternation.md) · [多带机](Machine.md) · [定理清单](../../results/theorems.csv) · [先例](Priority.md)

## 1　可送审的结论

[Rong 与 Ding v3，第 19 页 §4.4](https://arxiv.org/pdf/2510.22175v3#page=19) 对解释系统可满足性给出 2-EXPSPACE 上界，预期为 2-EXPTIME 完全。这里按定义 1–4 和第 8 页正式的直到次序处理。主体集显式列出、有限非空。公式按树形语法给出。分支时间结构另有其问题，本页只在写明的地方采用固定树。

**完整 DTDS。** [DTDS.end_to_end](../../src/DTDSComplete.lean) 在同一个确定型单带机模型上证明可满足性是 2-EXPTIME 完全的。归约机首次停机时给出完整输出串，读写头回到原点。下界可固定一位主体，删去行动与义务，只留单字母、布尔运算、下一步、强直到和三处历史必然。

**出现次数。** 在上述历史片段中，按语法树计数。缩写展开，重复子式重复计。设 $b$ 只从左到右含两个内部历史检查 $\Box p,\Box X^{12}p$，最外层再写 $\Box b$。这族三处公式已经达到 2-EXPTIME 困难度。[旧九处](../../src/Nine.lean) 的参数清单与证明原样保留。新输出重排数据位，用相邻两个触发时刻检查互补后继，另用逐时的同类传播保证当前数据相等。[Sharp](Sharp.md) 给出逐格证明。

| 检验目标 | 结论与范围 |
|---|---|
| 所有初始同类的历史都要在任意晚的时刻之后继续分叉 | 可满足公式最少三处。`Sharp.minimum` 与 `attained` 是无条件 Lean 定理。第 $12t+9$ 格最少 $2^t$ 个初始类内的等价类，见 `Three.width_lower`、`width_upper` |
| 指定历史所在类每步严格缩小 | [最少两处](Linear.md)，第 $t$ 层的最小宽度是 $t+1$。选出整个无限见证序列的原则等价于[可数选择](SampleChoice.md) |
| 强迫所有满足模型的宽度突破每个 $1+Ct$ | [最少三处](SampleThreshold.md)，`SampleThreshold.threshold` 同时排除不可满足式的空真 |
| 固定满二叉树上给节点标记，所有根路径须满足输入 | 公式内部一次达到双指数时间困难度。零处归约到单个无限字。外部根量化不计入语法树 |
| 解释系统可满足性的双指数时间困难度 | 最少两处、至多三处。按 [Two](Two.md) 的证明，两处可达当且仅当 EXPSPACE 与 2-EXPTIME 相等。未假定两类严格分离 |
| 至多两处，位置任意 | [EXPSPACE 完全](ExpSpace.md)。[同一台单带归约机](../../src/ExpSpace.lean) 输出只有三个不嵌套 $G$ 的单字母安全式。[逐步带格界](Cell.md) 对非法输入也成立 |
| 一处或零处 | PSPACE 完全，结合 [OneScope 的语义消去](../../src/OneScope.lean) 与[已有的单字母 LTL 结果](TwoColumn.md) 得出 |

正负极性可以比个数更精细地标出边界。若只要求所有严格嵌套的历史算子相对整式同极性，外层次数和极性不限，`Layers.finite_certificate_signed` 仍给出相同类型界与离开后固定的模型。两处困难实例属于这个片段。`Sharp.mixed` 说明能强制持续分叉的任何可满足公式都必须有两种内层极性。

[取样与空间](../../src/DTDSComplete.lean)的 `signed_profile` 将这一极性条件直接接到原文语义、可执行答案、可数小模型和空间界。对有 $m$ 个语法结点的可满足式，同一模型所有时刻的宽度至多 $1+t2^m$。位置任意的两处片段是其特例。

## 2　三项证明任务的状态

| 原先的缺口 | 现有 Lean 声明 | 尚须区分的步骤 |
|---|---|---|
| 确定时间到交替空间 | [Alternation](Alternation.md) 的 `Program.origin`、`Control.physical_iff`、`Check.physical_iff`、`Program.rows_iff` 从满足时间界的确定型单带机直接得到有限扫描交替机及接受等价 | 只实现本归约所需方向。一般复杂度类的双向刻画和常见机器模型之间的标准模拟沿用文献 |
| 具体机器到五式的通用构造 | [Tape](Tape.md) 的 `Rule.present`、`Rule.rows_any`、`length_bound` 和 [有限生成器](../../src/AlternationGeneration.lean) 的 `finite_lower`，不再把机器的 `Presentation` 留给调用者 | 对象为有限字母的双向扫描规则，已实际接入上述模拟。原始输入滚动读取另有长度条件，已在实例中证完。[印字机](../../src/PrintResult.lean) 与 [单带输出](../../src/RetainOutput.lean) 在多项式时间内输出相同的规范包 |
| 从抽象计数到带机 | [Front.prepares、Front.testsAll](../../src/FrontComplete.lean) 提供两个统一程序，从原包生成合格表并拒绝坏串，按原包和存活表逐点检验 | [单带机](../../src/RetainHalt.lean) 证明输入符号分离和首次回答，包含编译扫描的时间 |

[Pipeline.specification](../../src/Pipeline.lean) 保留原来 $2^{2^{6n+8}}$ 的抽象计数界。取 $j=13$，实际多带机的时限为 $2^{2^{6n+21}}$，模拟为单带机后的时限为 $2^{2^{6n+22}}$。三者都从原始的 $n$ 位输入出发。对应时间是各自定义的操作步数。

**反审改变了一个计时前提。** 取 $a=p_{2^k}$，比较 $a\land\neg a$ 和 $a\land Xa$。在只有一个存活点的测试中，两者原包共享任意长前缀、点码相同，能否继续留在表中的答案却相反。两个根位都假，故单测最终答案不会发现问题。[Prefix.impossible](../../src/MachinePrefix.lean) 排除了任何只按公式结构量给出的单点附加因子。`cap_power_impossible` 直接否定原先幂次预算的统一实现条件。现已按原包位长重定 `Retains`，重证 `DTDS.time`、`prepared_decision`、`Link.dispatch` 和 `sufficient`。[前端](Front.md) 与 [逐点保留](Retain.md) 已按这一预算实现。

## 3　从输入到答案

1. 固定决定语言 $L$ 的单带机和多项式 $p$，所有输入在 $2^{2^{p(n)}}$ 步内给出答案。[Chandra、Kozen、Stockmeyer，第 122、124–125 页](https://users.cs.fiu.edu/~giri/teach/5420/f01/papers/p114-chandra.pdf#page=9) 的时间与地址核验是这一构造的理论来源。此处另证明决定后读头回到原点，给足时限就能在那里读出结果。取 $r=p(n)+n+2$，在 $2^r$ 个格上保存两个计数器，逐步核查局部三格。递减时间时只需增加至多一个地址单位，联合界避免溢出。
2. [TapeCompiler](../../src/TapeCompiler.lean) 按有限控制表生成行内、相邻和跨行命题约束，并给出逐项局部表示证明。左右扫描值必须与真实前后缀相符。各格共享同一个分支。初始、目标、转移通过 [RowTree](RowTree.md) 接到有限接受树与行制胜。
3. [Challenge](Challenge.md) 先写格，再准许环境挑战。首次挑战要求立即结束，无挑战时须达到合格的接受行。低位地址约束识别跨行的同一列。经 [有限迹策略](Synthesis.md) 和 [顺序校验](TurnOrder.md)，制胜对应不可满足。
4. 让交替核验的目标是原机给出 `false`。于是行制胜恰为负例，原输入为正恰好等于新公式可满足。`Alternation.ReductionAt` 同时约束该公式、固定树上的式子、实际位串和 `Pipeline.decideBits` 的布尔结果。`Generator.generate` 依赖固定布尔表和加乘表达式，不在生成时模拟长时限。
5. [前端](Front.md) 以子式键生成行和表，[保留测试](Retain.md) 在点表和存活表上重算相容与可达，[栈编译](Machine.md) 和单带扫描逐步模拟，两种带机的结果与相同的位串规格一致。小样例可实际执行，大输入由一般定理覆盖。

## 4　哪些反例改变了判断

| 受检命题 | 最小或小规模见证 | 证明的修正或适用范围 |
|---|---|---|
| 同一压缩标记的每条历史都有对应的联合前驱 | [Predecessor](../../src/Predecessor.lean) 以两个单点时刻、不同的过去、相同的未来反驳。旧说明连过去也取相同，反例不成立 | 改正 [Agency §4](Agency.md) 与 [Tableau §3](Tableau.md)。具体证明保留指定时刻选代表的次序 |
| 选择顺序可以直接交换 | [TurnOrder](TurnOrder.md) 以控制位须等于当轮环境位为例。先读才能保证相等 | 延迟一轮并保护末位，结点至多 $8s+7$ |
| 2025 年铺砖勘误的显示公式与游戏等价 | [Artale 等 v2 第 17–19 页](https://arxiv.org/pdf/2211.14913v2#page=19) 的两行走廊，每个顶格归环境，目标式却读控制方闲置位 | `Corridor.false_positive`、`idle_tile` 只反驳所印归约。挑战位路线不调用它 |
| 九次历史算子及相同内式列表足以确保两种树语义一致 | `Nine.boundary` 的公式要求每条路径最终永远为真，同时每个节点都还可在三步后达到假。只取最终恒真的路径能保留每个有限节点。全路径树还包含一条反复达到假的路径 | [TreeBoundary](../../src/TreeBoundary.lean) 给出对角路径。固定树结论严格限于具体归约输出 |
| 单主体局部后承总可由有限证明恢复 | [Consequence](Consequence.md) 有可满足的无限前提反例 | 有限前提、明确极性条件或统一有限观察条件下恢复 |
| 半连接的单点检验能直接丢掉零列输入 | [Keyed](Keyed.md) 中二元域和对偶数环给出不同的分界 | 输入的列数、公共列和允许的改名方式必须一同指定 |

## 5　复核顺序

先查[总定理与归约定义](../../src/DTDSComplete.lean)、[全关系语义](../../src/RetainSemantics.lean)、[两处空间总定理](../../src/ExpSpace.lean)及[最小次数](../../src/SampleThreshold.lean)。从 [导入表](../../results/imports.json) 追溯依赖，用 `python verify.py` 重编译并核对 [公理依赖](../../results/theorems.csv) 和 [运行结果](../../results/runtime.json)。[先例](Priority.md) 区分已发表的方法与本库希望进一步核验的命题。
