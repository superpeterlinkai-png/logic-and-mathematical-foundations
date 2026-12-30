# DTDS 复杂度、历史算子次数与反审结果

2026 年 12 月 30 日 · [三处](Sharp.md) · [两处](Two.md) · [源机与生成](Alternation.md) · [多带机](Machine.md) · [定理清单](results/theorems.csv) · [先例](Priority.md)

## 1　可送审的结论

[Rong 与 Ding v3，第 19 页 §4.4](https://arxiv.org/pdf/2510.22175v3#page=19) 对解释系统可满足性给出 2-EXPSPACE 上界，预期为 2-EXPTIME 完全。这里按定义 1–4 和第 8 页正式的直到次序处理。主体集显式列出、有限非空。公式按树形语法给出。分支时间结构另有其问题，本页只在写明的地方采用固定树。

**完整 DTDS。** 本库的数学证明得到确定性双指数时间完全性。下界可固定一位主体，删去行动与义务，只留单字母、布尔运算、下一步、强直到和三处历史必然。上界的逻辑正确性、位串判定和库内计数是 Lean 定理。转换到标准机器的全部实现成本仍有手写推导，尤其见第 2 节。本库尚无无条件的整机 `2EXPTIMEComplete` 声明。

**出现次数。** 在上述历史片段中，按语法树计数。缩写展开，重复子式重复计。设 $b$ 只从左到右含两个内部历史检查 $\Box p,\Box X^{12}p$，最外层再写 $\Box b$。这族三处公式已经达到 2-EXPTIME 困难度。[旧九处](Nine.lean) 的参数清单与证明原样保留。新输出重排数据位，用相邻两个触发时刻检查互补后继，另用逐时的同类传播保证当前数据相等。[Sharp](Sharp.md) 给出逐格证明。

| 检验目标 | 结论与范围 |
|---|---|
| 所有初始同类的历史都要在任意晚的时刻之后继续分叉 | 可满足公式最少三处。`Sharp.minimum` 与 `attained` 是无条件 Lean 定理。第 $12t+9$ 格最少 $2^t$ 个初始类内的等价类，见 `Three.width_lower`、`width_upper` |
| 固定满二叉树上给节点标记，所有根路径须满足输入 | 公式内部一次达到双指数时间困难度。零处归约到单个无限字。外部根量化不计入语法树 |
| 解释系统可满足性的双指数时间困难度 | 最少两处、至多三处。按 [Two](Two.md) 的证明，两处可达当且仅当 EXPSPACE 与 2-EXPTIME 相等。未假定两类严格分离 |
| 至多两处，位置任意 | EXPSPACE 完全的证明稿。下界已有单字母安全性公式，只有三个互不嵌套的 $G$，其中内箱只读 $p$。上界的局部引理和确定图搜索已机检，端到端空间分析仍含书面组合 |
| 一处或零处 | PSPACE 完全，见 [OneScope](OneScope.lean) 与 [单字母先例](TwoColumn.md) |

正负极性可以比个数更精细地标出边界。若只要求所有严格嵌套的历史算子相对整式同极性，外层次数和极性不限，`Layers.finite_certificate_signed` 仍给出相同类型界与离开后固定的模型。两处困难实例属于这个片段。`Sharp.mixed` 说明能强制持续分叉的任何可满足公式都必须有两种内层极性。

## 2　三项证明任务的状态

| 原先的缺口 | 现有 Lean 声明 | 尚须区分的步骤 |
|---|---|---|
| 确定时间到交替空间 | [Alternation](Alternation.md) 的 `Program.origin`、`Control.physical_iff`、`Check.physical_iff`、`Program.rows_iff` 从满足时间界的确定型单带机直接得到有限扫描交替机及接受等价 | 只实现本归约所需方向。一般复杂度类的双向刻画和常见机器模型之间的标准模拟沿用文献 |
| 具体机器到五式的通用构造 | [Tape](Tape.md) 的 `Rule.present`、`Rule.rows_any`、`length_bound` 和 [有限生成器](AlternationGeneration.lean) 的 `finite_lower`，不再把机器的 `Presentation` 留给调用者 | 对象为有限字母的双向扫描规则，已实际接入上述模拟。原始输入滚动读取另有长度条件，已在实例中证完。构造量与长度有多项式界，转换为常规机器的运行时间仍由算法分析给出 |
| 从抽象计数到确定型多带机 | [Machine](Machine.md) 的栈编译、完整查表、筛行、固定点迭代、逆向可达循环、读根和条件整机定理 `Link.sufficient` | 必须构造两个统一程序，满足 `Prepares` 与 `TestsAll`。前者从原包生成合格点表并拒绝坏串，后者实现各点保留测试。现阶段只有部分子程序和合成定理 |

[Pipeline.specification](Pipeline.lean) 已无条件证明任意 $n$ 位输入被接受恰好当它正确编码了可满足公式，且库内计数不超过 $2^{2^{6n+8}}$。实际多带机的条件界为 $2^{2^{6n+8+j}}$，其中 $j$ 是由两项统一实现的固定指数决定的常数。不能把第一式直接当作第二式的步数。

**反审改变了一个计时前提。** 取 $a=p_{2^k}$，比较 $a\land\neg a$ 和 $a\land Xa$。在只有一个存活点的测试中，两者原包共享任意长前缀、点码相同，能否继续留在表中的答案却相反。两个根位都假，故单测最终答案不会发现问题。[Prefix.impossible](MachinePrefix.lean) 排除了任何只按公式结构量给出的单点附加因子。`cap_power_impossible` 直接否定原先幂次预算的统一实现条件。现已按原包位长重定 `Retains`，重证 `DTDS.time`、`prepared_decision`、`Link.dispatch` 和 `sufficient`。这消除了已知的不可实现要求，两个程序本身仍待实现。

## 3　从输入到答案

1. 固定决定语言 $L$ 的单带机和多项式 $p$，所有输入在 $2^{2^{p(n)}}$ 步内给出答案。[Chandra、Kozen、Stockmeyer，第 122、124–125 页](https://users.cs.fiu.edu/~giri/teach/5420/f01/papers/p114-chandra.pdf#page=9) 的时间与地址核验是这一构造的理论来源。此处另证明决定后读头回到原点，给足时限就能在那里读出结果。取 $r=p(n)+n+2$，在 $2^r$ 个格上保存两个计数器，逐步核查局部三格。递减时间时只需增加至多一个地址单位，联合界避免溢出。
2. [TapeCompiler](TapeCompiler.lean) 按有限控制表生成行内、相邻和跨行命题约束，并给出逐项局部表示证明。左右扫描值必须与真实前后缀相符。各格共享同一个分支。初始、目标、转移通过 [RowTree](RowTree.md) 接到有限接受树与行制胜。
3. [Challenge](Challenge.md) 先写格，再准许环境挑战。首次挑战要求立即结束，无挑战时须达到合格的接受行。低位地址约束识别跨行的同一列。经 [有限迹策略](Synthesis.md) 和 [顺序校验](TurnOrder.md)，制胜对应不可满足。
4. 让交替核验的目标是原机给出 `false`。于是行制胜恰为负例，原输入为正恰好等于新公式可满足。`Alternation.ReductionAt` 同时约束该公式、固定树上的式子、实际位串和 `Pipeline.decideBits` 的布尔结果。`Generator.generate` 依赖固定布尔表和加乘表达式，不在生成时模拟长时限。
5. [Parser](Parser.md) 和 [Preparation](Preparation.md) 处理反向判定所需的解析、候选和筛选。[Machine](Machine.md) 对照原计数列出已有的带机模拟、未实现的调用和输入成本。极小样例才实际执行枚举，复杂度级别的输入靠一般定理处理。

## 4　哪些反例改变了判断

| 受检命题 | 最小或小规模见证 | 证明的修正或适用范围 |
|---|---|---|
| 同一压缩标记的每条历史都有对应的联合前驱 | [Predecessor](Predecessor.lean) 以两个单点时刻、不同的过去、相同的未来反驳。旧说明连过去也取相同，反例不成立 | 改正 [Agency §4](Agency.md) 与 [Tableau §3](Tableau.md)。具体证明保留指定时刻选代表的次序 |
| 选择顺序可以直接交换 | [TurnOrder](TurnOrder.md) 以控制位须等于当轮环境位为例。先读才能保证相等 | 延迟一轮并保护末位，结点至多 $8s+7$ |
| 2025 年铺砖勘误的显示公式与游戏等价 | [Artale 等 v2 第 17–19 页](https://arxiv.org/pdf/2211.14913v2#page=19) 的两行走廊，每个顶格归环境，目标式却读控制方闲置位 | `Corridor.false_positive`、`idle_tile` 只反驳所印归约。挑战位路线不调用它 |
| 九次历史算子及相同内式列表足以确保两种树语义一致 | `Nine.boundary` 的公式要求每条路径最终永远为真，同时每个节点都还可在三步后达到假。只取最终恒真的路径能保留每个有限节点。全路径树还包含一条反复达到假的路径 | [TreeBoundary](TreeBoundary.lean) 给出对角路径。固定树结论严格限于具体归约输出 |
| 单主体局部后承总可由有限证明恢复 | [Consequence](Consequence.md) 有可满足的无限前提反例 | 有限前提、明确极性条件或统一有限观察条件下恢复 |
| 半连接的单点检验能直接丢掉零列输入 | [Keyed](Keyed.md) 中二元域和对偶数环给出不同的分界 | 输入的列数、公共列和允许的改名方式必须一同指定 |

## 5　复核顺序

先查 [有限生成器](AlternationGeneration.lean)、[两处下界](TwoColumnSharp.lean)、[次数最小性](Sharp.lean)、[主类与公平性](Two.md) 及 [整机接口](MachineLink.lean)。从 [导入表](results/imports.json) 追溯依赖，用 `python verify.py` 重编译并核对 [公理依赖](results/theorems.csv) 和 [运行结果](results/runtime.json)。[先例](Priority.md) 区分已发表的方法与本库希望进一步核验的命题。
