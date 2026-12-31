# 从半连接到加权时间边，阈值何时保留见证

[Coverage.lean](../../src/Coverage.lean) · [Cuts.lean](../../src/Cuts.lean) · [Levels.lean](../../src/Levels.lean) · [Grade.lean](../../src/Grade.lean) · [Examples.lean](../../src/Examples.lean)

## 同一个交运算的两种用途

[Agency](Agency.md) 的时间边条件有两个要求。当前这条边必须相容。对目标时刻中的每个候选状态，还须能在源联合行动块里找到某个相容的前驱。这个前驱依目标状态而定。把一个源块中的状态列为行，一个目标时刻中的状态列为列，候选边的容量写作 $C_{ij}$。

下面研究该覆盖条件的一种加权推广。权重属于典范序反对称的交换含幺半环。写 $m_j(R)=\sum_i R_{ij}$。`Covers` 要求

$$\forall i,j,z,\qquad R_{ij}\preceq m_z(R).$$

`Correct` 要求在 $R\preceq C$ 中给出满足覆盖的逐项最大矩阵。若 $a+1=1$ 对所有 $a$ 成立，加法是并，`flat` 说明覆盖恰好要求所有列的总量相同。取 [Support](Support.md) 的交 $g_d$，计算

$$b=\bigwedge_z m_z(C),\qquad R_{ij}=C_{ij}\wedge b.$$

`trim_mass` 用交对并分配证明 $m_j(R)=b$。任一其他可行矩阵的每个格位同时不超过相应容量和所有原列总量，因此不超过 $R_{ij}$。`trim_correct` 得到最大性，也就得到唯一性。空列族的交取 $1$。在最大、最小链上，第一列为 $(0.7,0.1)$、第二列为 $(0.2,0.4)$ 时，公共总量为 $0.4$。第一列缩到 $(0.4,0.1)$，第二列保持原状。

## 表达能力的逆向检验

一行两列已足以测出困难。两格的输出必须相等，任一公共下界都能同时填入两格。最大性就迫使两格均为交。`probe_meet` 不预设格结构。

| 可调用的运算 | 存在通用最大覆盖过程的充要条件 | 机检声明 |
|---|---|---|
| 纯半环多项式 | $a+1=1$ 且 $a^2=a$ 对所有 $a$ 成立 | `pure_iff` |
| 预先固定输入支撑，$1\ne0$ | $a+1=1$，平方不等于自身的元素只能是最小非零元且平方为零 | `support_iff` |

这里的 Lean 接口 `Algebraic` 以任意二变量多项式代入所有输入格位后，输出仍为多项式来检验。`Piecewise` 只要求在非零象限上、各格位零性固定的代入族有多项式代表。这两种外延条件都能被一行两列检验。充分性分别给出可写出的计算式。$d=0$ 时直接用乘法。$d\ne0$ 时，交的非零性只取决于两项是否都非零，并的非零性只取决于至少一项非零。每一步的支撑都可从原始支撑推出，无须测试中间乘积。`semijoin_iff_coverage` 将第二行与单行半连接的 `Face` 存在性双向连接。

## 哪些阈值可以逐个计算

称 $t$ 为素阈值，若 $t\ne0$ 且 $t\preceq a+b$ 总蕴含 $t\preceq a$ 或 $t\preceq b$。令 $C_t$ 为保留容量至少为 $t$ 的边集。`cutTotal` 证明达到阈值的有限并中必有一项达到阈值。于是

$$t\preceq R_{ij}\quad\Longleftrightarrow\quad
t\preceq C_{ij}\ \land\ \forall z\,\exists w,\ t\preceq C_{wz}.$$

`cut_D4` 的右边正是 `Agency.Cells.MaxEdge`，其中行、列分别枚举源联合行动块和目标时刻。`Cuts.reads_iff` 的两行两列检验给出非零阈值的必要性。

在有限权重集上，素阈值能区分所有不等价的结果。若 $x\npreceq y$，取满足 $u\preceq x,\ u\npreceq y$ 的极小元 $t$。若 $t\preceq a+b$ 而两项都不达标，$a\wedge t$ 和 $b\wedge t$ 都严格小于 $t$，只能在 $y$ 以下，但它们的并等于 $t$。这就证明了 `Cuts.separates`、`byCuts`。`indispensable` 把必要性加到任意阈值清单上。如果清单遗漏素阈值 $t$，把所有不超过 $t$ 的已选阈值求并得到 $v$。清单上凡是 $t$ 能通过的测试，$v$ 也都能通过。然而 $t\npreceq v$，否则素性会迫使其中某一项就是 $t$。

有限分配格的不可约元表示、多值模型检验的分层计算已有系统研究，见 [Efficient Multiple-Valued Model-Checking Using Lattice Representations，§3](https://www.cs.utoronto.ca/~sme/papers/2001/CONCUR01.pdf#page=3)。模糊分布的关系提升及其边际条件参见[这项工作，定义 3.1 与定理 3.2](https://basics.sjtu.edu.cn/~yuxin/publications/fuzzy1.pdf#page=3)。上面提出的具体条件是每个目标列都有某个同行动前驱，未指定每一行的边际值。

## 删表和直到义务

固定一个有限候选图。对每个阈值 $a$，先做 `MaxEdge`，再做 [Tableau](Tableau.md) 的整表删除。记 $P_a(x)$ 为存在含 $x$ 的状态集，包含其每个成员的整个时刻，每个成员都有集内后继，并在集内能到达每项通过条件的见证。`Levels.rounds_eq` 证明执行候选点数那么多轮后，留下的点恰满足 $P_a$。`score` 将所有使 $P_a(x)$ 成立的 $a$ 求并。

当 $a$ 降低时，合法边只会增加，见证集可以照用。由 `combine_iff` 得到对每个素阈值的精确判据

$$t\preceq\operatorname{score}(x)\quad\Longleftrightarrow\quad P_t(x).$$

`Levels.trim_live` 证明也可先对每对块作加权覆盖、再切阈值、再删表。`history` 从左式产生一条无限历史，所有边均达到 $t$，每项通过条件在任意时刻以后都会再出现。证明保留了整表和回填条件。单独找到一条无限路不能替代这个判据。

`Grade.grade` 对输入公式为真的候选点求并。`cert` 给出精确的素阈值判据。只给时间相容的边赋非零值时，`nonzero` 证明非零结果蕴含原公式可满足。如果所有相容边统一赋值 $b$、其他边赋零，`uniform_eq` 证明结果在可满足时为 $b$，其余为零。令 $b\ne0$，代入 [有限迹编码](Synthesis.md)，`Grade.synthesis` 得到结果为零当且仅当控制方有必胜策略。

这些结论解释的是给定候选边容量下的可实现等级。公式本身仍使用二值真值，未为否定、义务和直到重新规定多值语义。枚举所有阈值的 `score` 便于复核，并未优化大型输入的耗时。

## 汇总值的可达到性

`Levels.attain` 证明在有限全序上，只要一个点的得分非零，就有同等级的存活见证，且任何成功阈值都不高于这个得分。反过来，若每次都能达到非零汇总值，仅检查下列两点例子就迫使自然序为全序，见 `attainment_iff`。`detects_prime` 还刻画单个非零阈值对这类删表结果总能正确读取的条件。

两点同属一个时刻和联合行动块。两个来源到第一目标的权重都是 $a+b$，到第二目标的权重分别是 $a,b$。所有通过条件恒真。阈值 $a$ 与 $b$ 下两点都存活，汇总至少为 $a+b$。若汇总值本身可达，第二目标须有一条入边达到它，于是 $a\preceq b$ 或 $b\preceq a$。

[Examples.lean](../../src/Examples.lean) 用红、蓝两色的幂集作权重。第一列两格都含两色，第二列一格仅红、一格仅蓝。红和蓝各有见证，同时含两色的单个见证不存在。`contrast` 核查这个反例。实际运行返回 `(true, true, true, false)`。四个位置依次是汇总值等于顶、红可达、蓝可达、顶可达。

```lean
import Examples
open Foundations.Examples
#eval (value == 1, survive red, survive blue, survive 1)
```
