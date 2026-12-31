# 单字母历史片段的分叉次数

后续证明给出[三处的短公式与斐波那契宽度](FibSplit.md)，并比较[不同历史终会分开](FibExt.md)和[相容路径全部实现](FibFull.md)分别带来的变化。

[三处归约](../../src/ThreeResult.lean) · [下界](../../src/Sharp.lean) · [两处片段](Two.md) · [源机](Alternation.md) · [复杂度证据](Review.md) · [每步离开](Linear.md) · [线性与指数的分界](SampleThreshold.md)

把公式写成以原子、否定、合取、下一步、强直到、历史必然为构造子的树。一处指 `BinaryTree.scopes` 列表中的一个元素。相同内式出现两次算两处，缩写须先展开。$\Diamond$ 以 $\neg\Box\neg$ 展开。$G,F$ 和蕴涵的展开保持下文的计数。固定一位主体，不借用行动、全体行动、义务或额外字母。

## 1　三处公式

令 $M=p\land Xp$，沿用 [OneLetter.rule](../../src/OneLetter.lean) 使每条历史恰在 $12t$ 出现 $M$。把一轮原来的四个字母重新排位。下表给出由策略产生的标准标记，反向不规定多余格子的取值。

| 偏移 | 0,1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 值 | 1,1 | 0 | 第二回复位 | 0 | 原时钟 | 0 | 第一回复位 | 0 | 当前选择 $y$ | $\neg y$ | 0 |

令 $L_f$ 为去掉旧 `Blocks.body` 的无历史算子部分。它要求初始选择为假、时钟正确、遇到第一次停止时拒绝有限迹式 $f$。其四个字母经 $0,3$ 对调后按原有十二格编码译成 $\widehat L_f$。设

$$
\begin{aligned}
C &= G\big(M\to(\neg X^9p\to X^{10}p)\big),\\
B &= G\big((X^3M\lor X^2M)\to\neg\Box X^{12}p\big),\\
U &= G(p\to\Box p),\\
P_f &= (\mathrm{rule}\land C\land\widehat L_f)\land B,\\
D_f &= \Box(U\land P_f).
\end{aligned}
$$

[Three](../../src/Three.lean) 中的 `gate` 用 $\neg X^3M\to X^2M$ 实现析取。$D_f$ 恰有三处，外层以内依次为 $\Box p$、$\Box X^{12}p$。无论 $f$ 多长均保持这个列表。$P_f$ 只有后面一处。`shape_bound`、`node_bound`、`bit_bound` 核对了深度、字母、语法树和规范单主体位串。设 $N$ 是五式输入长度，$P(N)$ 是 [Input.bound](../../src/Challenge.lean)，则 $D_f$ 至多 $13P(N)+400$ 个结点，位长至多 $2+13(13P(N)+400)$。该常数留有余量。

**从模型取策略。** 在 $12t+9$ 读取关系。外层全称覆盖初始类中的每条历史，记忆条件使后面的相关历史始终留在这个类中。在第 3、7、9 格，$U$ 只写了真值为真时的传播。交换两条同类历史，再用关系对称性，就得到双向相同。到第 9 格关系只能变细，先前两格的相等性仍可用。

$B$ 恰在第 9、10 格触发。第一处见证使下一组第 9 格为假。第二处见证使下一组第 10 格为假，由 $C$ 得第 9 格为真。第 10 格的关系包含于第 9 格的关系，故两条见证同时属于第 9 格的可选历史。不能把包含方向反过来，也无需假定两个时刻的等价类相同。`Three.fork_data` 和 `extracted` 恢复 [TraceGame.Tree](../../src/TraceGame.lean) 的全部条件。解码 $L_f$ 时沿用原标记抽样，随后仅对深度零的式子更换关系。

**从策略造模型。** 取全部二进制无限路径。第 $t+1$ 个选择由边 $12t+11$ 给出。该边可独立改取两个值而保持到偏移 10 的前缀。回复的因果性保证 `pack` 标记是节点值，`lab_eq` 给出逐点相等，`pack_fork` 给出两个后继。由 [ThreeComplete](../../src/ThreeComplete.lean) 的 `complete` 和 [ThreeSound](../../src/ThreeSound.lean) 的 `promote` 得

$$
 \mathrm{Sat}_{DTDS}(D_f)
 \ \longleftrightarrow\ \mathrm{Avoid}(f)
 \ \longleftrightarrow\ \mathrm{Sat}_{tree}(P_f).
$$

固定树的 `Sat` 已在外部对所有根路径量化，且标记只依节点而定。若要求把根路径量化也写进公式，则树上写 $\Box P_f$ 有两处。普通解释系统中这两项保证都需要另外处理。上式只针对具体输出，无法推广到所有同形公式。

## 2　能无条件证明的精确最小值

给定满足公式的一条历史 $h$。对每条与 $h$ 初始同类的历史 $g$ 和每个时刻 $n$，要求有 $u\ge n$ 和 $w$，使 $g\sim_n w$ 且 $g\not\sim_u w$。这要求从任何晚的时刻起仍有真正的细分，允许部分步保持原状。`Sharp.Forces` 同时要求公式可满足，以排除空真。

**三处充分。** `Polarity.strict_split` 对每个第 9 格选择一条下一组选择位相反的历史。下一组第 9 格的相等性排除了它仍同类。`Sharp.all_split` 延伸到任意时刻。`Sharp.attained` 取永远失败的有限目标 $e_0\land\neg e_0$，常假回复即可避开，故确有满足模型。

**两处不足。** [TwoSpine](../../src/TwoSpine.lean) 证明至多两处时，可在保持当前公式成立的同时保持主历史 $h$ 每个时刻的等价类。主类外的历史按极性作两种处理之一。可以各自独立，也可以让截至此时归属主类的记录完全相同者同类。历史一旦离开主类，后续时刻就不再细分它所在的类。若主类始终不分，$h$ 自身违反条件。若主类发生细分，取一条离开的历史就违反条件。`Sharp.minimum` 涵盖任意外层布尔及时间结构。[Signs](../../src/Signs.lean) 的 `mixed` 还从持续细分推出严格嵌套处必须兼有正负两种极性。`all_outputs` 对每个有规避策略的三处实例同时给出这两个结论。

**每个截面的精确宽度。** [ThreeWidth](../../src/ThreeWidth.lean) 的 `width_lower` 把长度 $t$ 的任意二进制串实现为前 $t$ 次选择。两条历史在第 $12t+9$ 格仍同类，就必有相同的前 $t$ 位。因此每个可满足的 $D_f$ 在初始类内部到这一格至少有 $2^t$ 个类。`width_upper` 只按已经读过的选择位区分历史，给出一个同时在全部这些截面取到下界的模型。这里计的是等价类，不是路径总数，也没有假定一般模型包含全部无穷路径。

**固定树的计数。** `Polarity.zero_tree` 证明零处时等价于一个线性字。一个方向任选路径，另一方向把同一串标到每一层。线性时序可满足性在 PSPACE 中。结合确定时间层级和本库从双指数时限机器到 $P_f$ 的多项式归约，固定满二叉树标记问题要达到 2-EXPTIME 困难度，所需公式内历史算子的最小值为一。复杂度类比较和通常机器上的生成成本沿用外部理论与书面推导。

## 3　两个会导致误判的反例

* `Sharp.once_only` 用 $\neg\Box X\neg p\land X\Box\neg p$ 强制一次细分。两条历史在时刻零同类，下一刻分离。主历史上 $p$ 假，另一条上真。任何恒定关系均失败。所以两处的一般上界须允许主类逐时缩小。
* `Sharp.many` 与 `no_finite` 用 $\Box(FGp\land G\neg\Box p)$。取自然数历史 $i$，关系恒全，且 $p$ 在 $t>i$ 时成立。每条历史最终恒真，每一刻仍有反例。有限多条历史会有一个共同截止时刻，由记忆条件可知此后再也找不到反例。故恒定关系也可能需要无穷多条历史。[两处的上界](Two.md) 按类型计空间，不能按有限多条历史计空间。

## 4　可复跑的小例

同一矛盾目标上，前三行依次输出旧归约、新归约、固定树写法的历史算子数、深度、字母上界与语法树结点数。其余各行检查上述反例和十结点输入的类型枚举。完整结果见 [runtime.json](../../results/runtime.json)。

```lean
import Sharp
import TwoFinite
open Foundations Foundations.Recall Foundations.TraceGame Foundations.Blocks
open Foundations.BinaryTree Foundations.Encoding
def summary (f : BForm) := ((scopes f).length,depth f,BitSyntax.extent f,nodes f)
#eval summary (Nine.merge (OneLetter.closed (encode Sharp.never)))
#eval summary (Three.full Sharp.never)
#eval summary (Three.path Sharp.never)
#eval summary Sharp.once
#eval summary Sharp.unbounded
#eval (Layers.tables (Layers.parts Sharp.once)).length
```
