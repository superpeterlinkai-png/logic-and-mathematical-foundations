# 从任意位串到两处历史必然的 EXPSPACE 完全性

[总定理](../../src/ExpSpace.lean) · [语言与归约](Column.md) · [带格与端点](Cell.md) · [语义论证](Two.md) · [先例与差别](PriorArtAudit.md)

### 结论与读法

固定一个非空有限主体集。在 DTDS 解释系统上，只用布尔运算、下一时刻、非严格强直到和历史必然的公式中，**即使只准一个字母，历史必然在展开后的整棵树中也只准出现两处，可满足性仍是 EXPSPACE 完全的**。恰两处和至多两处各自成立。下界甚至可以固定公式的外形。上界可以扩大到历史算子出现任意多次、严格内层各处极性相同的公式。此处主体的行动与义务算子不进入公式。含有这些算子的完整语言见 [DTDS 的时间界](Complete.md)。

以下声明属于 `Foundations.Machine.Bounded`。输入为任意位串。非规范包、违反该行限制的包都拒绝。包内先给主体数，原子下标用原有的自定界编码。左列语言和解释系统可满足性的双向刻画均已单独证明。

| 语言 | 范围 | 语义等价与完整机器定理 |
|---|---|---|
| `safety` | 一个主体，字母 $p_0$，六个可变局部子式 | [safety_iff、safety_complete](../../src/ColumnExactShape.lean) |
| `exactlyTwo` | 一个主体，$p_0$，恰好两处 | [exactlyTwo_iff、exactlyTwo_complete](../../src/ColumnExact.lean) |
| `language` | 一个主体，$p_0$，至多两处 | [language_iff](../../src/ColumnResult.lean)、[end_to_end](../../src/ExpSpace.lean) |
| `History.language` | 任意正主体数、任意原子下标、至多两处 | [History.language_iff](../../src/CellHistoryParse.lean)、[History.complete](../../src/ExpSpace.lean) |
| `Signed.language` | 任意正主体数、任意原子下标、严格内层同极性 | [Signed.language_iff、Signed.complete](../../src/SignResult.lean) |

[CellFixed.lean](../../src/CellFixed.lean) 的 `History.fixed_variants m` 还证明以上五种限制在任意固定的 $m+1$ 位主体下各自完全。这里分别证明了统一输入问题与每个固定值的问题。把主体数变为零会失去由主体条件推出记忆性的根据，[反模型](../../src/CellHistoryChecks.lean) 给出了可满足性发生变化的公式。

严格内层全负的子类本身也已证明 EXPSPACE 完全。它与两处式拥有完全相同的适用框架，见[固定框架的检验](FixedFrame.md)。即使要求所有相容路径均得到实现，两种同极性的并集仍为 EXPSPACE 完全，见 [Signed.complete_paths](../../src/FrameClosure.lean)。

### 最窄和最宽的两个端点

最窄一行的公式为

$$
\Box\bigl(((x\land(y\land Gz))\land(a\land Gb))\land G(t\to\neg\Box p_0)\bigr).
$$

$x,y,z,a,b,t$ 各自由 $p_0,\neg,\land,X$ 生成。局部向前看的长度随输入变化。三个 $G$ 都包含当前时刻。令 $L$ 为任一确定性指数空间语言。[joint_reduction](../../src/ExpSpace.lean) 给一台依赖于 $L$ 的固定单带印字机，对每串 $x$ 在多项式时间内输出同一份包 $g(x)$。该包具有上述形状，五个判定器在 $g(x)$ 上的答案都等于 $L(x)$。证明同时覆盖否实例。归约机的实际首次停机时间受多项式约束，输出长度也有单独的多项式界。语义编码来自[按列表示](TwoColumn.md)，印字步骤见 [ColumnPrint.lean](../../src/ColumnPrint.lean)。

最宽一行从根以正极性出发，每遇否定翻转。只统计已有历史算子祖先的那些历史算子。例如 $\Box\Box\Box p$ 合格，$\Box(\Box p\land\neg\Box p)$ 不合格。后一例还说明同一子式的两次出现不能共用一个不带上下文的符号记录。

[SignSpec.lean](../../src/SignSpec.lean) 给每个子式四个检查位置，记录是否已进入历史算子的辖域及当前极性。对固定目标符号 $b$，局部规则只要求从已标记位置传到必需的孩子，碰到严格内层的历史算子时核对符号。根必须被标记。沿语法树归纳得出标记的可靠性，按递归语义反向填写标记得出完备性。[SignMachine.lean](../../src/SignMachine.lean) 用四行的有限枚举实现证书搜索。[SignResult.lean](../../src/SignResult.lean) 证明其与直接语法扫描相符。满足性部分据 [Bridge.solve_signed](../../src/BridgeSearch.lean) 的等价定理完成。

这给出一个可复用的结论。只要 `keep` 在本库的指数空间程序语言中可检验，并保留每个单主体安全模板包，`keep ∧ Signed.language` 仍为 EXPSPACE 完全。证明见 `Signed.interval`。上界合并两个程序，下界直接沿用同一台印字机。

### 机器证明的依赖关系

1. [ExpBasic](../../src/ExpBasic.lean)、[ExpLoop](../../src/ExpLoop.lean)、[ExpBit](../../src/ExpBit.lean)、[ExpPair](../../src/ExpPair.lean)、[ExpMap](../../src/ExpMap.lean)、[ExpTests](../../src/ExpTests.lean) 证明程序的组合、带界循环、配对、布尔测试和有限量化保持指数空间。`K n a b` 的程序先于所有输入量化。数学上的下标和合法性证明没有额外输入轨。
2. [ExpFamily](../../src/ExpFamily.lean) 产生行、列和顶点位宽。[FieldRead](../../src/FieldRead.lean) 与 [FieldVertex](../../src/FieldVertex.lean) 说明如何从位串读取活跃行、欠项与根，覆盖默认解码和重复编码。[ExpSem](../../src/ExpSem.lean) 检验同层条件、步进关系与每个目标行都有前驱的要求。
3. [ExpPlan](../../src/ExpPlan.lean) 与 [ExpState](../../src/ExpState.lean) 在带参数的子程序中保留原始输入。[ExpEdges](../../src/ExpEdges.lean) 检查根、前驱、后继、欠项包含与递延义务。[ExpGraph](../../src/ExpGraph.lean) 将所有编号交给同一套测试。[ExpSolve](../../src/ExpSolve.lean) 先建没有出口的静态搜索，再让主搜索调用它。`Tests.correct` 在这里仅用于识别返回值。空间界由各个程序和真实执行轨迹合成。
4. [CellGraph](../../src/CellGraph.lean) 到 [CellClass](../../src/CellClass.lean) 给出固定机的首次停机与全过程界。`uniform_space` 直接陈述量词。对某台有限控制、有限字母表机器和某个固定多项式 $p$，任意长度 $n$ 的输入及其首答之前的每一步都满足 $n\le 2^{p(n)}$、机头位置 $<2^{p(n)}$，位置从零起计。[clean_variants](../../src/ExpSpace.lean) 还同时保证五种语言各有机器会读到输入末端空白，界外永远空白，首次停机回到原点，保留输入、只写一位答案并清空临时轨。详见 [CellWitness](../../src/CellWitness.lean)。
5. [CellChecks](../../src/CellChecks.lean) 展示仅查始末端点会漏掉暂时的高峰。[CellDepth](../../src/CellDepth.lean) 给出少一层可达性递归就会失败的图族。表的真实存储与栈的中间峰值都要计入。早先的 $2^{4m+16}$ 是特定工作帧模型的数值，不能直接当作单带机的带格常数。

本库使用明确给出的确定性单带模型与多项式时间多一归约。此处机检到该模型为止。不同教材所用多带、只读输入等模型间的一般不变性遵循通常的模拟论证。无界输入的结论来自 Lean 证明，未将存在量化中的机器另行提取为面向大型实例的求解器。EXPSPACE 与 2-EXPTIME 能否严格分离也不由这些定理判定。

## 小例

下面四列依次为单字母至多两处、多字母至多两处、极性扫描、六参数模板。极性扫描只检查符号，完整判定还检查纯历史语法。第一个和第三个例子对比嵌套次数，第二个检验同一子式的重复出现。末两式的双重否定保留可满足性且改变模板资格。

输出中，第三项为 `(false, false, true, false)`，第四项为 `(false, false, false, false)`。非法包组四项均拒绝。模板和双重否定模板的最后一列依次为真、假。

```lean
import ExpSpace
open Foundations Foundations.Machine Foundations.Machine.Bounded
open Recall Recall.BForm BitSyntax Encoding
private def p := atom 0
private def words (f : BForm) := packet (embed (Fin 1) f)
private def sample (f : BForm) :=
  (decide (Bounded.Packet (words f)), decide (History.Packet (words f)),
   Signed.filterWord (words f), Safety.check f)
#eval sample (box (box p))
#eval sample (conj (box p) (conj (box p) (box p)))
#eval sample (box (box (box p)))
#eval sample (box (conj (box p) (neg (box p))))
#eval sample (box (atom 37))
#eval ([[],[true],[false,true],words p ++ [false]] : List (List Bool)).map History.pureCheck
private def tiny : BForm := Two.Grid.query
  (conj (conj p (conj p (Blocks.always p))) (conj p (Blocks.always p))) p
#eval sample tiny
#eval sample (neg (neg tiny))
#eval (History.pureCheck (packet (embed (Fin 5) (atom 37))),
       decide (History.Packet (packet (embed (Fin 5) (atom 37)))))
```
