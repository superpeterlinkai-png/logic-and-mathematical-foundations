# 有限扫描带与五棵命题树

[带规则](../../src/Tape.lean) · [逐格约束](../../src/TapeRows.lean) · [命题树](../../src/TapeSyntax.lean) · [编译与正确性](../../src/TapeCompiler.lean) · [大小界](../../src/TapeCost.lean) · [反例](../../src/TapeTests.lean) · [接受树](RowTree.md)

在 `Foundations.TurnOrder.Challenge.Tape` 中固定格字母表 $A$ 和扫描状态集 $P$。两者给出穷尽列表和相等判定。对任一 `M : Rule A P`、输入字 $x$ 和地址位数 $r$，`M.input x r` 实际构造五棵命题树。`M.present x r` 给出 `Presentation` 的全部字段，`M.rows_any x r` 证明
$$
  (M.\mathrm{game}\ x\ r).\mathrm{Accept}\ (M.\mathrm{start}\ x\ r)
  \quad\longleftrightarrow\quad (M.\mathrm{input}\ x\ r).\mathrm{Wins}.
$$
这里的状态是宽度 $W=2^r$ 的格序列。初态在 $j<W$ 处取 $x_j$，缺字时补空白。`M.presentation` 和 `M.rows` 另保留输入能放入带内的调用形式。后续若须滚动输入并在带外读到空白，仍要核对长度。

## 1　局部约束如何固定整行

对中心序列 $s$，令 $p_j$ 是从左端初值起读完前 $j$ 格后的状态，$q_j$ 是从右端初值起反向读过严格位于 $j$ 右侧的格后的状态。全行值 $t=p_W$ 决定是否接受及下一步由哪一方选择。格 $j$ 的新中心是
$$
 M.\mathrm{next}(p_j,l_j,s_j,h_j,q_j,b),\qquad
 b=\begin{cases}u& M.\mathrm{universal}(t),\\d&\text{其余情形。}\end{cases}
$$
$l_j,h_j$ 是邻格副本，越界处取空标记。$d$ 随行写出，$u$ 在本行完成后由环境给出。两个方向的扫描只读取原行。带规则允许多轨存储和有限控制，读头唯一性等额外条件由具体模拟在可达配置上证明。

每格除地址外编码 $(l_j,s_j,h_j,p_j,q_j,t,d)$。格内式检查空标记恰在相应边界、两端的扫描初值，以及最末格
$t=M.\mathrm{pushLeft}(p_{W-1},s_{W-1})$。横向式对 $i=j+1$ 检查邻格副本和
$$
 p_i=M.\mathrm{pushLeft}(p_j,s_j),\quad
 q_j=M.\mathrm{pushRight}(s_i,q_i),\quad
 t_i=t_j,\quad d_i=d_j .
$$
`pre_eq`、`post_eq` 分别沿左右两个方向归纳。`total_eq`、`branch_eq` 用相邻等式的传递性。`recover` 将任一满足这些条件的格序列还原成用其中心序列和首格选择重新写出的格序列。宽度一时首尾条件都作用于同一格。

`legal_iff` 把上述条件与地址正确性合并。`initial_any` 核对首行。`goal` 把某格的接受标记还原成全行值上的接受判定。`move` 只需旧行合法，就得到跨行更新式成立恰好等于新行各中心等于指定后继。新行的辅助数据另由它自己的合法性保证。接受树与策略的等价随后调用 `Alternating.rows`。

## 2　实际生成的树

`table` 按固定格表逐位检查，首个真位选定对应条目，全假时用预定空格。一个条目重复出现、多个真位和全假位串都有确定解释。`read_code`、`get_put` 保证写后读回原值。逐行恢复得到的是解码后的格记录，原始位串可以有多种写法。横向式和更新式各嵌套两次查表。更新式在两种环境位上分别计算新中心并与下格中心比较。

`addr` 用低位在前的 $r$ 个文字检查输入地址，`ones` 用全一检查行末。`word` 顺次为每个输入字母加入地址条件，末端只写一次空白测试。即使 $|x|>W$，当前地址 $j$ 也在第一次回绕前就已命中。`word_eval` 的归纳条件是递归起点 $n\le j<W$。真实的右移读取会受截断影响，见下节。

令 $c$ 为格表长度，$B(c,a)=a+c(a+10)$，$t_0=B(c,6)$，$n=|x|$。`length_bound`、`bound_expansion` 给出
$$
  |M.\mathrm{input}\ x\ r|
  \le M.\mathrm{bound}(0,0)+ n(t_0+20+6r)+(8+6c)r .
$$
长度采用 `Challenge.Input.length` 的定义，包含五棵树、控制位数、环境位数、地址位数和一个常数项。固定机器时 $c$ 为常数。这个表可能很大，所给估计没有声称对可变机器描述长度也为多项式。

生成时间还要考虑索引。生成器只遍历固定表、输入和地址位。输入比较中每个地址至多调用 $r$ 次 `digit`，每次至多 $r$ 次除二，涉及的输入地址不超过 $n$。格位下标小于 $r+c+1$。把固定机器的函数按其有限真值表写出后，这些计算、表查询和树的顺序输出都只需关于 $n+r+1$ 的多项式时间。接受树、宽度为 $2^r$ 的配置、语义上的命题取值及其选择函数均不参与 `input` 的运行。Lean 机检的是树构造、语义与上述长度不等式。这里按位操作换算生成时间仍是数学论证。

## 3　能暴露缺失条件的检验

| 声明 | 见证和后果 |
|---|---|
| `some_wins`、`all_loses` | 一格初值为假，下一行全部写成选定位。存在方能选真，全称方能一直选假。 |
| `fabricated_total` | 将唯一一格的全行值伪造为真，目标式通过，行末校验失败。 |
| `incompatible_choices` | 两格各按自己的分支生成，单格约束全部成立，逐格所得的新行不可能来自任何一个共同分支。 |
| `scroll_overflow` | 一格带上放两字输入“假、真”。读取右邻格得到补入的假，原输入第二字却是真。 |

下列例子可单独运行。固定格字母和扫描状态各一种时，令 $r=0,1,8,80$，得到的输入长度依次是 4343、4396、4767、8583，相应上界为 4579、4641、5075、9539。

```lean
import TapeTests
open Foundations Foundations.TurnOrder.Challenge.Tape
instance : Tableau.Enum Unit := ⟨[()],fun a => by cases a;exact .head _⟩
def tiny : Rule Unit Unit :=
  ⟨(),(),(),fun _ _ => (),fun _ _ => (),fun _ => true,fun _ => false,fun _ _ _ _ _ _ => ()⟩
#eval [0,1,8,80].map fun r => (r,(tiny.input [()] r).length,tiny.bound 1 r)
```
