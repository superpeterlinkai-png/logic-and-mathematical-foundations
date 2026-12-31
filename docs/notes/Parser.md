# 从任意位串判定 DTDS 可满足性

[Parser.lean](../../src/Parser.lean) 读取 [BitSyntax.lean](../../src/BitSyntax.lean) 定义的 `packet`。在 `Foundations.Parser` 中，`parse` 返回 `Option Input`。若读到 `some v`，主体数就是 `v.extra + 1`，公式 `v.formula` 的类型为 `Formula (Fin (v.extra+1))`。这使后续程序可用主体 0 初始化 `Tableau.holders`。若读到 `none`，`malformed` 证明判定器直接返回假。格式正确而不可满足的公式同样使判定器返回假，调用者可用 `parse` 区分这两种情形。

## 解析与回写

`roundtrip` 证明每个正主体数的公式经编码、解析后都恢复为原来的主体数和公式。`parse_iff` 给出完整的充要条件

\[
\operatorname{parse}(x)=\operatorname{some}(v)
\quad\Longleftrightarrow\quad
x=\operatorname{packet}(v.\mathrm{formula}).
\]

`invalid` 则刻画所有无法写成这种报文的输入。具体检查各有作用。

- 主体数和构造标签用一元编码，连续的 1 后必须有终止位 0。主体数须为正数，`empty_header` 专门处理零主体。标签只接受 0 至 5。
- 原子编号和模态编号均按低位在先的顺序读取二进制数，每一位前有 1，末尾有终止位 0。零只写成单个 0。`joinBit` 拒绝最高有效位置多写的零，例如 `100` 不能充当零。`nat_sound` 证明成功读取的整个数字段与原编码一致。
- 模态编号 0 和 1 分别表示 `box` 和 `grand`，编号 \(2i+2\) 和 \(2i+3\) 分别表示 `stit i` 和 `ought i`。`unmode` 检验 \(i<m\)。当主体数为 1 时，编号 4 和 5 都越界。
- `body_roundtrip` 保证给公式编码追加任意尾串后，解出的公式与尾串均保持原样。`body_sound` 证明反向等式。二元构造从左支剩余的位串开始读取右支。最外层的 `finish` 只接受空尾串。运行时无需再次写出整份报文。

`body` 的递归深度上限取输入位数。每个构造至少占一位，`BitSyntax.bytes` 已证明子公式出现次数不超过正文长度。因此合法输入总有足够的递归深度。两个子树可分别用同一个递减后的深度上限，读取位置由前一支留下的尾串确定。

## 接受条件和计数

`accepts` 证明对任意位串 \(x\)，\(\operatorname{run}(x).1\) 为真，当且仅当存在 \(m>0\) 及 \(f:\mathrm{Formula}(\mathrm{Fin}\ m)\)，使 \(x=\operatorname{packet}(f)\) 且 \(\mathrm{Tableau.Sat}(f)\)。该结论沿用现有的 `BitSyntax.encoded` 与 [TotalCost.lean](../../src/TotalCost.lean) 中的搜索程序。

令 \(n\) 为输入位数。前端先用 \(n\) 次计数取得长度，再按实际消耗的位计数。单次成功读取所消耗的位数加剩余长度等于原长度，失败读取至多消耗原长度，`follow_linear` 证明串接仍符合这个性质。`front_bound` 因此覆盖任意输入，计数至多 \(2n\)。对全部合法报文，`front_exact` 给出等号。`Meter.seq` 另计一次连接，`bound` 证明

\[
  \operatorname{run}(x).2 \le 2^{2^{6n+8}}.
\]

这里的单位是长度遍历、解析位读取、连接和已有的搜索计数。`unary_size` 证明读到的一元数 \(a\) 消耗 \(a+1\) 位。`nat_capacity` 证明若成功读到的数字段消耗 \(r\) 位，所得整数小于 \(2^{\lfloor r/2\rfloor}\)，即使后续解析失败也保持这个界。任意精度整数运算、内存分配及调用栈管理没有逐步计费。上述不等式是对明确定义的计数器的上界，尚未把它换算为具体图灵机或 Lean 运行时的逐步时间。 [Front](Front.md) 另以完整原包实现相同的合法性判据，已接入[单带机](Complete.md)。

## 可执行回归

下列样例覆盖全部六个公式构造和四种模态，检查含 256 位原子编号的双主体报文。16 个坏输入涵盖缺字、非规范数、越界、缺少子式和多余尾位。最后两项分别检查 0 至 1023 的二进制和一元读写能否保留尾串。

```lean
import Parser
open Foundations Foundations.Agency Foundations.BitSyntax Foundations.Parser
def s0 : Formula (Fin 2) := .atom (2^255+11)
def sample : Formula (Fin 2) :=
  .both (.modal .box (.next (.modal .grand (.neg s0))))
    (.untilF (.modal (.stit 0) s0) (.modal (.ought 1) (.atom 0)))
def valid : Bits := packet sample
def simple : Bits := packet (.atom 0 : Formula (Fin 1))
def bad : List Bits :=
  [[],[true],[false],packet (.atom 0 : Formula (Fin 0)),
    unary 1 (unary 0 [true,false,false]),
    unary 1 (unary 0 [true,true,true,false,false]),
    unary 1 (unary 0 [true]),unary 1 (unary 6 []),
    unary 1 (unary 3 (put 4 (unary 0 (put 0 [])))),
    unary 1 (unary 3 (put 5 (unary 0 (put 0 [])))),
    unary 1 (unary 2 (unary 0 (put 0 []))),
    unary 1 (unary 5 (unary 0 (put 0 []))),
    valid.dropLast,simple++[true],simple++[false],valid++valid]
#eval (parse valid).map (fun v => (v.extra+1,packet v.formula == valid))
#eval (valid.length,(front valid).2)
#eval (bad.length,bad.all (fun xs => (parse xs).isNone && (front xs).2 ≤ 2*xs.length))
#eval run (simple++[false])
#eval (List.range 1024).all (fun k => (takeNat (put k [true,false])).out == some (k,[true,false]))
#eval (List.range 1024).all (fun k => (takeUnary (unary k [false,true])).out == some (k,[false,true]))
```
