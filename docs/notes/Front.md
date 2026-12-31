# 原始位串、子式列与合格点表

[整机定理](../../src/FrontComplete.lean) · [检验与生成的接线](../../src/RetainLink.lean) · [栈指令到纸带转移](Machine.md) · [点表生成程序](../../src/FrontGenerate.lean) · [全表条件](../../src/QueryProgram.lean)

## 1　从原包到判定

固定程序 `Retain.program (Front.points ())`。给定任意位串 $x$，初态只有源带含 $x$，其他带为空。令 $n=|x|$、$T=2^{2^{6n+8}}$。[FrontComplete](../../src/FrontComplete.lean) 的 `Front.decision` 证明存在

$$
t\le 2^{2^{6n+21}}
$$

使这台机器在 $t$ 次纸带转移后停机。答案带当前格为真，当且仅当存在正整数 $m$ 和主体集 $\mathrm{Fin}\,m$ 上的公式 $f$，使 $x=\mathrm{packet}(f)$ 且 $f$ 可满足。停机时答案格还逐值等于 `some (Pipeline.decideBits x).1`。

| 断言 | 实际输入和输出 | 证明 |
|---|---|---|
| `Front.validated` | 任意位串。坏串清成全空，合法原包移到 `.aux none`，其余全空 | [FrontPacket](../../src/FrontPacket.lean) |
| `Front.generates` | 已验明的合法包。在独立输出带写出完整点表，保留原包，恢复工作带 | [FrontGenerate](../../src/FrontGenerate.lean)、[FrontComplete](../../src/FrontComplete.lean) |
| `Front.prepares` | 对任意串满足 `Link.Prepares`，栈语言预算 $T^{5366}$ | [RetainLink](../../src/RetainLink.lean) 的 `generation`、`prepares` |
| `Front.testsAll` | 在原包与每次调用允许的存活表上测试一点，预算 $T^{5366}(c_x+1)$ | [RetainService](../../src/RetainService.lean)、[RetainLink](../../src/RetainLink.lean) |
| `Front.decision` | 代入原先的 [Link.sufficient](../../src/MachineLink.lean) | [FrontComplete](../../src/FrontComplete.lean) |

两个原有实现条件均由具体程序满足。决定坏串的分支只读 `.aux none` 是否为空。每个有效包都有正的主体数和首位一，所以合法但合格点表为空的情形仍进入图判定程序。`Parser.parse`、`Tableau.Good`、`Tableau.points` 用于陈述正确性。原子指令只读栈顶。

## 2　输入检验与前缀扫描

[FrontFields](../../src/FrontFields.lean) 先把模态编号的合法区间写成 $0\le k<2m+2$。编号 $0,1$ 分别是全称和全体主体的模态，$2i+2,2i+3$ 分别对应主体 $i$ 的 `stit` 和 `ought`。`mode_range` 给出区间内每个数对应的构造子。

每个自然数字段从低位起读，数据位 $b$ 前有一个标志一，单个零结束字段。空数据表示零。数据非空时，最后一位必须为一。程序保存最近数据位是否为零，遇到终止标志才决定是否拒绝，因此中间出现零不损害合法性。若标志一后没有数据位，下一次终止检查会发现空白。模态字段另维护一元上界 $q$，初值为 $2m+2$。读到数据位 $b$ 后更新为

$$
q'=\left\lfloor\frac{q+1-b}{2}\right\rfloor,\qquad
u<q'\ \Longleftrightarrow\ 2u+b<q .
$$

`residual_iff` 证明这一步的等价性。读到一时先弹一个计数标记，再每两个标记写一个新标记，末尾单个也写一个。字段结束时剩余高位为零，故模态检查只需看计数器是否非空。原子字段允许任意大的编号，忽略这个计数器的终值。`read_run` 在剩余输入长 $L$ 时给出 $16L+6q+8$ 的栈步骤上界。编号的数值没有进入预算。

[FrontGrammar](../../src/FrontGrammar.lean) 的 `Forest m c xs` 表示剩余串恰由 $c$ 个公式接成。包头通过后先欠一个公式。遇原子减一，遇否定、模态和下一步不变，遇合取和直到增加一。`grammar` 分六种标签，从原来的 `BitSyntax.write` 双向证明这种更新保留应读的内容。标签缺少零终止符或有至少六个连续的一都会失败。扫描停止时，成功要求未报错、欠读数为零、输入为空三项同时成立。

[FrontPacket](../../src/FrontPacket.lean) 将主体数为零、未写完的包头、提早耗尽的公式和完整公式后的多余位统一清空。成功时从反向历史带恢复原包。包括清理在内的检验最多花

$$
(n+1)(34n+33)+6n+14
$$

个栈步骤。这个多项式按同一次循环可能查看整段余串来估计，未要求其紧致。

## 3　按出现次序生成子式表

[FrontPrefix](../../src/FrontPrefix.lean) 另证 `prefix_run`。把任意尾串 $z$ 接在公式 $f$ 的编码后，扫描器恰好停在 $z$ 之前，历史带为 $f$ 的完整逆序编码。这里保留尾串有实际用途。读二元结点的左支时，右支以及更外层的后续位都要留给下次扫描。`Span` 量化任意合法的后续执行，允许在同一个栈循环里分别计算左右支的费用。

[FrontColumnStep](../../src/FrontColumnStep.lean) 每次先读取整棵当前子树，恢复输入并把完整公式键写入反向结果。随后只移去当前结点的标签和自带数字字段。子树仍然在输入上，因而紧接着访问第一个子式。[FrontColumns](../../src/FrontColumns.lean) 的 `ordered` 和 `columns_run` 证明输出精确等于

`Sweep.pack Keys.key (Tableau.parts f)`。

若 $f=p_0\land [\mathrm{grand}]p_0$，生成的列依次为 $f,p_0,[\mathrm{grand}]p_0,p_0$。第二列与第四列保留两次出现。[FrontGrand](../../src/FrontGrand.lean) 用固定七位前缀筛出带 `grand` 的列。主体编号另按 [SourceAgents](../../src/SourceAgents.lean) 的降序枚举。

## 4　从重复键生成行和表

[FrontFlat](../../src/FrontFlat.lean) 与 [SourceWrites](../../src/SourceWrites.lean) 把子程序输出用作下一次调用的实参。`flat_run` 逐项展开打包的源列表，并按原顺序连接每个结果，调用者的寄存器均复原。源表占 $L$ 位，共 $s$ 项，各次子程序至多花 $M$ 步，则总费用至多 $20L+5Ms+13$。`Writes.length` 从每个栈每步至多增一位，给出输出长度不超过运行费用的通用界。

[FrontMasks](../../src/FrontMasks.lean) 由空向量开始。每轮读两次当前向量表，先为全部向量前置假，再为全部向量前置真。以键表的项数作一元时钟，长度为 $s$ 时恰好得到 $2^s$ 个向量。键可重复。`Front.Masks` 在 [FrontValues](../../src/FrontValues.lean) 中证明这些向量对应原来的 `Storage.tapes` 的各项位值。

关键在于键表重复时，直接输出这 $2^s$ 个原始向量会改变语义。以 $[a,b,a]$ 为例，原始 $001$ 对应的覆盖链是 $[(a,0),(b,0),(a,1)]$。读取 $a$ 时首项命中，所以向量应为 $000$。按同一规则，这八个向量最终为

$$
000,\ 000,\ 010,\ 010,\ 101,\ 101,\ 111,\ 111 .
$$

`Masks.zipped_run` 允许同键带不同位，`Masks.normalized` 逐键按首项命中读回，`Masks.all_run` 用 `Storage.tapes_exact` 得到 `Enum.assignments` 的全部值、顺序和重数。表的键是行，行自身也会重复，生成表向量时再次执行这道处理。

[FrontProducts](../../src/FrontProducts.lean) 的两层循环对应 `Enum.cross`。外层项不变时走完整个内层。按这一顺序，[FrontRows](../../src/FrontRows.lean) 分别生成公式列、主体、两组全体模态列的向量，再按既有 `Keys.row` 拼接。`rows_run` 的输出是整张有序行表，`tables_run` 从行表生成所有表向量。

## 5　合格性与点表输出

[FrontGenerate](../../src/FrontGenerate.lean) 每次取一张表 $U$，用 [QueryFilter](../../src/QueryFilter.lean) 筛出 $U(x)=1$ 的行。随后 [QueryProgram](../../src/QueryProgram.lean) 由原包生成公式列、各主体的行动与许可掩码、模态标签及其配对表。[QueryGood](../../src/QueryGood.lean) 在此行集上检验许可、独立选择和局部真值约束。独立选择所用的单主体替换条件，在 [Rectangular](../../src/Rectangular.lean) 中已由有限枚举和各主体关系的传递性证明与原条件等价。

表通过检验时，为每个被选行 $x$ 依次写入行码和整张表的向量，合成一个带结束标志的点。表失败时输出空串。[RetainList](../../src/RetainList.lean) 的 `list_eq` 将这种逐表执行的次序对齐到原有 `DTDS.list`。这一步保留了源表重复的次数，后面的删除轮数按整张列表计。

| 程序 | 以 $T$ 为底的栈步骤上界指数 | 证明 |
|---|---:|---|
| 子式表 | 10 | `columns_run` |
| 整张行表 | 1558 | `rows_run` |
| 从行表生成全部表向量 | 52 | `tables_run` |
| 由原包与表内行检验合格性 | 5308 | `Query.goodAt_run` |
| 从合法包生成合格点表 | 5365 | `Front.generates` |
| 整个前端，以及单点保留测试的附加因子 | 5366 | `Front.prepares`、`Front.testsAll` |

这里的指数是逐层放宽的上界。把最后一行代回原有机器计费，所需幂次不超过 $\max(5366,5366+74)+3=5443\le 2^{13}$。这给出第 1 节的常数 $21=8+13$。

## 6　下界归约的印字程序

[FrontPoly](../../src/FrontPoly.lean) 的 `Poly.Can c f` 先固定一个有限栈程序和一个自然系数多项式，再量化所有实例 $x$。输入是 `c.data x` 上的几条位串，时间按 `c.size x` 计。最终取 `Poly.input`，唯一实参是原串，唯一规模参数是它的长度。中间上下文可增加一元计数的循环索引。取得实参和取得索引都要给出其长度界。

[FrontPolyLoop](../../src/FrontPolyLoop.lean) 的 `Can.desc` 按 $n-1,\ldots,0$ 遍历，`Can.asc` 把每项的输出和总输出各反转一次，因而次序为 $0,\ldots,n-1$，每项内部的位序保持原样。计数为零时均输出空串。每次内层调用沿用外层的规模参数，故 `flat_run` 的次数与单次费用都由输入长度的多项式控制。重复输出一个一元数给出乘法。用常数、输入长度、连接和重复输出，就能逐构造子执行 `Arithmetic` 的固定表达式。

[FrontPolyDigits](../../src/FrontPolyDigits.lean) 的 `At.loc` 复制位串和一元索引，每次一起弹出一位，最后读栈顶。超过串尾返回假。若串长为 $l$、索引为 $i$，用时至多 $6l+6i+13$。对数 $a$，`At.code` 把 $a$ 个标记转成 `BitSyntax.put a []`，用时至多 $32a+11$。这是按一元输入长度计费。取编码的第 $2j+1$ 位恰好得到 $a$ 的第 $j$ 个二进制位，最低位从零起数。这个程序用于下界归约里多项式大小的地址。第 2 节处理任意长二进制原子时仍直接扫描位串。

[PrintResult](../../src/PrintResult.lean) 的 `printable` 把这些程序接成 `Can input (fun x => (G.generate x).1)`。其中 [SourceWord](../../src/SourceWord.lean) 单独处理首格。空输入用一格表示带起始状态的空白，之后还有普通空白的默认分支。每个条件式中剩余各格形成的子式只在末尾出现一次，条件的地址码则写两次。[PrintFold](../../src/PrintFold.lean) 对左嵌套合取先写全部前缀，再写初值和按索引递增排列的各项。右嵌套的 `allFin` 另用 [RetainPrintBits](../../src/RetainPrintBits.lean) 中的降序。

[FrontPolyMachine](../../src/FrontPolyMachine.lean) 把输出暂存，清空原输入，再把结果按原位序写回输入带。若 $q(n)$ 是 `Can` 给出的步数上界，含清空与回写的栈程序用时至多 $K=5q(n)+2n+6$。单带机器至多用

$$
(2(n+K)+2)K+1
$$

次转移。[RetainOutput](../../src/RetainOutput.lean) 的 `Single.print_origin` 还证明首次停机时读写头已回到零，整条带与把结果作为新输入时的初始带逐格相同，末尾全部为空白。[DTDSComplete](../../src/DTDSComplete.lean) 用此结论定义多项式时间多一归约。这里的转移步数与 `Generator.limit` 计的构造子访问次数各有证明，两者使用的多项式可以不同。

## 7　复核

本组 19 个 `Front*.lean` 文件以 Lean 4.8.0 编译，警告视为错误。前端与整机部分有 156 条命名定理，另四个 `FrontPoly*` 模块有 59 条。逐项检查这 215 条定理的内核依赖。7 条无公理依赖，19 条只用 `propext`，13 条只用 `Quot.sound`，14 条使用两者，其余 162 条另用 `Classical.choice`。

### 下界程序的取位与单带输出

以下代码按原始栈指令检查 $0\le a<32$、$0\le j<8$ 的 256 组取位，与 `Nat.testBit` 比较。单带部分逐步执行到第一次出现停机状态，返回实际步数和检验结果。每例检查读写头、输入输出范围及其后的空白。为减少求值时重复构造函数的开销，`fresh` 缓存有限元组，`fresh_eq` 证明单步转移保持原义。

```lean
import FrontPolyMachine
import FrontPolyDigits
import MachineEval
open Foundations Foundations.Tableau Foundations.Machine
open Foundations.Machine.Front Foundations.Machine.Poly
namespace PolyDemo
attribute [local instance] Enum.eqDec
local instance units : Enum Unit := ⟨[()],fun _ => .head _⟩

def go {I : Type} [Enum I] [DecidableEq I] (target : Data I) :
    Nat → Cmd.Code I → List (I × Word) → Bool
  | 0,pc,b => pc.isEmpty && (b == snapshot target)
  | n+1,pc,b =>
    if pc.isEmpty then b == snapshot target else
    let z := Cmd.raw (pc,LocalCost.Storage.decode b)
    go target n z.1 (snapshot z.2)

def verifies {I : Type} [Enum I] [DecidableEq I] (p : Cmd I)
    (d e : Data I) (fuel : Nat) := go e fuel [p] (snapshot d)

def testWord {I : Type} [Enum I] [DecidableEq I] (p : Retain.Test I) (d : Data I)
    (x : Word) (n : Nat) :=
  letI := p.enum
  letI := p.dec
  verifies p.code (Retain.bank d Retain.zero []) (Retain.bank d Retain.zero x) n

def digitTest (n j : Nat) :=
  let a := At.loc false true
  testWord (At.code ()) (fun _ => bars n) (BitSyntax.put n []) (32*n+11) &&
  testWord a (fun i => if i then bars (2*j+1) else BitSyntax.put n [])
    [Nat.testBit n j] (6*(2*n+1)+6*(2*j+1)+13)

def allDigits (n : Nat) := (List.range 8).all (digitTest n)

open LocalCost.Storage
def fresh {I Q : Type} [Enum I] [DecidableEq I]
    (m : Alternation.Program (Single.State I Q) (Single.Symbol I))
    (c : Single.Whole I Q) : Single.Whole I Q :=
  let z := m.step c
  let s := z.state
  let a := z.tape c.head
  let u := (a.1,decode (snapshot a.2))
  ⟨(s.1,s.2.1,decode (snapshot s.2.2.1),decode (snapshot s.2.2.2)),z.head,
    fun j => if c.head=j then u else c.tape j⟩

theorem fresh_eq {I Q : Type} [Enum I] [DecidableEq I]
    (m : Alternation.Program (Single.State I Q) (Single.Symbol I))
    (c : Single.Whole I Q) : fresh m c = m.step c := by
  simp only [fresh,snapshot_eq,Alternation.Program.step,if_pos]

def first {I Q : Type} [Enum I] [DecidableEq I]
    (m : Alternation.Program (Single.State I Q) (Single.Symbol I))
    (c : Single.Whole I Q) (steps : Nat) : Single.Whole I Q × Nat := match steps with
  | 0 => (c,0)
  | n+1 => if (m.answer c.state).isSome then (c,n+1) else first m (fresh m c) n

def outputTest (p : Retain.Test Unit) (x y : Word) : Nat × Bool :=
  letI := p.enum
  letI := p.dec
  let u := Output.program p
  let m := Single.compile u.stack u.entry (.arg ()) (.arg ())
  let s := first m (m.initial x) 20000
  let z := s.1
  (20000-s.2,(m.answer z.state).isSome && z.head == 0 &&
    (List.range (x.length+y.length+1)).all (fun i => decide (z.tape i = (m.initial y).tape i)))

#eval (List.range 32).all allDigits
#eval outputTest (literal Unit [true,false]) [] [true,false]
#eval outputTest (literal Unit []) [false,true,false] []
#eval outputTest (literal Unit [true,true,false]) [false,true,false] [true,true,false]
#eval outputTest (At.code ()) (bars 0) (BitSyntax.put 0 [])
#eval outputTest (At.code ()) (bars 3) (BitSyntax.put 3 [])
#eval outputTest (At.code ()) (bars 7) (BitSyntax.put 7 [])

end PolyDemo
```

取位检查返回真。六个单带样例的结果也都为真，首次停机步数依次为 85、81、241、67、833、2401。

### 固定程序规模

以下求值依次返回生成器工作带枚举长、生成器结点数、保留测试工作带枚举长、保留测试结点数、前端结点数、接线后的保留测试结点数、整机栈程序结点数、整机带数枚举长。

```lean
import FrontComplete
import MachineSize
open Foundations Foundations.Tableau Foundations.Machine

def machineSize (p : Retain.Test Unit) :=
  (p.enum.vals.length,p.code.nodes,(Retain.service p).enum.vals.length,
    (Retain.service p).code.nodes,(Retain.pre p).nodes,(Retain.check p).nodes,
    (Retain.program p).nodes,Bound.size (Link.R (Retain.Bank p)))

#eval machineSize (Front.points ())
```

结果为 $(1338,8994,2056,15021,9122,15021,24227,3403)$。依 [MachineSize](../../src/MachineSize.lean) 的通式，控制枚举长为 $24228(3^{3403}+1)$，全部转移表枚举长为 $24228(3^{3403}+1)3^{3403}$。这些数是按现有枚举得出的规模，未生成整张转移表。

### 直接运行栈命令

下段在运行中缓存各带，逐步调用 `Cmd.raw`，将停机时整组带内容与预期结果比较。`sample` 包括无头、缺位、冗余高零、尾部多位、过长标签、模态越界与正好到上界、重复原子、时序连接词和编号为 $2^{75}$ 的原子。另逐一检查长度零至八的 511 个位串。这些运行只检验选定规模的子程序，整机对任意输入的断言由第 1 节的证明给出。

```lean
import FrontGenerate
import MachineEval
open Foundations Foundations.Tableau Foundations.Machine
open Foundations.Machine.Front
namespace FrontDemo

def go {I : Type} [Enum I] [DecidableEq I] (target : Data I) :
    Nat → Cmd.Code I → List (I × Word) → Bool
  | 0,pc,b => pc.isEmpty && (b == snapshot target)
  | n+1,pc,b =>
    if pc.isEmpty then b == snapshot target else
    let z := Cmd.raw (pc,LocalCost.Storage.decode b)
    go target n z.1 (snapshot z.2)

def verifies {I : Type} [Enum I] [DecidableEq I] (p : Cmd I)
    (d e : Data I) (fuel : Nat) := go e fuel [p] (snapshot d)

def checkedBits (xs : Word) :=
  verifies (validate (I:=Fin 0)) (Link.raw xs) (checked xs) (time xs.length)

def sample : List Word :=
  [[],[false],[true],[true,false],[true,false,false,true],
   [true,false,false,true,false,false],[true,false,false,false,true],
   BitSyntax.unary 1 (BitSyntax.unary 6 [false,false]),
   BitSyntax.unary 1 (BitSyntax.unary 3 (BitSyntax.put 4 [false,false])),
   BitSyntax.unary 1 (BitSyntax.unary 3 (BitSyntax.put 3 [false,false])),
   BitSyntax.packet (m:=2) (.both (.atom 0) (.modal (.ought 1) (.atom 0))),
   BitSyntax.packet (m:=2) (.untilF (.neg (.atom 3)) (.next (.modal .grand (.atom 5)))),
   BitSyntax.packet (m:=1) (.atom (2^75))]

def full (n : Nat) := (Masks.words n).all checkedBits

def testWord {I : Type} [Enum I] [DecidableEq I] (p : Retain.Test I) (d : Data I)
    (x : Word) (n : Nat) :=
  letI := p.enum
  letI := p.dec
  verifies p.code (Retain.bank d Retain.zero []) (Retain.bank d Retain.zero x) n

def shared : Agency.Formula (Fin 2) := .both (.atom 0) (.modal .grand (.atom 0))

def twoCols := Sweep.pack id [[false],[true],[false]]
def binary := [[false,false,false],[false,true,false],[true,false,true],[true,true,true]]
def repeated := binary.bind fun w => [w,w]

#eval (validate (I:=Fin 0)).nodes
#eval sample.map (fun xs => (Parser.parse xs).isSome)
#eval sample.all checkedBits
#eval (List.range 9).all full
#eval testWord (columns false) (fun _ => BitSyntax.packet shared)
  (Sweep.pack Keys.key (parts shared)) 5000
#eval testWord (Masks.all false) (fun _ => twoCols) (Sweep.pack id repeated) 10000

end FrontDemo
```

检验器有 125 个语法结点。13 个定向样例的解析结果依次为九次失败和四次成功。后面四项整组带内容比较均返回真。
