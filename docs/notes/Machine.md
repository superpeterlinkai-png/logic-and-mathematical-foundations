# DTDS 上界的确定型多带机证明

[无条件整机定理](../../src/FrontComplete.lean) · [固定时限与输入语言](../../src/FullDecision.lean) · [单带模拟](../../src/RetainReduction.lean) · [前端](Front.md) · [逐点保留](Retain.md) · [抽象计数](Preparation.md)

## 1　从什么输入开始，已经证明到哪一步

任取原始位串 $x$，记 $n=|x|$，$T=2^{2^{6n+8}}$。初态只有源带上写着 $x$。其余纸带全空。固定程序 `Retain.program (Front.points ())` 通过 `Front.decision` 得到对所有输入统一的停机界

$$
2^{2^{6n+21}}.
$$

[Full.decides](../../src/FullDecision.lean) 把停机存在量词换成固定时限读取。到该时限时机器已停，答案格等于 `some (Pipeline.decideBits x).1`。它为真恰好当输入规范编码了一个非空有限主体集上的可满足公式。坏串和合法不可满足串都停机给出假。`Full.composed` 把同一台机器接在下界生成器的输出端。右无限单带机的对应结果见 [Single.decides](../../src/RetainUpper.lean)，步数上界为 $2^{2^{6n+22}}$。

| 实现条件 | 给定数据与要求 | 当前证据 |
|---|---|---|
| `Prepares pre a` | 在 $T^a$ 个栈步骤内，坏串清空，合法串保留原包并写出原序的完整合格点列表。 | [Front.prepares](../../src/FrontComplete.lean) 取 $a=5366$。原串检验、枚举和筛选见 [Front](Front.md)。[Query.goodAt_run](../../src/QueryProgram.lean) 从原包和活行表检验许可、主体独立性、局部真值。 |
| `TestsAll p r` | 对任一合法输入和编码位长不超过源表的任一存活列表，读当前点，输出保留位，恢复其余带。至多 $T^r(c_x+1)$ 个栈步骤，$c_x$ 为原计数。 | [Front.testsAll](../../src/FrontComplete.lean) 取 $r=5366$。检验程序从原包重建点表和语法字段，结合输入存活表计算各项可达性。实现见 [Retain](Retain.md)。 |

从 `Link.sufficient` 代入两个已证程序，取 $j=13$，满足 $\max(a,r+74)+3\le 2^j$。这是保守时限。转移函数只读取带头符号和有限控制，不把 `Parser.parse`、`points` 或 `Graph.works` 当一条指令。单带模拟使用同一个栈程序，先右扫再左扫，包含答案读取，因而可直接对接下界使用的 `Alternation.DoubleTime`。原先的两个实现条件在 [FrontComplete](../../src/FrontComplete.lean) 已经全部消去。

### 单点程序的预算为何要包括原始包

结构界 $N=$ `TotalCost.cap f` 只看子式结点数和主体数。固定语法树形状，令一枚原子编号为 $2^k$，其二进制所需位数仍随 $k$ 增长。若实现从原始包读取列的含义，任何只由 $N$ 控制的固定扫描预算都不足以支持任意长的这类包。点码本身只叙述各列的值。不同公式在相同位置上可以有相同的码。反审后，`DTDS.time` 对任意 $T\ge N$ 成立，`Retains` 取 `Keys.limit`，`Link.dispatch` 用解析往返等式认回原包长度。$N$ 只用于结构量及相应访问，$T$ 同时覆盖结构与原始位串。这个修改保留了最后的双指数界。

[MachinePrefix.lean](../../src/MachinePrefix.lean) 把问题做成了全称反例。取 $a=p_{2^k}$，比较 $a\land\neg a$ 和 $a\land Xa$。两个语法树都是四结点。按原有枚举保留重复原子列，两个合格点的行码同为 `00101`，整张单行表的向量也逐位相同。令存活表只有该点。前者可自环，后者的下一步位要求原子为真，当前原子位却是假，无法在这张表内继续。两式根位都假。差异出现在根检验之前的 `retain`，因此单测最后的布尔答案会漏掉它。

令 $c=2^{2^{27}}$，它是这组输入相同的结构界。对任何只看 $c$ 的附加因子 $B$，取 $k=B(c)(c^{54}+1)$。原始包有至少 $k+1$ 位共同前缀，其他可见数据没有差别。在 $k$ 步内，两次执行所得栈顶不可区分，保留测试却须给出相反答案。`Prefix.impossible` 证明这种预算下的统一程序不存在。`cap_power_impossible` 专门否定旧的 $c^r$ 版本。本反例适用给定点码、给定初态及全称调用契约，换编码或预存额外信息须重新分析。

单点程序保留调用者的其余寄存器，从原包在独立工作带重建点表。输入的存活表限定存活关系。各点码等长，编码总长不增就保证点数不增。含重复的列和行按 `Enum.assignments` 的首次覆盖规则求值，再按原枚举写出向量。独立性按 [Rectangular.good](../../src/Rectangular.lean) 改写为单主体替换，位选择的正确性见 [MaskLaw](../../src/MaskLaw.lean)。

## 2　逐步模拟与固定控制

[Machine](../../src/Machine.lean) 用相对读头坐标 $\mathbb Z$ 表示双向无穷纸带。字母只有空白、零和一。一次转移同时查看各带的当前格及控制状态，每带写一个符号后独立左移、停留或右移一格。停机控制吸收后续步骤，便于表述「在给定预算内已停机」。运行中没有用自然数寄存器保存整个列表或原程序计数。

栈顶在当前格，栈内容向右延伸。弹出时擦除当前格并右移，压入时先左移再写入，保留时原地不动。空栈弹出后仍全空。`two_moves` 按所有整数坐标验证结果。`Stacks.simulation` 将任意 $k$ 步同步栈程序转成 $2k$ 步纸带运行。

[MachineCmd](../../src/MachineCmd.lean) 只允许读栈顶的并行操作、顺序、分支和循环。顺序分派计一步，分支判断计一步，循环每次检查包括最后一次退出检查均计一步。`Cmd.closed` 证明一条指令执行后，余下程序属于预先枚举的有限位置或已经退出。循环体结束回到同一检查位置。`Cmd.bounded` 将实际的 `Within` 证明变成机器运行等式。

[MachineSize](../../src/MachineSize.lean) 给出控制与转移表大小。若纸带索引枚举长 $b$、程序语法树有 $s$ 个结点，控制枚举长为 $(s+1)(3^b+1)$，全部状态与读头组合的转移表长为 $(s+1)(3^b+1)3^b$。枚举容许重复，故这些也是不同项目数的上界。`tabulated` 逐项证明转移在表内。表可以随程序固定一次。索引类型和程序固定以后，公式、主体数和表长均不改变控制。查表程序有 6 条带和 17 个结点，筛行程序有 14 条带和 44 个结点。从点表开始的程序有 $|I|+9$ 条带，结点数为 $\operatorname{nodes}(p)+81$，其中 $|I|$ 仍按枚举长度计。前端同样只使用这些带。

## 3　已实现的查表和筛行

[MachineFetch](../../src/MachineFetch.lean) 把键的每一位 $b$ 写成 $1b$，键尾写零，再写一位值。空白终止整条链。查询带直接存键。读每个条目时逐位比较，把已读查询前缀移到临时带。查询先结束或链键先结束，都判为长度不等。只有第一次完整匹配才能设定答案，后续条目继续读完。最后重建整条输入链，查询也保持原样。未命中时取假。

若整条输入链占 $L$ 位，`Fetch.simulation` 给出上界 $16L+10$ 次纸带转移。键长不另加一项，因为每次只从查询带弹出至多该条链键的位数，遇到键尾看一次查询带是否空。恢复时也只搬回已经弹出的部分。这个界从两条输入带已经写好开始计。

[MachineKeys](../../src/MachineKeys.lean) 把上面的结果分别接到 [Storage.lookupAt 与 readAt](../../src/LocalCost.lean)。行按枚举次序把四个向量写成位串，长度为 $w$，不同的覆盖链只要解码后相等便使用同一行键。公式直接用 `BitSyntax.write p []`。若同一子公式重复出现，所有副本都能按公式本身查找。缺席的公式返回假。`table_time` 给出每次查表至多 $N^9$ 步，`read_time` 给出读公式位至多 $T^9$ 步。`lookup_total` 和 `read_total` 把各自的单次界乘以原程序整次计数，所得至多 $2^{2^{6n+12}}$。这项乘法只估计该类已编码查询的费用。生成键、写出链和调用次数的证明仍须落实到调用程序。

[MachineWiring](../../src/MachineWiring.lean) 证明重新分配带号保持执行步数并保留未使用的带。`lookup_test` 把同一查表机接入筛选循环。[MachineRows](../../src/MachineRows.lean) 的 `Rows.simulation` 因而无需任何外部测试程序。给一条已编码的表链及完整行流，逐行查表，把所有值为真的行按原序写出，恢复行流和表链并清空工作带。时间至多 $N^{16}$。`Rows.valid` 说明 `validPair` 还须该表通过 `goodCheck`，这里没有省去许可、D2 组合和局部真值的全表条件。

## 4　筛选、逆向可达和整表删除

[MachineSweep](../../src/MachineSweep.lean) 在列表中仍用 $1b$ 表示各位，以零结束一项。原序、重复项和空键都保留。初始化扫描同时复制原列表并按项数建立一元轮数。读取每项时先反向暂存，再恢复成正向查询。若测试通过，向反向结果带逐位写出该项。整轮后复原源带，擦除旧存活表，将反向结果恢复为正序。设源表和旧存活表的位长分别是 $L,M$，每项测试用时至多 $F(c_x+1)$，则 `sieve_run` 在栈语言中的界是

$$
15L+2M+F\cdot (\mathrm{Meter.keep}\ f\ xs).2+7.
$$

[MachineStable](../../src/MachineStable.lean) 用 `packed_keep` 得 $M\le L$，以 $K=17L+F+10$ 支付整轮筛选和时钟。第 $j$ 轮输出直接交给下一轮。对 `Graph.survivors`，初始化、全部轮次及最后一次检查合计至多 $2K\cdot (g.\mathrm{survivors}\ |xs|).2$ 次纸带转移。若 $K\le N^d$，则 `budget` 给出 $N^{d+59}$。

[MachineFlood](../../src/MachineFlood.lean) 用同一个 `segment` 定理验证 `Graph.flood`。初始通过集按整份点表筛出，可以包含已删除点。后续扩张要求边在存活表诱导的关系中，保留已经达到的点。固定存活表和一项通过条件后，若分别给出初始通过测试和单点扩张测试，`flood_tm` 得到的最终列表逐项等于 `g.flood v j` 的输出。当 $K\le N^d$、$|v|\le N$ 且满足原图的 `Budget`，`flood_time` 给出 $N^{d+40}$。

[MachineFinish](../../src/MachineFinish.lean) 清空原点流，搬回最后存活表，再按根测试筛选，读结果是否为空。[MachineDTDS](../../src/MachineDTDS.lean) 以行码接表向量表示点，证明此码单射。原式恰是第一列，因此根测试只需把查询首位压入答案带。源点表位数不超过 $N^5$。若逐点保留测试的因子 $F=T^r$，从已备点表到答案至多 $T^{r+74}$ 步。再计前端与坏串分支，得到第 1 节的 `Link.sufficient`。

## 5　复核

复核范围包括原栈编译与本次新增的解析、候选、局部查询、逐点保留、整机合成及单带模拟。全库逐项检查记录在 [定理清单](../../results/theorems.csv)。

[MachineEval](../../src/MachineEval.lean) 在 Lean 求值时将固定带数的栈内容保存为显式列表，避免纸带函数重复求值。`evaluate_eq` 证明求值 $k$ 步和已编译机的 $2k$ 步具有相同的控制和全部纸带内容。下面十个样例已经运行。前五例分别检验首个重键优先、长键与短键、空键不匹配、空链和空键命中，答案依次为假、真、假、假、真。中间三例用常值测试检验全保留、全删除及空表，答案依次为真、假、假。最后两例从单主体单原子的全部四行出发，枚举中首表留下零行，末表留下四行。

```lean
import MachineEval
import MachineFlood
open Foundations Foundations.Machine

def sample (xs : List (Word × Bool)) (q : Word) :=
  let w := Fetch.encode id xs
  let p := Fetch.lookup
  let z := evaluate p.stack (8*w.length+5) (p.entry,Fetch.start w q)
  (p.machine.halt z.1,z.2 .ans 0,z.2 .query 0,z.2 .table 0,z.2 .tmp 0,z.2 .back 0)

#eval sample [([true],false),([true],true)] [true]
#eval sample [([false,true],false),([false],true)] [false]
#eval sample [([],true)] [false]
#eval sample [] []
#eval sample [([],true)] []

def demo (w : List Word) (b : Bool) :=
  let k : Cmd (Sweep.Reg Bool) := .act fun _ i => match i with
    | .ans => .push b
    | _ => .keep
  let p := Sweep.solve k DTDS.root
  let z := evaluate p.stack 1500 (p.entry,Sweep.loaded (fun _ => []) id w [] 0)
  (p.machine.halt z.1,z.2 .ans 0,z.2 .clock 0)
#eval demo [[true],[false]] true
#eval demo [[true],[false]] false
#eval demo [] true

open Foundations.Tableau Foundations.Agency Foundations.Tableau.LocalCost.Storage
def atomTest : Formula (Fin 1) := .atom 0

def actualTable (t : PackedTable atomTest) :=
  let p := Rows.program
  let z := evaluate p.stack (Rows.bound t) (p.entry,Rows.initial t)
  (p.machine.halt z.1,(Rows.selected t).1.length,z.2 .old 0,z.2 .src 0,z.2 .hist 0)

#eval (tapes (packedRows atomTest)).head?.map actualTable
#eval (tapes (packedRows atomTest)).reverse.head?.map actualTable
```

