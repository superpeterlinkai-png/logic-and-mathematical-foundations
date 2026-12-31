# 局部检验和最大时间边的扫描次数

[LocalCost.lean](../../src/LocalCost.lean) · `Foundations.Tableau.LocalCost` · Lean 4.8.0

`pointList_eq` 证明生成的点列表与 [Tableau.lean](../../src/Tableau.lean) 的 `points` 完全相同，保留次序与重复项。`edgeCheck_iff` 证明给定覆盖所有点的列表时，边判定恰与 `Cells.MaxEdge Coherent` 一致。二者都是可执行的带计数器程序。下面的费用单位是枚举中访问的元素次数与基本谓词调用次数。时间上界还须核算列表构造、原子表示、查找以及记数本身的开销。

## 1　计数方式与量词

`Check` 返回布尔值和自然数。`probe` 调用一个基本谓词记一次。合取、蕴涵、等价取两个计数之和。`every` 与 `anyOf` 完整扫描，包括前面已有反例或见证时剩余的元素。两者每访问一个元素记一次，另计该元素的检查费用。由 `every_le`、`anyOf_le`，长为 $k$ 的列表上每项至多 $b$ 时，总计至多 $k(b+1)$。正确性对任意列表按成员关系陈述。只有另给覆盖证明时，才可把量词扩展到整个类型。无需去重。

记主体、公式列、联合行动列、行、输入行动组合和点的枚举长度依次为 $m,c,g,R,P,L$。在 `Tableau.Bound` 中，$g≤c$，$R=2^{c+m+2g}$，$P=R^m$。`vectorCheck` 比较两个布尔向量，逐项收一次访问、一次对应位比较。`actCheck` 核对许可位和个人行动列，并分别核对两个附加码的承担者及条件等式。若承担者是同一主体，两项仍然都检查。用 $g≤c$ 得 $A=3+6c$。

| 计数声明 | 上界与量词 |
|---|---|
| `domCheck_le` | $D=A+m(A+1)+1$ 覆盖四种情形，联合行动逐主体核对。 |
| `testCheck_le` | $J=1+R(D+3)$。模态列比较源位与全体目标上的条件命题，保留两个方向。 |
| `d2Check_le` | $K=P(2m+R(1+m(A+1)+1)+1)$。输入组先逐主体查表。每个见证行须在表内，且为同一输入组的所有主体保留行动。 |
| `goodCheck_le` | $G=m(3R+1)+K+R(1+c(J+1)+1)$。首项逐主体查许可域，末项逐行、逐列检验。 |
| `pointList_le` | $2^RR(G+2)$。每个表行对调用一次 `goodCheck`，另计一次表查询与一次遍历。 |
| `edgeCheck_le` | $2c+L(2R+L(2R+m(A+1)+2c+1)+1)$。直接相容之外，每个同表目标都须有源联合行动内的一个相容前驱。 |

`measuredSelect_eq` 对带成员证明的过滤逐项验证。构造点时复用已经得到的合格证明。`edgeCheck` 接收一份已经生成的点表，外层目标与内层前驱都读这份全表。使用某轮存活表会丢掉所需的覆盖证明。

## 2　合成预算

若 $N≥2$ 且 $m,c,R,P,2^RR,L≤N$，则 `goodBudget_pow` 给出 $G+2≤N^{13}$，`pointList_pow` 用 $N^{20}$，`edgeCheck_pow` 用 $N^{16}$，`sameCheck_pow` 用 $N^2$，`eqCheck_pow` 用 $N^6$。这些指数为后续合成留有余量。`passCheck_le` 和 `bitCheck_le` 各计一次基本谓词。这里的列表生成上界仅计从已枚举的表行对中过滤出点的工作。类型类实例在调用处构造行列表和组合列表的时间另计。

## 3　反例与实算

单位主体与单原子输入产生 28 个点，生成计数 10944。用首点对自身作边检查得到真，计数 13582。布尔主体的对角表只容许两位许可值相同的行。各自有获许可的行，D2 却无法同时组合一真一假的两个输入，三项检查分别为真、假、假。联合行动例中，真和假两种原子值可以属于同一联合行动。将模态位设真会被拒绝，设假才符合全称量化。

最后一例的源表仅有一行，其下一时点公式要求原子为真。目标表中另有原子为假的一行。直接相容与仅检查前两点均返回真，加入第三点即返回假。此处两份短列表是对覆盖条件的反例测试，不声称其覆盖所有点。

```lean
import LocalCost
open Foundations Foundations.Agency Foundations.Tableau Foundations.Tableau.LocalCost
local instance unitAgents : Enum Unit := ⟨[()], fun u => by cases u; exact .head _⟩

def p : Formula Unit := .atom 0
def d := holders ()
def raw := pointList d p
#eval (raw.1.length,raw.2)
#eval raw.1.head?.map (fun x => edgeCheck raw.1 x x)

def diag : Table (I := Bool) (.atom 0) := fun x => x.1.2 false == x.1.2 true
#eval (permitCheck diag, d2Check (holders false) diag, goodCheck (holders false) diag)

def g : Formula Unit := .modal .grand p
def full : Table g := fun _ => true
def row (b : Bool) : Row g :=
  ((fun j => match j.val with | .modal _ _ => b | _ => true, fun _ => true),
    fun _ => false, fun _ => false)
#eval (testCheck d full (row true) g, testCheck d full (row false) g)

def future : Formula Unit := .next p
def before : Row future :=
  ((fun _ => true, fun _ => true), fun _ => false, fun _ => false)
def after : Row future :=
  ((fun j => match j.val with | .atom _ => false | _ => true, fun _ => true),
    fun _ => false, fun _ => false)
def asPoint (T : Table future) (x : Row future) : Option (Point d future) :=
  if h : (goodCheck d T).1 = true ∧ T x = true then
    some ⟨(T,x), (goodCheck_iff d T).mp h.1, h.2⟩ else none
def checkCoverage : Option (Bool × Bool × Bool) := do
  let src := singleton before
  let tgt : Table future := fun x => x.1.2 ()
  let x ← asPoint src before
  let y ← asPoint tgt before
  let z ← asPoint tgt after
  return ((coherentCheck x y).1, (edgeCheck [x,y] x y).1, (edgeCheck [x,y,z] x y).1)
#eval checkCoverage
```


## 4　把表、行和公式检查拆到键比较

函数相等只保证外延相同。若直接把任意用户给出的函数视为常数时间，时间估计会失效。`Storage` 把 `Enum.assignments` 的每次覆盖写成一项键值对，链首的键优先。重复键保留，空链返回默认值。`tapes_exact` 证明将整份链列表逐条解码，得到原函数列表，连重复次序也一致。`represented` 因而对每个函数给出一条长度等于键枚举长度的表示。生成时使用 `tapes`，不必先计算一个任意函数的所有值。

`fetch_eq` 验证读取结果，`fetch_le` 对长为 $a$ 的链和费用至多 $k$ 的一次键比较给出 $a(k+1)$。`simple_le` 以键相等为一次基本操作，得 $2a$。这适用于 D2 的输入组及行内各向量。逐列比较两个向量时，每次都从两条链中重读相应项。`packedEq_le` 给出 $a(4a+1)$。

`packedRows_eq` 证明四条链组成的行按原序解码。`packedTables_eq` 用整条显式行作为表键，解码后仍是原表枚举。同一行可能由不同的链表示，故 `packedRowEq_iff` 比较解码后的外延，`fetch_rename` 允许键的解码不是单射。以主体、公式列键和布尔值相等为基本操作，`packedRowEq_pow` 给出 $N^7$，`lookupAt_eq` 与 `lookupAt_pow` 对一次完整表访问给出正确性和 $N^9$ 上界。中间结果 `tableAt_le` 只拆至 `rowCheck` 的向量访问，适用单位不同。

`readAt_iff` 在公式列枚举里查找相同公式，再从位链读取，其费用 $H=c(2c+2)≤N^4$。未找到时取假，符合原来的 `readBit`。否定或合取检查最多三次读取，下一步最多两次，直到展开最多四次，直到的通过条件最多两次。`localAt_iff`、`linkAt_iff`、`dischargeAt_iff` 分别把这些程序与 `booleanTest`、`Link`、`Discharge` 对齐。各自的 `_le` 和 `formulaBudget_pow` 统一给出 $4H+1≤N^7$。

## 5　枚举的生成

`Generation.productRun_exact` 对长为 $a,b$ 的两个已给列表返回与 `Enum.cross` 逐项相同的笛卡尔积。外层逐项访问，每项生成 $b$ 个结果，拼接再遍历左侧 $b$ 个元素，总计 $a(1+2b)$。当两长不超过 $N$ 时，`productRun_pow` 给出 $N^4$。这里一次生成指建立有序对、一个闭包或链首，允许共享已有的尾部。

`assignRun_exact` 与 `tapeRun_exact` 分别验证函数枚举和覆盖链枚举。每个键只递归生成一次余下列表，然后与值域表做积。若值域长度为 $b$、键长为 $n$，两者的计数同为

$$
C_b(0)=1,\qquad C_b(n+1)=C_b(n)+1+b(1+2b^n).
$$

`charge_le` 对 $b≥1$ 给出 $C_b(n)≤1+n(1+3b^n)$。若 $n,b^n≤N$，`charge_pow` 给出 $N^6$。行的四个向量分别取 $(n,b)=(c,2),(m,2),(g,2),(g,2)$，表取 $(R,2)$，D2 组合取 $(m,R)$。各项都满足界，因为每个向量的枚举长度至多为行枚举长度，表数至多为表行对数，组合长度正是 $P$。先准备好值域列表是此处的前提。需要重建值域列表时，对每次生成都应再加上该值域的费用。

这些独立程序给出基本谓词和枚举的可执行实现及上界。第 1 节的计数器并未自动把每个原子替换为第 4 节的链操作。要把它读作具体机器时间，还要计算键比较、公式编码、列表生成和存储的实际成本，特别是默认类型类在循环内重建枚举的次数。上述证明没有对 Lean 编译器的共享或优化行为作假设。

沿用第 3 节的定义再执行下列命令。首个表及首行分别给出一次查表、读位和下一步检查，计数依次为 44、4、8。四个键、两个值的函数枚举与显式链枚举计数均为 73。

```lean
open Storage Generation
def trial : Option (Check × Check × Check) := do
  let r ← (packedRows p).head?
  let T ← (tapes (B := Bool) (packedRows p)).head?
  return (lookupAt T r, readAt r.1.1 p, linkAt r.1.1 r.1.1 (.next p))
#eval trial
#eval ((assignRun (B := Bool) [false,true,false,true]).2,
  (tapeRun (B := Bool) (packedRows p)).2)
```

Lean 4.8.0 的警告即错误检查和逐项公理检查覆盖 104 个命名定理。7 个无公理依赖，26 个只依赖 `propext`，12 个依赖 `propext` 与 `Quot.sound`，59 个另用 `Classical.choice`。未引入占位证明。

