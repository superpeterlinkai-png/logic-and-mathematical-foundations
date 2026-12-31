# DTDS 判定的逐步计数与输入编码

[点和边](LocalCost.md) · [计数器](../../src/Meter.lean) · [搜索](../../src/SearchCost.lean) · [组合上界](../../src/TotalCost.lean) · [初始枚举](../../src/Preparation.lean) · [二进制](../../src/BitSyntax.lean) · [上下界的同一输入](../../src/Review.lean)

## 1　把正确性和开销放在同一次运行上

给定至少一个主体，用 `Fin m` 表示全部主体，用 `i : Fin m` 选第一位。`Preparation.search (holders i) f` 的输出为布尔值及自然数。记输入串 `BitSyntax.packet f` 的位数为 $n$。`Preparation.by_bits` 证明

$$
\bigl(\mathrm{result}=\mathrm{true}\ \longleftrightarrow\ \operatorname{Sat}(f)\bigr)
\quad\land\quad
\mathrm{cost}\le 2^{2^{6n+7}} .
$$

这里的 `Sat` 是 [Tableau](Tableau.md) 中解释系统某条历史某个时刻满足公式。程序从已解析的公式开始。计数覆盖行的四组向量、表、表行对的生成，候选筛选，最大时间边，直到条件的逆向可达检查和整表删除。每条候选边可反复计算，不假定缓存。下面说明计数单位与实际比特运算的关系。

对下界，[Review.simultaneous](../../src/Review.lean) 把[指数行宽博弈](Challenge.md)的同一输入接到上述带计数的程序。制胜当且仅当目标不可满足，也当且仅当程序返回假。目标的历史模态深度恰为二，两个单主体系统可证对应否定式都恰好表示制胜。令源长度参数为 $s$，`Input.bound s` 是目标结点数的一个三次多项式上界。`target_bits` 证明单主体实际目标位串长至多 $2+\mathrm{bound}(s)(2(s+3)+11)$。该界计入控制位、回应位和地址位数，适用于显式列出这些位的编码。它是长度界，递归生成所需时间另见[下界说明](Challenge.md)。

## 2　哪些循环可能使时间失控

`Meter.seq` 顺序调用并将两次计数相加再加一。`both`、`either` 计入两个操作数的全部开销。扫描每次访问都计入谓词开销。`repeatN` 把上一轮的输出表交给下一轮，`repeat_le` 对带有长度不变量的任意这类迭代证明统一成本界。不会把一轮解释为一个函数，等每次被查询时再从头递归计算。

`SearchCost.Graph` 接收实际列表及带计数的相等、同表、时间边、通过条件和根测试。`flood_iff` 证明逆向搜索给出诱导关系上的有限可达性。初始通过集可含已删除点，因为扩张一步要求边的两端都仍在表中，删表时还独立要求当前点存活。`survivors_iff` 对每轮证明恰与 `Stage` 相同。`live_iff` 直接刻画存在包含目标的稳定整表集合。`TotalCost.represents` 将这些抽象参数逐一替换成实际 DTDS 测试，`correct` 才调用 `Tableau.sound/complete`。

令 $s$ 为公式树结点数，$c$ 为列数，$g$ 为联合列数，$m$ 为主体数。写
$w=c+m+2g$，$R=2^w$，$P=R^m$，$B=2^R R$。$B$ 把未筛选的表行对也计入。取 $x=3s+m$ 及 $N=2^{2^{2x+1}}$。`TotalCost.profile_count` 以 $wm\le x^2\le 2^{2x}$ 控制 $P$，`table_pairs` 以 $R\le 2^x$ 和 $R\le 2^R$ 控制 $B$。故 $c,m,R,P,B$ 以及实际点数和通过条件数都不超过 $N$。重复枚举不会破坏证明，输入中的主体枚举长度也必须照算。

| 计费程序 | 费用上界 | 证明 |
|---|---:|---|
| 向量、行、表行对 | $N^6,N^{14},N^{16}$ | `cost_masks`、`cost_rows`、`cost_pairs` |
| 对表行对筛选，含 D2 组合逐项扫描、许可和局部真值 | $N^{20}$ | `LocalCost.pointList_pow` |
| 最大相容边的全称检查及回填 | $N^{16}$ | `edgeCheck_pow` |
| 存活关系上的一步、一次扩张、全部逆向扩张 | $N^{23},N^{33},N^{37}$ | `within_bound`、`extend_bound`、`flood_bound` |
| 全部通过条件、一轮删除、全部轮次 | $N^{44},N^{54},N^{58}$ | `works_bound`、`delete_bound`、`survivors_bound` |
| 最终搜索、连同筛选、再连同初始枚举 | $N^{60},N^{62},N^{64}$ | `run_bound`、`polynomial`、`cost_search` |

指数只是易复核的宽松常数。`absorb` 证明 $k\le 2^j$ 时 $(2^{2^a})^k\le 2^{2^{a+j}}$。取 $k=64,j=6$ 并用 $s+m\le n$ 就得到第一节的界。生成程序 `makePairs` 的第一分量逐项等于原枚举。`search_eq` 证明新旧带计数搜索的答案相同，额外开销恰是生成该列表和一次顺序组合。

## 3　编码与计算模型

`packet` 先写一元主体数，再以前缀次序写公式树。六个构造子的标记取一元 $0$ 至 $5$。原子号和模态参数由 `put` 写低位在前的二进制，每位前加继续标志，最后加结束标志。主体号对个人行动和义务分别编为 $2i+2,2i+3$，历史必然和联合行动取 $0,1$。`put_eq`、`unique` 允许任意后缀，证明前缀与剩余串都能唯一恢复。`put_log` 给出 $a<2^k$ 时至多 $2k+1$ 位。`bytes` 同时给出公式树长下界和已知最大原子号时的写出上界。`names` 证明归约没有偷偷引入极大的原子编号。若允许单个压缩整数指定整个未列出的主体集合，需要另做分析。

**已经逐项计费的部分。** 组合搜索按抽象扫描和原子测试计。初始生成包含每次赋值覆盖、构造积以及复制左表项的成本。内部扫描使用预备好的行和 D2 组合列表。D2 组合的遍历已计，列表构造由 `Generation.assignRun_exact` 单独验证。存储替换也分开核验。`Storage.lookupAt_pow` 把一次表访问拆到键比较，至多 $N^9$。`Storage.formulaBudget_pow` 把联结、直到通过条件等拆到公式列读取，至多 $N^7$。逐层同序和外延等价见 [LocalCost §4–5](LocalCost.md)。

**由计费到通常时间的数学推导。** 采用显式表实现。先生成各列表一次，表、行和公式可用位置和位串表示。表、行、组合的枚举是固定层数的积与赋值枚举，每层长度至多 $N$，每个条目可显式复制到 $O((N+n+1)^d)$ 位，其中 $d$ 是常数。比较两个公式键只须扫描编码，主体比较也有同样的多项式上界。计数器无需在实现时保存，保留时也只需与计数的二进制长度同阶的位数。每个扫描单位只做固定次数的原子测试、读写或列表操作。即使每次查找线性扫描存储，逐项替换后总时间仍是 $N+n$ 的固定次多项式。普通确定性多带机可用顺序扫描实现这些列表和栈，复制、定位和移动的多项式开销仍可吸收入双指数。这给出通常确定性时间的上界论证。

**机器层面的对应。** `by_bits` 的常数 $6n+7$ 只给这里定义的计数。另写的[多带程序](Machine.md) 用显式键值链和扫描实现查询。[前端](Front.md) 和 [逐点保留](Retain.md) 接入同一个单带判定机。[总定理](Complete.md) 给出从原包到首次停机、从源语言到归约输出的时间界。这些界不预测 Lean 求值的墙钟时间。

## 4　可重复的小检查

前四项将两个点各设一个目标，或使两个目标处处通过。只有自环时到不了另一个目标。全连接则能到达。只保留第一个点的自环时，第二点无后继。按单点删除会留下第一点，同表删除会把第一点一起删去。后两项检查单个原子的四行、64 个未经筛选的表行对、268 项生成开销和四位编码。

```lean
import Preparation
open Foundations Foundations.SearchCost Foundations.Agency
def sample (same edge goal : Bool → Bool → Bool) : Graph Bool Bool :=
  ⟨[false,true],[false,true], fun x y => (x == y,1),
    fun x y => (same x y,1), fun x y => (edge x y,1),
    fun j x => (goal j x,1), fun x => (!x,1)⟩
def all2 (_ _ : Bool) := true
def equal2 (x y : Bool) := x == y
def missing (x y : Bool) := !x && !y
#eval (sample equal2 equal2 equal2).run
#eval (sample equal2 all2 equal2).run
#eval (sample equal2 missing all2).run
#eval (sample all2 missing all2).run
def a : Formula (Fin 1) := .atom 0
#eval ((Preparation.makeRows a).1.length,(Preparation.makePairs a).1.length,
  (Preparation.makePairs a).2)
#eval (BitSyntax.packet a).length
```
