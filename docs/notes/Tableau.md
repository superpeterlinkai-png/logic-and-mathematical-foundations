# DTDS 解释系统的有限判定及其证明

[Tableau.lean](../../src/Tableau.lean) · `Foundations.Tableau` · Lean 4.8.0

给出一个有限的非空主体枚举和公式，`decideDTDS_iff` 证明布尔程序接受当且仅当该公式在某个解释系统的某条历史、某个时点成立。`initial_iff` 还证明总能把见证取在时间零。输入可以含历史必然性、个人行动、联合行动、义务、下一时点和直到，允许任意嵌套。

[Agency.md](Agency.md) 给出了最大时间边和整表删除的数学论证。[Agency.lean](../../src/Agency.lean) 已经证明其中的图论性质、历史构造与条件真值引理。本篇连接 [Recall.lean](../../src/Recall.lean) 的 `Expansion`、实际时刻的压缩、可执行的有限搜索和完整模型的恢复。`Bound.double` 机检了候选点及删表轮数的双指数上界。第 5 节分析各循环的时间开销。[逐步计费的判定器](Preparation.md) 已将扫描、递归和逐轮开销接入 Lean，另列位编码和机器模拟的边界。

## 1　解释系统和输入

取 `I` 为主体类型，`Enum I` 提供有限表 `vals` 和覆盖证明 `all`，另给 `i : I` 保证非空。相等性由 `DecidableEq I` 判定。`holders i` 从枚举取另一个不同主体，只有找不到时才让两个位置都由 `i` 担任。`other` 的返回值含有后一情况确实只有一个主体的证明。

`Model I H` 的三个字段分别是按自然数切片的历史必然性关系、满足 D0–D8 的 `Recall.Expansion` 和原子赋值。D0 由切片体现，D3 直接写入 `Model.Rel`。`Sat f` 量化任意类型 `H`、模型、历史和时点。历史见证保证历史集非空，没有要求历史集有限。原子用自然数编号。`Model.Holds` 依 [Rong 与 Ding，arXiv:2510.22175v3，定义 3–4，页 6–8](https://arxiv.org/pdf/2510.22175v3#page=6) 解释。$U(p,q)$ 允许 $p$ 当下即成立，$q$ 只约束到达 $p$ 以前的点。`Model.until_step` 从这个区间定义证明单步展开。

`parts f` 逐语法树节点收集子式，含重复项。`Col f` 的元素由公式及其成员证明构成，同一子式各处共用一个真值。`downward` 证明每个已记录公式的子式都能查到。`Grand f` 只保留最外算子为 $[\mathrm{Agt}]$ 的那些列。两个附加码均为 `Grand f → Bool`，空列时各有唯一取值。

## 2　压缩一个实际时刻

`Row f` 记录子式真值、每个主体的许可位和两个附加码。`Table f` 是行集的特征函数。程序直接枚举扩充行的所有子集，逐张检查 `Good`。此处比 [Agency.md 第 2 节](Agency.md) 先枚举基本行、再按确定规则扩充的范围宽。额外候选的正确性由从任意合格存活表恢复模型的证明保证。

个人行动由许可位、该主体的 $[i]$ 公式列以及分给他的附加码共同确定。`Act` 要求这些信息一致。联合行动直接取所有 `Act` 的交。`Good` 逐人检查许可域非空，逐组检查 D2，逐行逐列双向核对否定、合取和四种非时间模态。`Point` 是通过初检的表及表内一行组成的有序对。哪怕两张表有同一行，两个点仍然不同。

`Compress.record` 从任意实际点提取各列，许可位取 $O_i$ 关系在该点的自环。D8 保证同一时刻中，任一来源能否到这个点，等价于自环是否存在。D7、D8 合用保证同一行动的许可位相同。见 `duty`、`permit_eq`。`act_code` 和 `grand_code` 由实际等价关系的量化域相同得到对应的公式码一致。

在某个实际时刻，固定全体主体的基本行动码。`colors` 收集具有这些码的历史上出现的联合行动公式码。`pick` 收到一个已出现的码就原样返回，否则从这个非空集合中固定选一个。`own` 证明非空，`palette` 证明换到同一时刻、同一组基本行动码的历史时，选择所依据的整个集合相等。因此选择只依赖可用颜色集与输入码。这里的经典选择只用于证明真实模型能留下候选表。

两附加码 $a,b$ 合成 $a\oplus b$，经 `pick` 后须等于实际联合行动公式码。`Stamp` 还要求行的基本部分恰为该真实点的记录。

- `fixed_left`、`fixed_right` 用异或消去律，分别固定一边并求出另一边。`individual_back` 因此能保留指定主体的行动。若只有一个主体，个人同行就是联合同行，由 `joint_back` 同时保留两个码。
- `independent` 先在实际时刻对每个输入行取一条代表历史，按 D2 合并基本行动。给定的两个附加码经过选色得到一个可实现的码，返回该码的一条实际历史和相应副本。
- `joint_color` 证明所有个人行动相同时，两个附加码和颜色集都固定，故联合公式码固定。`modal_forth` 在可能因压缩而扩大的行动域内，用这一点或个人公式码相同，再用该行动关系的自反性，推出内式成立。`modal_back` 把真实量化域的每个点送回相应的表内域，因而也保留反例。

`Compress.good` 由此导出任意实际时刻通过全部初检。

## 3　同表的代表和前驱

`Mark M h n u` 表示 $u$ 的表等于 $h$ 在 $n$ 所属实际时刻的压缩表，且 $u$ 的行是该点的副本。这里须区别两个陈述。

1. 给定 $h$ 的一个副本及同表的任意点 $v$，可以从 $h$ 所在的那个实际时刻选出 $v$ 的一条代表历史。
2. 每条以 $v$ 为副本的历史都和 $h$ 在同一实际时刻。

第一条由表的像定义推出。第二条一般不成立。取两条历史，所有时点的历史必然性和个人行动都只连接自身，义务关系也只连接自身。主体只有一位，输入只取原子 $p$。时间零，$p$ 在一条历史上为假、另一条为真。从时刻 1 起，两条历史上的 $p$ 都为真。D0–D8 成立。后继的两个单点时刻可以压成同一张表，并给出相同标记。时间零的两张表因 $p$ 的值不同而不同，另一条历史的任何前驱副本都不满足压缩后的联合关系。见 [Predecessor](../../src/Predecessor.lean) 的 `counterexample` 和 `no_projection`。旧稿把初始赋值也取为完全相同，这会连前驱表一起合并，无法排除压缩后的联合关系。因而 [Agency.lean](../../src/Agency.lean) 中 `Projection.repair` 对任意已标记历史的要求不能直接由这种压缩得到。`Projection.retained` 本身仍是有效的条件定理。

`Compress.representative` 证明第一条并保留实际时刻的关系证据。给定 $h$ 在 $n,n+1$ 的副本 $u,v$，对任意与 $v$ 同表的 $z$，在 $h$ 的实际目标时刻选出代表 $g$。D4 使 $h,g$ 在 $n$ 属于同一联合行动。`repair` 用 `joint_back` 复制 $g$ 的前驱，使它与 $u$ 同一联合行动。`link` 从两个实际相邻点验证 $X,U$ 的时间等式，`step` 就得到了 `Cells.MaxEdge` 的全称覆盖条件。

`eventually` 用真实直到语义取有限终点。`reaches` 在真实历史上逐点取副本，而 `retained` 由整表闭合和可达性证明全部这些副本保留到任意一轮。`complete` 因而对于所有非空主体枚举都成立，且不要求模型本身有限。

## 4　有限计算与反向实现

`Enum.assignments` 从一个常值函数起，依次覆盖输入位，逐位枚举可能输出。`assignments_agree` 和 `Enum.arrow` 保证函数空间的每个元素都有代表。子类型枚举通过 `select` 过滤，乘积枚举通过 `cross` 建立。函数相等只在有限枚举上逐项比较。

`Search.grow` 从通过集 $F$ 出发迭代 $B_{k+1}=B_k\cup\{x:\exists y,\ xRy\land y\in B_k\}$。每次先保存前一轮的列表。`grow_exact` 证明到候选点表长那一轮，列表成员关系恰等于 `Agency.Reach`。若仍漏掉一个可达点，前面每一轮必严格增大，否则可对有限路径归纳证明所有可达点早已加入。计数包含重复项，严格加入至少一个新点便足以使计数增长。

`survivors` 同样先保存前一轮列表，再按 `Elim.Prune` 对所有点过滤。`survivors_iff` 对齐数学定义 `Elim.Stage`。`stable` 从 `Elim.finite_stop` 给出的某一稳定轮，推到实际采用的固定轮数。`run_iff` 把列表查询与该轮存在输入位为真的点相连。

反向从任意稳定集合出发，`Realize.member` 保证同表各行均能在集合中实现。`Realize.checked` 对每个子式导出 `Labels.Checked`，`Realize.independent` 把表内 D2 转成存活点上的 D2。`Realize.system` 调用 `Elim.livePaths`，以可接受的无限路径为历史，按当前表和过去联合行动定义历史必然性，再逐项构造 `Recall.Expansion`。义务域非空用到 `Paths.back`，D7 用到个人行动码中的许可位。`Realize.rel` 与 `Realize.holds` 对齐两套满足关系。`Realize.sat_of_stable` 经 `Labels.realized` 把真值位实现为时间零的真实见证。这里只要求所取历史公平，结论限于解释系统语义。

`decideDTDS` 在 `run` 前加了两项可核查的简化。若连否定和合取真值一致且输入位为真的一行都没有，`feasible_of_sat` 允许直接拒绝。若有单行表通过初检、自己到自己的时间等式和全部通过条件，`sat_of_stationary` 证明这个单点集合稳定，可以直接接受。其余输入交给完整删表程序。

## 5　枚举规模与各层循环

记 $s=|\mathrm{parts}(f)|$，$m$ 为给定主体枚举的长度，$c,g$ 分别为公式列、联合行动列的枚举长度。这里统一计枚举长度，允许重复。设

$$
w=c+m+2g,\qquad R=2^w,\qquad B=2^R R,\qquad L=|\mathrm{points}(d,f)|.
$$

| 机检声明 | 结果 |
|---|---|
| `Bound.columns`、`grand` | $g\le c\le s$ |
| `Bound.rows`、`row_bound` | 扩充行表长 $R\le 2^{3s+m}$ |
| `Bound.tables`、`profiles` | 表枚举长 $2^R$，D2 用的行动代表枚举长 $R^m=2^{wm}$ |
| `Bound.vertices`、`double` | $L\le B\le 2^{2^{3s+m+1}}$，`rounds` 正取 $L$ |

以下按代码逐层给出时间估计。取普通显式编码，公式、原子编号和主体清单一并计入输入长度 $n$，主体相等可在输入长度的多项式时间内判定。主体固定时只计公式编码长度。定理所接受的抽象 `DecidableEq I` 只保证相等可判定，其任意用户实现的速度不在此估计内。

1. 每次 `assignments` 只给已有函数增添一个覆盖层。行的各向量查值最多检查 $O(s+m)$ 个位置，表查值最多检查 $R$ 个覆盖层，每层用行相等判定。表相等遍历 $R$ 行，最朴素也只需 $R^2$ 次行比较。函数展开的递归深度和比较次数在这里分开计。覆盖一位时只在不相等的分支调用旧函数一次。
2. 合格点枚举可扫描 $B$ 个表行对，每对重新做一次 `Good` 也足够。D2 逐项扫描 $R^m$ 组输入，每组最多试 $R$ 行，逐主体检查。模态检查对 $R$ 个源行和 $c$ 列至多各扫描 $R$ 个目标行。两项简化分别枚举行和单行表。即便反复构造列表，这些开销仍是 $n,R,R^m,B$ 的固定次多项式。
3. 最大时间边按需判定。一个点对先比较各时间列，再扫描至多 $L$ 个目标同表候选及每个目标至多 $L$ 个源联合候选。每次点集枚举即使重做上一步也有同一多项式界。没有枚举点集上的所有二元关系。
4. 一次一般可达性判定用 `grow` 至多 $L$ 轮，每轮至多 $L$ 个起点，每个起点至多 $L$ 个后继，列表成员检查再乘至多 $L$ 次点比较。每层读取前轮已经算出的列表。若把前轮写成每次查询时重新递归求值的谓词，便不能从这个计数推出时间界。
5. `survivors` 做 $L$ 轮，每轮至多 $L$ 个起点，每个起点扫描至多 $L$ 个同表候选，各检查至多 $L$ 个后继和 $c$ 项可达性。此处同样在进入扫描前算好上一轮列表。顺序存储列表、比较函数值、生成候选和索引的成本都可乘入固定次多项式。

因此总时间为 $\mathrm{poly}(n,R,R^m,B)$。由于 $w\le 3s+m$，$R^m\le 2^{O(n^2)}$ 而 $B\le 2^{2^{O(n)}}$，得到确定性双指数时间上界。这个直接实现会反复构造候选列表，适合验证判定条件，很小的输入也可能耗时。

## 6　实算与复核

在 Lean 4.8.0 中导入本模块后运行下列测试。前两行计算结果分别为 `(4, 28)` 和 `false`。随后六个可满足公式都返回 `true`。其中矛盾式由布尔一致性检查拒绝，其余六个例子有单行见证。最后三次在只有边 `false → true` 的图上计算，分别得到 `[true]`、`[false, true]`、`[false]`，检验零步、反向加入与不可达。另单独执行 `#eval run (holders ()) p`，绕过两项简化，让 28 个候选点经过全部 28 轮，返回 `true`。

```lean
import Tableau
open Foundations Foundations.Agency Foundations.Tableau

local instance unitAgents : Enum Unit := ⟨[()], fun u => by cases u; exact .head _⟩
def p : Formula Unit := .atom 0
def q : Formula Unit := .atom 1
#eval (2 ^ Bound.width p, rounds (holders ()) p)
#eval decideDTDS () (.both p (.neg p))
#eval decideDTDS () (.next p)
#eval decideDTDS () (.untilF p q)
#eval decideDTDS () (.modal .grand p)
#eval decideDTDS () (.modal (.ought ()) p)
#eval decideDTDS false (.modal .grand (.atom 0))
#eval decideDTDS false (.modal (.stit true) (.atom 0))
def arc (a b : Bool) := a = false ∧ b = true
local instance arcDec : DecidableRel arc := fun a b => by unfold arc; infer_instance
#eval Search.grow arc (fun b => b = true) 0
#eval Search.grow arc (fun b => b = true) 1
#eval Search.grow arc (fun b => b = false) 2
```

模块依赖 `Agency`、`Recall`，须先生成两者的 `.olean`。以 `-DwarningAsError=true` 编译，逐项执行 `#print axioms`。79 个命名定理中，3 项没有公理依赖，9 项只用 `propext`，1 项只用 `Quot.sound`，4 项用两者，62 项同时用 `Classical.choice`、`propext` 和 `Quot.sound`。没有占位证明。搜索定义可由 `#eval` 执行，判定器的正确性证明含经典推理。

## 7　已有结果

Rong 与 Ding 的 [第 3 节，页 9–14](https://arxiv.org/pdf/2510.22175v3#page=9) 提供行动细化、可接受路径和回填的先例。[第 4.4 节，页 19](https://arxiv.org/pdf/2510.22175v3#page=19) 用过滤给出 2-EXPSPACE 上界并提出 2-EXPTIME 完全性的预期。Boudou 与 Lorini 的 [《Concurrent Game Structures for Temporal STIT Logic》，AAMAS 2018，定理 9.5](https://www.ifaamas.org/Proceedings/aamas2018/pdfs/p381.pdf#page=8) 用树自动机处理个人行动片段，语言和语义范围有别。这里按实际解释系统逐时刻压缩，再以最大时间边和整表删除处理时间相容性。

本次用 DTDS、两位作者名、STIT、interpreted systems、2-EXPTIME 与 2-EXPSPACE 检索网页和 arXiv 全文，核对上述两篇相关段落。未定位直接给出同一完整语义上界的后续论文，不作优先权判断。下界需要独立归约，见 [Recall.md](Recall.md)。

