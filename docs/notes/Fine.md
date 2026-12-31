# 保留联合算子的单主体判定

[Fine.lean](../../src/Fine.lean) · [单主体反例](Singleton.md) · [完备性与保守性](Repair.md) · [双主体可满足性程序](../../src/Tableau.lean)

把 $[1]$ 和 $[\mathrm{Agt}]$ 读作单主体语言的两个原始算子。原系统记作 $\vdash_0$，增补 $[\mathrm{Agt}]a\to[1]a$ 模式的系统记作 $\vdash_+$。两套可证性都能调用同一个双主体可满足性程序判定。关键在于分别怎样翻译联合算子。

| 单主体式 | 原系统用 `Fine.keep` | 修订系统用 `Repair.Pair.up` |
|---|---|---|
| $\Box a$ | $\Box a'$ | $\Box a'$ |
| $[1]a$ | $[1]a'$ | $[1]a'$ |
| $[\mathrm{Agt}]a$ | $[\mathrm{Agt}]a'$ | $[1]a'$ |
| $O_1 a$ | $O_1 a'$ | $O_1 a'$ |

$a'$ 表示该列递归所得的内式。原子、否定、合取、下一步和直到均按结构保留。双主体的指标在 Lean 中为 `Bool`，主体一为 `false`，主体二为 `true`。译式没有单独谈及主体二的 $[2]$ 和 $O_2$。在原系统的译式中，主体二仍参与联合行动。

**结论。** 记双主体有效性和可证性为 $\models_2,\vdash_2$，记 `Fine.keep` 为 $K$。在 [Rong 与 Ding v3 的解释系统语义及定义 5](https://arxiv.org/pdf/2510.22175v3#page=8) 下，

$$
\vdash_0 a \quad\Longleftrightarrow\quad
\vdash_2 K(a) \quad\Longleftrightarrow\quad
\models_2 K(a).
$$

这也证明了双主体中可任意嵌套 $\Box,[1],[\mathrm{Agt}],O_1,X,U$ 的片段的完备性。证明中的语法往返与模型往返分别成立，均无须预设完整双主体语言的完备性。修订系统的译法恰为 $K(a^-)$，其中 $a^-$ 将 $[\mathrm{Agt}]$ 全部改成 $[1]$。由 [单主体消去定理](Repair.md)，$\vdash_+a$ 等价于 $\vdash_0 a^-$。

## 1　两种主体数之间怎样保留推导

`proof_keep` 把每份单主体推导译入双主体。单主体 A3 译成 $[1]a\to[\mathrm{Agt}]a$，可在双主体 A3 中令第二个内式为重言式，由必然化、K 和命题推理消去它。A4 保留联合算子，直接得到双主体 A4。

双主体的证明中即使结论只涉及 $K$ 的像，中间步骤也可能使用 $[2]$ 和 $O_2$。`forget` 将这两种算子替换为 $\Box$，同时保留联合算子。A2 回译后，$\Diamond[1]a$ 与 $\Diamond\Box b$ 的两个见证同处一个时刻，第一个见证也满足 $\Box b$。A3 回译后先由 A1、K 得 $[1](a\land b)$，再用单主体 A3 得 $[\mathrm{Agt}](a\land b)$。主体二的 A1、A5 成为自蕴涵，A6 用 T，A7、A8 用 4。A4 仍是原式。`proof_forget` 核查每条公理及规则，`retract` 给出 $\operatorname{forget}(K(a))=a$，故有 `proof_iff`。

## 2　从双主体模型得到单主体辅助框架

在给定双主体模型中，把历史必然性、第一主体的行动、双方联合行动、第一主体的义务分别记为 $R,E,J,D$。此时 $J=E\cap E_2$，因而 $J\subseteq E$。忘掉主体二的个人关系和义务关系，保留原来的 $J$。$J$ 仍为等价关系，D4 仍是 $R_{t+1}\subseteq J_t$。其余条件直接给出 [Singleton §1](Singleton.md) 的辅助框架，见 `dropAgent`。

同样的赋值和历史上，双主体模型满足 $K(a)$ 当且仅当所得辅助模型满足 $a$。见 `drop_truth`。这个方向只需取交。反向给定 $J\subseteq E$ 时，还要实现任一第一主体行动与任一第二主体行动的组合。下面给出适用于任意非空历史集 $H$ 的构造。

## 3　以第二主体的行动实现任意联合细分

固定辅助框架 $s$。在每个时间 $t$，为每个 $E_t$ 类 $C$ 固定一个代表 $c_t(C)$。对 $h,x\in H$ 令

$$
s_t(h,x)=
\begin{cases}
x & hE_t x,\\
c_t(E_t[h]) & \text{其余情形}.
\end{cases}
$$

这项选择只依赖 $h$ 所属的整个行动类和标签 $x$。因此 $hE_t k$ 时 $s_t(h,x)=s_t(k,x)$。另有 $hE_t s_t(h,x)$、$s_t(h,h)=h$。见 `Cover.sel_in`、`sel_eq`、`sel_self`。

取新历史为二元组 $p=(h,\ell)$，其中 $\ell:\mathbb N\to H$，要求每个时间都满足

$$
hJ_t s_t(h,\ell(t)).
$$

投影 $\pi(p)=h$ 是满射，常值标签 $\ell(t)=h$ 给出每条原历史的副本。对另一个副本 $q=(k,\lambda)$，定义

$$
\begin{aligned}
pR'_tq &\iff hR_t k \land \forall u<t,\ \ell(u)=\lambda(u),\\
pE'_{1,t}q &\iff pR'_tq\land hE_t k,\\
pE'_{2,t}q &\iff pR'_tq\land \ell(t)=\lambda(t),\\
pD'_{1,t}q &\iff pR'_tq\land hD_t k,\\
D'_{2,t}&=R'_t .
\end{aligned}
$$

新联合关系按双主体 D3 取 $E'_1\cap E'_2$。

**拼接标签。** 固定 $p,t$，若 $hR_t k$，且标签 $x$ 在 $k$ 的时间 $t$ 合法，可以构造副本 $q$，使 $\pi(q)=k$、$pR'_tq$，并使其当下标签为 $x$。此前沿用 $\ell$，此后以 $k$ 为常值。理由是 $R_{u+1}\subseteq J_u\subseteq E_u\subseteq R_u$，故对每个 $u<t$ 都有 $hJ_u k$。同一联合类中的两条历史容许相同标签。见 `earlier`、`fits_transfer`、`splice`。

**独立性和时间条件。** 在同一时刻任选第一人的行动和第二人的标签 $x$。取第一人行动中的历史 $h_1$，令 $k=s_t(h_1,x)$。它仍处在该行动内，且 $s_t(k,x)=k$，故 $x$ 在 $k$ 合法。拼接给出双方选择的公共实现，得到 D2。若两副本在 $t+1$ 同时刻，原历史在 $t$ 已同属一个 $J$ 类，两者的 $t$ 标签也已相同，故在 $t$ 同属两种个人行动。这就给出 D4。第一人的义务后继可取原义务后继 $k$ 并在当下用 $k$ 作标签。D7、D8 由旧义务关系的两项封闭性与同一时刻关系的传递性给出。见 `independent`、`undivided`、`duty_serial`、`frame`。

**联合关系的投影恰为 $J$。** 若两个副本有相同的两项行动，原历史在同一 $E_t$ 类且标签相同。于是两个选择值相同，标签合法性又使两条原历史都与该值 $J_t$ 相关。反向若 $hJ_t k$，则 $p$ 当下的标签在 $k$ 也合法，沿用它拼接就得到相同联合行动中的副本。见 `joint_forth`、`joint_back`。

这同时解释了原反例的适用范围。[Singleton §4](Singleton.md) 证明，精确的单主体框架无法满射到严格细分的辅助框架并保持两种关系。这里满射的源有两个主体。第二人的行动在固定第一人行动后仍可变化，恰好容纳单个 $E$ 类中的多个 $J$ 类。

## 4　从关系回取到可执行判定

`Cover.image` 对四个旧关系都证明，投影下任一副本的可及域之像恰为相应的旧可及域。原子赋值沿投影取回。投影在所有时间使用同一条原历史，故 $X$ 的下一点、$U$ 的终点和此前整个区间逐一保持。`Cover.realization` 的量词次序为

$$
\forall s,v,h\ \exists M,q\ \forall a,t,\qquad
M,q,t\models K(a)\ \Longleftrightarrow\ s,v,h,t\models a .
$$

同一模型和副本同时适用于所有公式、所有时间。结合 §2 和 `Canonical.original_complete` 即得 `valid_iff`，再由 §1 得 `fragment_complete`。`pair_valid_iff` 比较 `Tableau.Model` 和 `Repair.Pair.Frame`，一处直接定义交，另一处单列联合关系并证明等于交。二者在全双主体语法上给出同一有效性，故有 `pair_complete`。

也可以直接输入双主体公式。`visible` 按语法树扫描，只要出现 $[2]$ 或 $O_2$ 就返回假。`visible_iff` 证明扫描通过当且仅当存在单主体公式 $a$ 使输入恰为 $K(a)$，`visible_retract` 还给出原像的具体算法 `forget`。因此 `visible_complete` 和 `visible_decide` 的参数是任意扫描通过的双主体公式，无须预先提供单主体原式。

| 判定目标 | Lean 中已证等价的条件 |
|---|---|
| `Singleton.Provable a` | `Tableau.decideDTDS false (.neg (Fine.keep a)) = false` |
| `Repair.Repaired a` | `Tableau.decideDTDS false (.neg (Repair.Pair.up a)) = false` |
| `Singleton.Provable a` | `Fine.fast a = true` |
| `Repair.Repaired a` | `Fine.fast (Repair.erase a) = true` |

前两行的第一个 `false` 是主体一的名字，最后一个 `false` 表示否定式不可满足。`provableDecidable`、`repairedDecidable` 分别返回两套推导的 `Decidable` 值。`keep_size` 证明译入原式的语法结点数保持。若原式有 $n$ 个结点，传给可满足性程序的否定式有 $n+1$ 个。`round_bound` 由 [Tableau](../../src/Tableau.lean) 的计数证明得到整表删除轮数至多 $2^{2^{3(n+1)+3}}$。这只是轮数界。覆盖中的无限历史与经典选择均在正确性证明中使用，实际执行的是有限测试。

`fast` 先在 [Singleton §3](Singleton.md) 的两条历史和指定赋值下测试时间零的真值。若为假，原系统的可靠性立即排除可证性。若为真，仍需运行 `check`。从时间一开始，各关系都是恒等关系，且所有原子一直为假。因而每个子式在固定历史上的真值也保持不变，直到式只需检查当前及下一步。`Probe.test_iff` 对全语法证明了这项计算，`fast_eq` 证明它与直接调用 `check` 的返回值相同。

下面的命令已在 Lean 4.8.0 运行。$\theta=[\mathrm{Agt}]p\to[1]p$ 的原系统判定命中反模型，修订判定则得到可证。`separates` 也以定理形式核查直接判定程序应返回的两个值。没有实际枚举 $\theta$ 的整张双主体候选表。

```lean
import Fine
open Foundations.Singleton Foundations.Fine
def p := F.atom 0
#eval check p                                      -- false
#eval check (arr p p)                              -- true
#eval check (X p)                                  -- false
#eval check (atR .joint p)                         -- false
#eval check (arr (atR .joint p) (atR .joint p))    -- true
#eval fast theta                                   -- false
#eval fast (Foundations.Repair.erase theta)         -- true
#eval fast (F.untilF (X p) (arr p p))              -- false
```

## 5　与已有构造的关系

Schwarzentruber [《Complexity Results of STIT Fragments》，第 1030–1031 页，图 17 附近](https://www.researchgate.net/publication/257666092_Complexity_Results_of_STIT_Fragments) 以多个主体的附加坐标和模加法复制有限联合行动类。Rong 与 Ding [v3 引理 2–4，第 9–11 页](https://arxiv.org/pdf/2510.22175v3#page=9) 将细化应用到每个时刻并保留过去的选择。这里同样采用投影和历史拼接。所需回取针对原单主体语言中的四个关系，新增主体的个人关系没有对应的旧算子。这个范围使第二人单独携带一个标签就够了，也使原主体的每个行动都能原样保留。

2026 年 12 月 30 日，在 [Repair §6](Repair.md) 的核对外，又以 super-additive、bounded morphism、dummy agent、grand coalition、conservative extension、intersection、distributed knowledge 等词交叉查找。上述构造已有相关先例，未据检索认定优先权。本文证明的是保留联合算子而省去第二人的个人算子时的精确翻译，未证明含 $[2]$ 或 $O_2$ 的任意双主体公式的完备性。

`Fine.lean` 导入 `Canonical` 与 `Tableau`。Lean 4.8.0 严格编译通过。逐条 `#print axioms` 审计 62 项命名定理，其中 8 项无公理依赖，其余只用 `Classical.choice`、`propext`、`Quot.sound` 的子集。无自设公理和占位证明。
