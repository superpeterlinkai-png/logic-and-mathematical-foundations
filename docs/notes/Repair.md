# 单主体 DTDS 的完备性修订与保守性

[Repair.lean](../../src/Repair.lean) · [Canonical.lean](../../src/Canonical.lean) · [原反例](Singleton.md) · [公平历史构造](Agency.md)

沿用 Rong 与 Ding [v3 定义 1、3–5，第 5–8 页](https://arxiv.org/pdf/2510.22175v3#page=5)，把单主体的 $[1]$ 和 $[\mathrm{Agt}]$ 保留为两个原始符号。分别记作 $E,J$，关系记作 $R_E,R_J$。以 $\vdash_0$ 记原单主体推导，以 $\vdash_+$ 记加入以下模式并按原有规则闭合的推导。

$$
J a\to E a \qquad (a\text{ 为任意公式}).
$$

记 $\mathcal A$ 为 [Singleton §1](Singleton.md) 的辅助框架类，保留等价关系 $R_E,R_J$，要求 $R_J\subseteq R_E$。$\mathcal E$ 再要求反向包含，因而恰好是满足单主体 D3 的解释框架。$\varphi^-$ 将 $\varphi$ 的所有 $J$ 换成 $E$，包括嵌在义务、下一步与直到算子内部的出现。

**单主体完备性。** 对每个公式 $\varphi$，Lean 已独立核查

$$
\begin{aligned}
  \mathcal A\models\varphi &\iff \vdash_0\varphi,\\
  \mathcal E\models\varphi &\iff \vdash_+\varphi
    \iff \vdash_0\varphi^- .
\end{aligned}
$$

原系统在辅助框架类上已经完备。修订系统在原文要求的单主体框架类上完备。一个不含 $J$ 的公式若在增加模式后可证，原系统就已能证明它。含 $J$ 时可证性确会增加，[两条历史的反例](Singleton.md) 给出 $Jp\to Ep$。对任何在修订系统中不可证的公式，§4 的构造都能在满足 D3 的解释系统中让它在时间零失败。

| 命题 | Lean 声明 |
|---|---|
| 原系统对 $\mathcal A$ 可靠且完备 | `Foundations.Canonical.original_complete` |
| 修订对 $\mathcal E$ 可靠且完备、时间零反模型 | `Canonical.repaired_complete`、`Canonical.exact_countermodel` |
| 消去 $J$、保守性、严格扩张 | `Repair.elimination`、`Repair.conservative`、`Repair.strict_extension` |
| 任意按原规则闭合的扩张包含全部单主体有效式，当且仅当它证明全部逆向模式实例 | `Canonical.repair_criterion` |
| 双主体语义、推导均可往返 | `Repair.Pair.valid_iff`、`Repair.Pair.proof_iff` |
| 双主体译入片段的独立完备性 | `Canonical.pair_fragment` |

以下省略命名空间前缀 `Foundations`。§5 另行核查 [Singleton §5](Singleton.md) 以双主体完备性为前提的推论。上面两行完备性都不依赖该前提。

## 1　从可证性到布尔赋值

把含原系统定理、闭于 MP 的任一公式集记作 $T$。`Repair.World T` 是一个尊重否定、合取真值表并接受 $T$ 的赋值 $x$，以 $x(a)$ 表示 $a$ 在该赋值下真。此时 $x(U(a,b))$ 还没有获得沿真实历史求值的意义。

若 $a\notin T$，把 $\neg a$ 加入 $T$ 仍一致。这里加入 $c$ 得到的理论是 $\{b:(c\to b)\in T\}$，一致指不含 $p_0\land\neg p_0$。若加入 $\neg a$ 后得到这个矛盾，由命题重言式和 MP 可在 $T$ 中推出 $a$。按自然数编码枚举所有公式，每一步若当前理论已含该式就保留理论，否则加其否定。递增链的并仍一致，闭于 MP，且决定每个公式。由此得到拒绝 $a$ 的赋值。`Theory.counterpoint` 和 `Theory.all` 给出

$$
a\in T\quad\Longleftrightarrow\quad\forall x:\mathrm{World}(T),\ x(a).
$$

这里仅用了命题推理和公式可数性。以下用该等价式将逐赋值的布尔推理送回原有推导。若 $T$ 还对必然化闭合，令

$$
xR_M y\quad\Longleftrightarrow\quad \forall b\,(x(Mb)\to y(b)).
$$

对 $M\in\{\Box,E,J,O_1\}$，$x(Ma)$ 当且仅当所有 $R_M$ 后继都接受 $a$。必要性依定义。若 $x$ 拒绝 $Ma$，对理论 $\{b:x(Mb)\}$ 应用上段的延拓。K 和必然化保证它闭于 MP 且包含 $T$，故能得到拒绝 $a$ 的所需后继。对 $X$，XFunc 给出 $x(X\neg a)\leftrightarrow\neg x(Xa)$。K 和必然化也使 $X$ 保持合取，故 $s(x)(a):=x(Xa)$ 自身是一个世界。见 `World.inner`、`World.modal`、`World.possible`、`World.shift`。

## 2　消去联合算子

修订系统的可靠性由 [Singleton](../../src/Singleton.lean) 的 `sound`、`reverse_valid` 与对规则的归纳给出。对修订推导逐项作 $J\mapsto E$，新增模式和 A3 均变成恒真蕴涵。A4 的译式 $EXa\to X\Box a$ 由原来的 $EXa\to JXa$ 和 $JXa\to X\Box a$ 得到。其余公理和三项规则在替换下保留。于是 $\vdash_+\varphi$ 蕴涵 $\vdash_0\varphi^-$。见 `erase_proof`、`erase_repaired`。

反向需要在修订系统中证明 $\varphi\leftrightarrow\varphi^-$。布尔步由重言式，模态步由 K、必然化和 $Ea\leftrightarrow Ja$ 给出。对直到算子，可以证明更强的单调性。设已有 $a\to d$ 和 $b\to e$，记 $u=U(a,b)$，$z=U(d,e)$，$c=u\land\neg z$。沿用原文定义 4 第 9 项和 UFix 的顺序，第一项是目标。

在接受 $c$ 的世界中，$a$ 若真就有 $d$，由 UFix 得 $z$，故 $\neg a$。对 $u$ 展开 UFix 得 $b$ 与 $Xu$，进而有 $e$。若有 $Xz$，由 $e$ 和 UFix 又得 $z$。于是 $\neg Xz$，由 XFunc 得 $X\neg z$。合并可证 $c\to(\neg a\land Xc)$，由 UInd 得 $c\to\neg u$，排除 $c$。这就证明 $u\to z$。在前提为双条件时交换两组参数再做一次，便可在两个位置同时作等价替换。见 `until_mono`、`until_congr`、`equivalence`。

## 3　保留典范模态关系，只放宽下一步

取 $T=\vdash_0$ 的定理集。$\Box,E,J$ 的典范关系均由 T、4、5 得到等价性，A1、A3 给出 $R_J\subseteq R_E\subseteq R_\Box$。A5–A8 给出 D5–D8，其中 D6 用 $O_1\top$ 和 A6 推出 $\neg O_1\neg\top$，再用 `World.possible` 取见证。

在典范后继 $s$ 上单独迭代，UFix 只说明一个尚未达到目标的真直到式在下一步仍真。还需要确保有一条路径使目标在有限步内出现。Rong 与 Ding [§4.2，定义 11–13、引理 17，第 15–18 页](https://arxiv.org/pdf/2510.22175v3#page=15) 用当前类型及整个时刻的类型集将世界取商，并在商上重新定义各类关系。这里保留全部典范世界与四个即时关系，只放宽时间边。这样做直接连接 [Agency §3](Agency.md) 的最大时间边和 §5 的公平历史。

给定有限公式表 $\Sigma$，令 $x\equiv_\Sigma y$ 表示两者在表中逐式同值，写 $C(x,y)$ 表示 $s(x)\equiv_\Sigma y$。使用 `Agency.Cells.MaxEdge`，

$$
x\longrightarrow y\iff
 C(x,y)\ \land\
 \forall z\,(yR_\Box z\to\exists w\,(xR_Jw\land C(w,z))).
$$

**每个典范后继都是允许的下一步。** 固定 $s(x)R_\Box z$，令 $\chi_z$ 是由 $\Sigma$ 中各式按其在 $z$ 的真假取正负后合取得到的特征式。若 $x$ 的每个联合后继都拒绝 $X\chi_z$，由 XFunc 和模态存在引理得 $JX\neg\chi_z$，再由 A4 得 $X\Box\neg\chi_z$。这会使 $z$ 拒绝自己的特征式。故有 $xR_Jw$ 使 $w$ 接受 $X\chi_z$，即 $C(w,z)$。于是 $x\to s(x)$。见 `Canonical.describe`、`next_edge`。以 `Agency.Cells.max_lifts` 回取时，还可把 $C(w,z)$ 加强成 $w\to z$。

**无法兑现的状态集合能用一个公式表达。** 一点的全部出边只取决于以下有限组真值，

$$
\{Xa:a\in\Sigma\}\ \cup\
\{\langle\mathrm{Agt}\rangle X\chi:\chi\text{ 是 }\Sigma\text{ 的完整正负合取}\}.
$$

第一组决定 $C(x,y)$。对每个 $yR_\Box z$，第二组中 $\langle\mathrm{Agt}\rangle X\chi_z$ 的真值恰好回答 $x$ 的联合行动内有没有预告 $z$ 全部观测值的点。故在两组真值相同时，两点能到达的**具体后继集合**相等。这里不要求两点本身处于同一时刻。见 `tests`、`edge_transfer`。

固定 $u=U(a,b)$。令 $B$ 为没有有限路径到达 $\neg u\lor a$ 的点集，路径允许零步。将 $u,a$ 加入刚才两组测试，便可判定两点是否同属 $B$。它们在起点同时通过或同时失败，走出第一步后又可选择完全相同的后继。将包含于 $B$ 的完整测试类型作有限析取，得到恰好定义 $B$ 的公式 $c$。见 `finite_union`、`definable`、`bad_definable`。

若 $x$ 接受 $c$，它必接受 $u$ 并拒绝 $a$。又因 $x\to s(x)$，$s(x)$ 也接受 $c$。由 `Theory.all` 得 $\vdash_0 c\to(\neg a\land Xc)$。UInd 给出 $\vdash_0 c\to\neg u$，故 $B$ 为空。这证明每个点都有有限路径到达 $\neg u\lor a$。见 `progress_until`。这一推理只要求出边受有限测试决定，整个世界集仍可无限。

## 4　从公平历史得到两条完备性结论

现在取 $\Sigma$ 为输入的子公式表。每条入选的历史应对每个表内的 $u=U(a,b)$ 任意晚地访问 $\neg u\lor a$。`jobs` 为表中每个出现分配任务，非直到式的任务自动通过。上节已证序列性、回取性质和每项任务的有限可达性。`Agency.Segment.fair_extension` 能延长任意有限路径，`Agency.Paths.at_zero` 保证每个世界都可作为某条公平历史的起点。

把同一时间的两条历史视作同一时刻，当且仅当当前点 $R_\Box$ 相关且此前每一步都 $R_J$ 相关。每个即时关系还要求两历史当前点满足对应的典范关系。D4 由这个过去条件给出。`Agency.Paths.back` 从当前时刻内任一目标世界倒推此前的联合行动，再作公平延长。因此每种模态所需的典范后继都能在同一时刻实现，义务关系的序列性也得到保存。见 `rel_eqv`、`serial_ought`、`frame`、`modal_truth`。

按子公式归纳真值。时间边保证 $Xa$ 与后继的 $a$ 同值，也保证 $XU(a,b)$ 与后继的 $U(a,b)$ 同值。若 $U(a,b)$ 真且 $a$ 未到，UFix 使 $b$ 为真且 $U(a,b)$ 继续为真。公平访问 $\neg U(a,b)\lor a$ 时，目标最迟已在此刻实现。反向沿语义给定的有限见证回推。见 `x_truth`、`u_truth`、`truth`。

若 $\nvdash_0\varphi$，取拒绝它的世界为历史起点，便有时间零的辅助反模型，得第一条完备性。若 $\nvdash_+\varphi$，由 §2 知 $\nvdash_0\varphi^-$。在相应的辅助反模型中将 $R_J$ 换成 $R_E$。因原来 $R_{\Box,t+1}\subseteq R_{J,t}\subseteq R_{E,t}$，D4 保持。新模型在同一点拒绝 $\varphi$。Lean 把这项关系更改实现为 `Pair.reduct (Pair.expand s)`，等价性由下节的逐式翻译保证。由此得到第二条完备性。

## 5　双主体推导的往返

`Repair.Pair` 复用 `Agency.Formula Bool`，以 `false`、`true` 依次表示第一、第二主体。`Frame` 逐条给出 D0–D8，`holds` 使用同一历史上的自然数后继，`Theorem2` 按定义 5 逐项列出双主体公理与规则。

| 单主体算子 | 译入双主体 `up` | 双主体算子 | 回译单主体 `down` |
|---|---|---|---|
| $\Box$ | $\Box$ | $\Box$ | $\Box$ |
| $E$、$J$ | $[1]$ | $[1]$、$[\mathrm{Agt}]$ | $E$ |
| $O_1$ | $O_1$ | $O_1$ | $O_1$ |
|  |  | $[2]$、$O_2$ | $\Box$ |

原子、布尔式、$X,U$ 按结构保留，回译译入式恰得 $\varphi^-$。`reduct` 忘掉第二主体，将联合关系取为第一主体关系。`expand` 让第二主体只有整个时刻这一个行动且许可它，联合关系便等于第一主体的行动关系。两项操作均已逐条验证框架条件。`eval_up`、`eval_down` 给出逐点同值。

回译 A2 时，假设 $\Diamond Ea$ 与 $\Diamond\Box b$。分别取同一时刻的见证 $x,y$，由 $yR_\Box x$ 和 4，$x$ 也满足 $\Box b$，故 $\Diamond(Ea\land\Box b)$。回译 A3 时由 $Ea\land\Box b$ 经 A1、K 得 $E(a\land b)$。A4 用 §2 的推导。第二主体 A1、A5 成为自蕴涵，A6 用 T，A7、A8 用 4。`proof_down` 对所有推导归纳。反向译入原单主体的 A4 时，先取双主体 A3 的第二个参数为重言式，用必然化与 K 得 $[1]a\to[\mathrm{Agt}]a$，再接双主体 A4。见 `first_joint`、`proof_up`。

因此，$\mathcal E\models\varphi$ 当且仅当双主体中 $\varphi^\uparrow$ 有效，$\vdash_+\varphi$ 当且仅当双主体可证 $\varphi^\uparrow$。`from_pair` 明确以全双主体完备性为前提。`exact_dependency` 将所需前提限于译入片段。`Canonical.pair_fragment` 再由已独立证明的单主体完备性反向推出这一片段的完备性，片段包括 $\Box,[1],O_1,X,U$，不含 $[2],O_2,[\mathrm{Agt}]$。这里没有证明任意双主体公式的完备性，也没有从有限前提推广到任意无限前提集。

## 6　已有工作、检索范围与复核

- [Rong 与 Ding 的版本记录](https://arxiv.org/abs/2510.22175) 所列最后版本为 2025 年 11 月 12 日的 v3。原文 [§3.2](https://arxiv.org/pdf/2510.22175v3#page=11) 已有可接受路径与回填，[§4.1–4.3](https://arxiv.org/pdf/2510.22175v3#page=14) 已有典范模型、有限过滤和用特征式论证直到见证。这些步骤有直接先例。这里另证单主体逆向模式的必要性和充分性、可证性消去及双向翻译，用联合行动内可实现的后继类型刻画全部时间出边。
- Schwarzentruber，[《Complexity Results of STIT Fragments》](https://doi.org/10.1007/s11225-012-9445-4)，[定义 6、9–10 及 §4.1.4](https://www.researchgate.net/publication/257666092_Complexity_Results_of_STIT_Fragments)，区分相交与单向包含。其算子按集合 $J$ 索引。若主体集就是 $\{1\}$，两个集合指标已经相同。这个例子说明 [Singleton](Singleton.md) 为什么要单独交代原始符号的读法。
- Balbiani、Herzig 与 Troquard，[《Alternative axiomatics and complexity of deliberative STIT theories》附录 A.5，预印本第 16 页](https://arxiv.org/pdf/0704.3238#page=16)，用额外主体的平凡行动证明从两主体到更多主体的保守扩张，涉及非时间 CSTIT。此处还须处理 $O_2$、联合算子的回译与 $U$ 内的替换。
- Ciuni 与 Lorini，[《Comparing Semantics for Temporal STIT Logic》§§2.1–2.2](https://www.researchgate.net/publication/260927049_Comparing_Semantics_for_Temporal_STIT_Logic)，讨论 $G,H$ 和个人、全体行动算子，并援引相交与单向包含的有效性比较。van Berkel 与 Lyon，[《A Neutral Temporal Deontic STIT Logic》预印本第 4 页注 1](https://mimamsa.logic.at/files/2019LORIstit.pdf#page=4)，另谈加强 C3。这两处都应结合各自的时间语义、主体约定阅读。
- 2026 年 12 月 30 日，按作者姓名、题名与 DTDS 检查网页及 arXiv 全文索引，又交叉检索 single-agent、singleton、grand coalition、super-additivity、interpreted systems、axiomatization、synchronous modalities、erratum 等表述，以覆盖改题发表和不同术语。以上先行论文按所列章节核对。此次未定位同一双原始算子约定、同一 $X,U,O_i$ 解释系统下直接给出本修订及消去证明的独立论文。没有据此认定首证。

用 Lean 4.8.0 按 `Agency`、`Singleton` → `Repair` → `Canonical` 的依赖顺序编译，启用 `-DwarningAsError=true`。逐项执行 `#print axioms` 后，`Repair.lean` 共 69 项命名定理，其中 11 项无公理依赖。`Canonical.lean` 共 38 项，其中 4 项无公理依赖。其余依赖限于 `propext`、`Classical.choice`、`Quot.sound`，无占位证明或自设公理。整个证明只对给定公式取有限测试，典范世界和历史集可无限，不给出有限枚举器或新的运行时间界。

