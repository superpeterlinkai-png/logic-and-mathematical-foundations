# 单主体 DTDS 从前提到结论

[Consequence.lean](../../src/Consequence.lean) · `Foundations.Consequence` · [反例](Singleton.md) · [完备性](Repair.md) · [判定程序](Fine.md)

给一组前提 $\Gamma$ 和一个待证式 $a$。要求这些前提在**同一模型、同一条历史、同一时间点**都为真时，$a$ 也在该点为真。这是本文所取的局部语义后承。以 $E,J$ 分别记 $[1],[\mathrm{Agt}]$，保留两个原始符号。

| 记号 | 框架 | 定理集 |
|---|---|---|
| $0$ | 辅助类，$R_J$ 是等价关系且 $R_J\subseteq R_E$ | 原单主体系统 |
| $+$ | 原文单主体解释系统，$R_J=R_E$ | 增加 $Jc\to Ec$ 所有实例并按原规则闭合 |

两类都保留其余框架条件。$\Gamma\models_i a$ 量化上表第 $i$ 行的全部模型和点。$\Gamma\vdash_i a$ 允许取出前提、引用该行定理、施行 MP。这个从前提推导的约定是本文所加。[Rong 与 Ding v3 第 8 页，定义 4、5 及定理 1](https://arxiv.org/pdf/2510.22175v3#page=8) 讨论的是有效式和定理。原文[第 5 页定义 1 后的说明](https://arxiv.org/pdf/2510.22175v3#page=5) 把 $U(a,b)$ 的第二项说成终点，和第 8 页定义 4 第 9 项、UFix、UInd 的次序相反。下文和程序都依后三处，$a$ 是目标，$b$ 须从现在起一直保持到目标时刻之前。

**主要结论。** 对两行分别而言，有限前提的局部语义后承与局部推导等价。前提可以无限时，§3 的两组充分条件仍各自保证等价。一般情形会失败，连可满足的前提集也能使一个原子结论没有有限证明。将 $J$ 全部改写为 $E$ 的消去法始终可用，但须同时作用于前提和结论。语法保守性和语义保守性有各自的充要条件，且对同一组前提可以给出不同答案。

## 1　有限证明使用了哪些前提

`Derives` 是归纳定义。`finite_support` 对任意包含原定理且闭于 MP 的理论 $T$ 证明

$$
\Gamma\vdash_T a
\quad\Longleftrightarrow\quad
\exists L\subseteq_{\mathrm{fin}}\Gamma,\qquad
(\bigwedge L\to a)\in T .
$$

$L$ 用列表表示，空表合取取 $\neg(p_0\land\neg p_0)$。前提一项只需单元素表，定理用空表，MP 拼接两份前提表。反向把表内前提合取后用一次 MP。`cut` 允许将派生前提逐项替回证明。给定有限表 $L$，`deduction`、`internalize` 将推导和语义后承分别归到同一个蕴涵式。由 [Canonical](../../src/Canonical.lean) 的两条有效式完备性得到 `finite_original` 和 `finite_repaired`。

`checkLocal false L a` 和 `checkLocal true L a` 分别判定 $\models_0$ 与 $\models_+$ 的有限前提后承，正确性见 `check_original`、`check_repaired`。程序把整条蕴涵送给 [Fine](Fine.md)，表规模的限制仍然适用。有限支持定理给出存在性，没有从任意语义后承提取列表的算法。

原规则 Nec 和 UInd 仍能在定理证明中自由使用。直接用于局部假设会怎样，单条历史已可看出。令 $p$ 只在时间零为真，则 $p$ 在零点为真而 $Xp$ 为假。另令 $p$ 只在时间一为真，则 $\top\to(\neg p\land X\top)$ 在零点为真，$\top\to\neg U(p,\top)$ 在零点为假。见 `Delay.no_local_nec`、`Delay.no_local_uind`。

## 2　任意前提的消去和保守性

记 $a^-$ 为处处以 $E$ 替换 $J$ 的结果，$\Gamma^-=\{c^-:c\in\Gamma\}$。`elimination_syntax` 和 `elimination_semantics` 分别证明

$$
\Gamma\vdash_+ a\iff\Gamma^-\vdash_0 a^-,
\qquad
\Gamma\models_+ a\iff\Gamma^-\models_0 a^- .
$$

第一式对推导归纳，反向借修订定理 $c\leftrightarrow c^-$ 取回前提和结论。第二式将同一辅助模型的联合关系改成个人关系，`changed_frame` 给出的逐点同值对所有前提同时成立。两个等价式各有自己的证明，均容许无限前提。

当 $\Gamma$ 和 $a$ 均不含 $J$，消去不改动输入，见 `conservative`。仅检查结论会遗漏 $\{Jp\}\vdash_+ Ep$。原系统的辅助框架 [two](Singleton.md) 在零点有 $Jp$ 而无 $Ep$，见 `changed_answer`。

对固定的 $\Gamma$，还可精确判断**所有不含 $J$ 的结论**是否都保持。令 $\mathrel{\triangleright}$ 在一行公式中统一取 $\vdash$ 或统一取 $\models$，则

$$
\bigl[\forall a=a^-,\
(\Gamma\mathrel{\triangleright}_+ a\iff\Gamma\mathrel{\triangleright}_0 a)\bigr]
\iff
\bigl[\forall c\in\Gamma,\ \Gamma\mathrel{\triangleright}_0 c^-\bigr].
$$

必要性取 $a=c^-$，修订系统能从 $c$ 得到它。充分性用右侧给出的每个 $c^-$ 代入消去式，语法用切，语义用同一点满足全部改写前提。见 `conservative_syntax_iff`、`conservative_semantics_iff`。语法条件由可靠性推出语义条件，§5 给出逆向失败的实例。

## 3　允许无限前提的两种情形

### 3.1　前提中的 U 只负出现，结论中的 U 只正出现

按原始语法计算，根处为正，每过一层否定翻转，合取、即时算子、$X$ 和 $U$ 的两个参数都保持极性。例如 $Gd=\neg U(\neg d,\top)$ 中最外层的 $U$ 负出现，$Fd=U(d,\top)$ 中的 $U$ 正出现。`Pol` 对所有嵌套出现都作检查。满足标题条件即有 $\Gamma\models_i a\iff\Gamma\vdash_i a$，见 `strong_original`、`strong_repaired`。这里 $X$ 的嵌套深度没有统一上界。

证明从一份缺少 $a$ 的局部理论开始。用 [Repair §1](Repair.md) 的布尔延拓取得接受全部 $\Gamma$ 而拒绝 $a$ 的典范点。要在任意深度保留 $X$，沿典范后继 $s$ 确定地前进。须先证

$$
s(x)R_\Box z\quad\Longrightarrow\quad
\exists w\,(xR_Jw\land s(w)=z).
$$

`Orbit.lift_step` 以 $\{d:x(Jd)\}$ 为基础理论，加进 $z$ 接受的每个 $b$ 所对应的 $Xb$。若能导出矛盾，按有限支持定理只用到有限多个 $Xb$。`Canonical.next_edge` 对这些 $b$ 给出同一联合行动内的点，既接受基础理论又接受这些 $Xb$，矛盾。布尔延拓给出同时接受一切要求的 $w$。$s(w)$ 接受 $z$ 的全部公式，二者都决定每个否定式，故相等。这里使用的有限支持是对**证明**的归纳，没有预设标准时间语义的紧致性。

以起始世界作为历史标识，时间 $t$ 的状态是 $s^t(x)$。同一时刻的关系还要求过去每一步同属一个联合行动。反复应用上式向前史回取，能实现当前时刻所需的每个模态后继。见 `Orbit.back`、`Orbit.model`、`Orbit.modal`。

在这条确定路径上，若标准时间见证给出目标出现的具体步数，有限次倒用 UFix 即可在典范点中取得相应的直到式。反向会遇到典范点持续接受直到式却没有兑现目标的问题。`Orbit.transport` 同时归纳两个方向。负出现片段从典范接受到模型为真，正出现片段从模型为真到典范接受。否定交换两方向。于是全部前提在起点为真，结论若真就和起点拒绝它矛盾。`polar_countermodel` 给出时间零的共同反模型。消去保留极性，故同样适用于修订系统。

### 3.2　共同用到的时间测试有限

对前提和结论的所有子式，每遇 $Xb$ 就把 $b$ 记入测试表，每遇 $U(b,c)$ 就把该直到式本身记入，继续递归。若这些记录均在同一有限表 $L$ 内，`uniform_original`、`uniform_repaired` 也给出上述等价，不限制 $U$ 的极性。无限多个原子和任意深度的即时模态可以共用一张表。例如 $\{p_n\to O_1U(q,r):n\in\mathbb N\}$ 只需记录 $U(q,r)$。反过来，$\{X^n\neg p:n\in\mathbb N\}$ 满足 §3.1 的前提要求，却没有这样的有限表。

`observable_truth` 在 [Canonical](../../src/Canonical.lean) 的同一公平历史模型中证明所有通过这一检查的公式都与典范赋值同值。即时模态仍用全部典范关系，只有下一步与直到需要查表。于是一个起点就同时兑现所有前提。

## 4　标准时间的非紧致性及逐个时限的证明

令 $D=\{X^n\neg p:n\ge0\}$，$Fp=U(p,\top)$。在同一历史上，$D$ 已逐点排除所有可能的终点，所以 $D\models_i\neg Fp$。任取有限部分，把 $p$ 安排在所检查的最后一步之后首次为真，就得到单条历史的反模型。另取 $D'=D\cup\{Fp\lor q\}$，其中 $q$ 是另一个原子，则 $D'\models_i q$。同一延迟构造让 $q$ 始终为假，仍满足 $D'$ 的任意指定有限部分。两组完整前提都可让 $p$ 永假、$q$ 永真而满足。见 `Delay.jointly_satisfiable`、`Delay.negative_query`、`Delay.positive_hypothesis`。两个例子分别只放宽 §3.1 的结论条件、前提条件。

上述时间反例有直接先例。Pedersen、Slavkovik 与 Smets [2023 年《Detecting bots with temporal logic》定理 1](https://doi.org/10.1007/s11229-023-04264-6) 以 $X^n p$ 和 $\neg Gp$ 说明 TNL 非紧致。此处在单主体两类框架中核实了可满足前提下的局部推论。非紧致性不推翻只针对有效式的完备性。

若只在合乎 §3.1 要求的前提外另加一项正的 $U(a,b)$，还可将它逐个时限处理。置 $S_0=a,\ S_{n+1}=b\land XS_n$。要求 $a,b$ 内的 $U$ 均负出现，$q$ 内均正出现，则

$$
\Gamma\models_+ U(a,b)\to q
\iff
\forall n,\ \Gamma\vdash_+ S_n\to q .
$$

`stage_eval` 和 `until_stages` 核对目标在第 $n$ 步出现且此前守卫成立，允许目标更早出现。`omega_cases` 给出不限制极性的语义分解，再对各项用 §3.1 得 `omega_repaired`。每个 $n$ 可以用不同的有限前提表。这里是可数多份证明，没有给定统一截止步数。

## 5　同一前提集上两种保守性可以分离

取与 $p$ 不同的新原子 $r$，令 $\theta_r=Jr\to Er$，取

$$
\Gamma_* = D\cup\{\theta_r\to\neg Fp\}.
$$

这个前提集可满足。由 $D$ 已在语义上推出 $\neg Fp$，附加前提擦除后也在辅助类上成立于所有满足 $\Gamma_*$ 的点。§2 的语义条件成立，故**所有不含 $J$ 的结论在两类模型上完全一致**。

修订系统证明 $\theta_r$，所以可从附加前提推出 $\neg Fp$。原系统若也能推出它，只需使用有限多个延迟条件。在两条历史的辅助框架中，令 $r$ 在所取历史为真、另一条为假，使零点的 $\theta_r$ 为假。附加前提就为真。把 $p$ 的出现推迟到有限检查之后，$\neg Fp$ 便为假。故原系统没有这份推导。见 `Separation.satisfiable`、`Separation.semantic_agreement`、`Separation.syntactic_difference`。从已有陈述构造理论时，语义相同并不保证能从相同的有限材料取得证明。

## 复核范围

`Consequence.lean` 直接导入 [Fine](../../src/Fine.lean)。有限判定调用其已证接口。强完备性的证明使用 [Repair](../../src/Repair.lean) 的布尔延拓和 [Canonical](../../src/Canonical.lean) 的时间回取或公平历史。未假定任意双主体语言的完备性。Lean 4.8.0 开启警告即错误，65 项命名定理逐项审计，6 项无公理依赖，其余仅涉及 `Classical.choice`、`propext`、`Quot.sound` 的子集。结果按 [v3 版本记录](https://arxiv.org/abs/2510.22175) 核对，未作首证归属判断。
