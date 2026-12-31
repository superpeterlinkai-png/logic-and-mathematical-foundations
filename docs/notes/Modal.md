# 受限赋值下的模态对应与有限判定

[Modal.lean](../../src/Modal.lean) · `Foundations.Modal` · Lean 4.8.0

**摘要**　固定集合 $H$ 上的划分、一个标记子集 $I$ 和映射 $d:H\to D$。只考虑可写成 $d^{-1}(P)$ 的赋值。若每个包含 $I$ 的此类赋值都包含一个完整的划分块，则存在同一个非空块，包含在所有这些赋值中。其充要条件是某个非空块在 $d$ 下的像包含于 $d(I)$。证明可直接构造这一公共见证，并给出有限表上的判定算法。将 $I$ 改为任意非空子集，还可用单点集刻画这一性质。

## 1　语义与两个对应条件

`Scene W A` 给定谓词 `available`、`right` 和映射 `answer`。记它们分别为 $H\subseteq W$、$R\subseteq W$ 和 $a:W\to A$。取 $I=H\cap R$。下文把 $a,d$ 限制在 $H$ 上使用，令

$$
C_w=\{z\in H:a(z)=a(w)\}, \qquad w\in H.
$$

所有 $C_w$ 均非空。$A$ 中没有原像的元素不产生划分块。对谓词 $p$ 也用同一字母表示其真集。

| `Scene` 声明 | 语义 | 记号 |
|---|---|---|
| `Possible p` | $H\cap p\ne\varnothing$ | $\Diamond p$ |
| `Required p` | $I\subseteq p$ | $[I]p$ |
| `Ensures w p` | $C_w\subseteq p$ | $[a]p(w)$ |
| `CanEnsure p` | $\exists w\in H,\ C_w\subseteq p$ | $\Diamond[a]p$ |
| `ByAnswer p` | $\forall w\in H\cap p,\ C_w\subseteq p$ | $H\cap p$ 为若干块的并 |

**命题 1**　`weak_iff` 与 `strong_iff` 分别刻画两个模式对全部谓词的有效性。

$$
\begin{aligned}
(\forall p,\ [I]p\to\Diamond p)&\iff I\ne\varnothing,\\
(\forall p,\ [I]p\to\Diamond[a]p)&\iff
     \exists w\in H,\ C_w\subseteq I .
\end{aligned}
$$

证明两式的必要性，只需代入 $p=R$。充分性由包含关系的传递性得到。若 $I=\varnothing$，则两个模式都在空谓词处失败，即使 $H$ 本身也是空集。

由 $w\in C_w$ 得 $\Diamond[a]p\to\Diamond p$，见 `ensure_possible`。若 $H\cap p$ 是若干块的并，两个模态在 $p$ 上等价，见 `byAnswer_iff`。等价关系的对称性保证补集也满足该条件，见 `byAnswer_compl`。若 $a|_H$ 单射，则所有块都是单点，`distinct_answers` 得到任意 $p$ 上的等价。

## 2　逆像赋值与公共见证

令 $d:W\to D$。`ValidFor d` 表示

$$
V_I(d)\;:\!\iff\;
\forall P\subseteq D,\quad
I\subseteq d^{-1}(P)\implies
\exists w\in H,\ C_w\subseteq d^{-1}(P).
$$

**定理 2**　下列条件等价，见 `description_iff` 与 `uniform_iff`。

1. $V_I(d)$ 成立。
2. 存在 $w\in H$ 使 $d(C_w)\subseteq d(I)$。
3. 存在 $w\in H$，对每个 $P\subseteq D$，只要 $I\subseteq d^{-1}(P)$，就有 $C_w\subseteq d^{-1}(P)$。

**证明**　`GoodDescription d` 定义 $d(I)$。条件 1 可以直接取 $P=d(I)$，从而得到条件 2。固定这个 $w$。给定 $z\in C_w$，由条件 2 取 $y\in I$ 满足 $d(y)=d(z)$。若 $I\subseteq d^{-1}(P)$，则 $d(y)\in P$，故 $d(z)\in P$。这证明了条件 3。条件 3 直接蕴含条件 1。

这里将 $\forall P\,\exists w$ 加强到 $\exists w\,\forall P$ 的根据是所有允许的、包含 $I$ 的真集有一个最小元 $d^{-1}(d(I))\cap H$。若对 $P$ 再加句法限制，就须另证这个最小元仍能表示。

令 $d=a$，每个 $C_w$ 的像都是单点。只要 $I$ 非空，取 $w\in I$ 即可。令 $d=\mathrm{id}$，第二项恰好要求 $I$ 包含完整非空块。因此

$$
V_I(a)\iff I\ne\varnothing,\qquad
V_I(\mathrm{id})\iff\exists w\in H,\ C_w\subseteq I .
$$

这两式分别对应 `answer_iff`、`full_iff`。

## 3　映射与标记子集的变化

**命题 3**　若 $d(y)=d(z)$ 蕴含 $e(y)=e(z)$ 对所有 $y,z\in H$ 成立，则 $V_I(d)\to V_I(e)$。在定理 2 的证明中保持 $w,y,z$ 不变，将像相等的条件换为 $e(y)=e(z)$ 即可。`kernel_mono` 只比较两个映射在 $H$ 上的核关系。`coarsen` 给出 $e=f\circ d$ 的特例。两核关系在 $H$ 上相等时，双向使用命题 3 即得等价。

**定理 4**　固定 $H,a,d$，允许 $R$ 任意变化。`all_marks_iff` 证明

$$
\bigl(\forall I\subseteq H,\ I\ne\varnothing\implies V_I(d)\bigr)
\iff
\forall x\in H,\ \exists w\in H,\ C_w\subseteq d^{-1}(\{d(x)\}).
$$

**证明**　必要性取 $I=\{x\}$。充分性从 $I$ 取任意 $x$，再选出右式中的块 $C_w$。于是 $d(C_w)\subseteq\{d(x)\}\subseteq d(I)$。由定理 2 即得结论。一般情形下 $w$ 无须等于 $x$，只须 $C_w$ 落在对应的 $d$ 纤维中。

## 4　四点反模型与有限表判定

令 $W=H=\{0,1\}^2$，$a=\pi_1$。两个块为 $\{(0,0),(0,1)\}$ 和 $\{(1,0),(1,1)\}$。`Square.singleton` 取 $I=\{(0,1)\}$，`Square.stripe` 取 $I=\{0\}\times\{0,1\}$。

| $I$ | $d$ | $d(I)$ | $V_I(d)$ |
|---|---|---|---|
| 单点 | $\pi_1$ | $\{0\}$ | 真 |
| 单点 | $\pi_2$ | $\{1\}$ | 假 |
| 单点 | $\mathrm{id}$ | $\{(0,1)\}$ | 假 |
| 整块 | $\mathrm{id}$ | $\{0\}\times\{0,1\}$ | 真 |

单点模型取 $p(x,y)\iff y=1$。此时 $[I]p$ 与 $\Diamond p$ 均真，但每个块都含有第二坐标为零的点，故 $\Diamond[a]p$ 为假。`Square.separation` 同时给出命题 3 逆向的反例，取 $d=\mathrm{id}$、$e=\pi_1$ 即可。

`checkTable rows ok act d` 按定理 2 的第二项搜索。遍历候选 $w$，对每个与它同块的 $z$，检查是否存在标记行 $y$ 满足 $d(y)=d(z)$。若比较与函数求值为常数时间，含 $n$ 行的表至多需要 $O(n^3)$ 时间。无须枚举 $D$ 的幂集。

`checkTable_spec` 要求行表成员集恰为 $H$，`ok` 在表内与 $R$ 等价，且 $A,D$ 可判等。允许重复行。表为空时返回假。`Square.tests_result` 在内核中核对上表四项输出 `[true, false, false, true]`。`Square.second_invalid` 另证覆盖性与标记正确性，并由 `checkTable_spec` 推出第二项的否定。

## 5　论文、实现与开放问题

- **模态框架。** van Berkel 与 Lyon，[DEON 2020/2021，57–76 页](https://iccl.inf.tu-dresden.de/web/Inproceedings3295)，[论文 §2–3](https://iccl.inf.tu-dresden.de/w/images/8/85/The_Varieties_of_Ought-implies-Can_and_Deontic_STIT_Logic_-_Kees_van_Berkel%2C_Tim_Lyon.pdf) 给出 OiAP、OiA 及条件 D2–D5。在固定一个等价类 $H$、将标记域限制到 $H$ 内的情形，命题 1 的两个右式对应 D2、D5。D4 要求每个与 $I$ 相交的块都包含于 $I$。D4 与非空条件合用可推出 D5，单独的 D4 允许 $I=\varnothing$。
- **代码。** Paul Meder 的 [Isabelle/HOL 文件](https://github.com/cbenzmueller/LogiKEy/blob/30cdc2ea6f1411d4f1affdeb105c71280635683c/Deontic-Logics/IOL/IO_out2_STIT.thy#L1-L25) 第 3–4、22–24 行以谓词表示赋值，用关系上的全称量词定义 `kcstit`。这里对应的关系为 $z\in C_w$。已核对源码，未运行该 Isabelle 文件。
- **已证结果。** Lyon 与 van Berkel，[JAIR 81（2024），1–40 页](https://arxiv.org/pdf/2402.03148v2#page=25)，定理 23、26 分别证明文中无时态多主体 STIT 证明搜索的正确性与终止性。[推论 27](https://arxiv.org/pdf/2402.03148v2#page=28) 得到可判定性与有限模型性质，涵盖文中有、无划分块数上界的系统。
- **原文的复杂度猜想。** 本库的[机检结果](Complete.md)和[文献比对](PriorArtAudit.md)分别列示。 Rong 与 Ding，[arXiv:2510.22175v3，§4.4 第 19 页](https://arxiv.org/pdf/2510.22175v3#page=19)，给出其离散时间 DTDS 可满足性问题的 `2-EXPSPACE` 上界，并预计可证明 `2-EXPTIME` 完全性。该节未给出相应的时间上界和困难性证明。按 DTDS、作者名及两个复杂度类检索网页和 arXiv 全文，未定位同一语义下的后续解决论文。第 20 页另列完整离散分支时间结构，两种语义的结论需要分开核对。

本模块独立证明逆像赋值的对应条件、公共见证、核关系单调性、任意标记子集判据和有限检查器正确性。有限检查器的输入是给定的表，复杂度估计只涉及这张表。它不覆盖带时态算子的公式可满足性问题。上述工作未主张这些命题的文献首创性。

## 6　复核

在仓库根目录执行 `lean -DwarningAsError=true src/Modal.lean`。另将 `#eval Foundations.Modal.Square.tests` 追加到标准输入即可复算四项结果。Lean 4.8.0 独立编译通过，19 个公开定理与 3 个私有辅助证明均经 `#print axioms` 检查，无公理依赖。
