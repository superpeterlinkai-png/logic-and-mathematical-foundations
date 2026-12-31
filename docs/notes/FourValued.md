# 四值命题逻辑中的有限原子消去与后承判定

[FourValued.lean](../../src/FourValued.lean) · Lean 4.8.0 · `Foundations.FourValued`

设 $X$ 是有限原子集。对其中的每个原子，分别决定是否容许它与它的否定同时取指定值。给定公式 $F$，可以构造一个不含 $X$ 的公式 $E_XF$。**对任意不含 $X$ 的结论 $G$，原约束下的 $F$ 推出 $G$，当且仅当四值语义下的 $E_XF$ 推出 $G$。** 构造 $E_XF$ 无须预先给出 $G$。

`forget_iff` 证明这一断言。`check_visible_iff` 将它与可运行的判定过程连接起来。判定过程在有效时给出语义后承的证明，在无效时给出反赋值及其满足前件、未满足后件的证明。

## 1　语言和语义

原子集 $A$ 可以无限。赋值 $v$ 给每个原子 $a$ 分配两个彼此独立的布尔位 $v^+(a)$、$v^-(a)$。记 $H_v(F)$ 为公式 $F$ 的正位等于 1。负位由 $H_v(\neg F)$ 给出。

| 正位 | 负位 | Lean 中的值 | 取指定值 | 局部一致 |
|---|---|---|---|---|
| 1 | 0 | `yes` | 是 | 是 |
| 0 | 1 | `no` | 否 | 是 |
| 1 | 1 | `both` | 是 | 否 |
| 0 | 0 | `gap` | 否 | 是 |

正文字 $a$ 和负文字 $\neg a$ 分别读取这两个位。合取的正位是两支正位的合取，析取的正位是两支正位的析取。否定交换正负位。常项 $\top,\bot$ 分别取 $(1,0),(0,1)$。`Form` 只存否定范式，`neg` 用德摩根律把否定推到文字上，`neg_neg` 证明连续两次否定恢复原式。

$$
F\models G \quad\Longleftrightarrow\quad
\forall v\, (H_v(F)\to H_v(G)).
$$

这一定义中的箭头属于元语言。公式语言只含上述文字、常项、合取和析取。特别地，$\neg H_v(F)$ 与 $H_v(\neg F)$ 有别。前者说正位为 0，后者说负位为 1。

## 2　从单个原子到有限集

在 $\{0,1\}^2$ 上定义逐位偏序。若每个原子的每一位都只增不减，$H_v(F)$ 一旦成立，增加后仍成立。`monotone` 按公式结构归纳证明了这一点。关键在于负文字本身读取一个独立的位。

### 单原子投影

令 $F[x:=u]$ 表示把 $x$ 和 $\neg x$ 的每次出现分别替换为 $u$ 的正位和负位所指定的真假常项。`holds_subst` 证明这种语法代换与更新赋值一致。设 $m(x)$ 选定 $x$ 的可取值集 $U_x$。

| $m(x)$ | $U_x$ | $E_xF$ 的构造 |
|---|---|---|
| `unrestricted` | 全部四值 | $F[x:=(1,1)]$ |
| `coherent` | 除 $(1,1)$ 以外的三值 | $F[x:=(1,0)]\lor F[x:=(0,1)]$ |

**单原子消去定理**（`project_spec`）

$$
H_v(E_xF)\iff\exists u\in U_x\ H_{v[x:=u]}(F).
$$

若左式成立，取使相应分支成立的极大元便得到见证。反过来，任意可行见证都落在表中至少一个极大元之下。用单调性把它提升到该极大元，原式仍成立。局部一致时只需试两项，原因就在这里。未列入试算的 $(0,0)$ 仍然是允许的赋值。

### 有限消去定理

把 $X$ 枚举成有限表，依次做上述投影。`absent_forget` 证明每个列出的原子都从结果中消失，也没有加入新的原子。令

$$
\mathcal V_{X,m}=\{v\mid \forall x\in X,\ v(x)\in U_x\}.
$$

只对 $X$ 内原子施加约束。若 $G$ 不含 $X$ 的原子，则 `forget_iff` 给出

$$
E_XF\models G\iff
\forall v\in\mathcal V_{X,m}\ (H_v(F)\to H_v(G)).
$$

证明对表长归纳。从左向右，取满足所有约束且使 $F$ 成立的赋值，依次用 `project_intro` 得到每一步的投影成立。从右向左，每次用 `project_spec` 取回一个允许值。更新这个原子后，其他原子的约束保持，且 `unchanged` 保证 $G$ 的正位不变。重复出现的原子沿用同一个 $U_x$，因此无须假定表中元素互异。

两个推论可以直接从定理读出，未另立 Lean 声明。

- **消去次序。** 枚举同一个 $X$ 的两张表给出相互后承的结果。把任一输出代入另一张表的定理作为 $G$ 即可。它不含 $X$，且根据自反性在原约束下由 $F$ 推出。
- **插值。** 令全部取值都允许，且 $F\models G$。消去 $F$ 中所有没有出现在 $G$ 中的原子，得到 $I$。则 $F\models I$ 由投影的引入方向给出，$I\models G$ 由有限消去定理给出。$I$ 的原子只可能来自两边共有的词汇。这里允许 $I$ 使用真假常项。

消去与否定通常不可交换。取 $F=x$，允许四值，则 $E_xF$ 与 $E_x(\neg F)$ 都为 $\top$，而 $\neg E_xF$ 为 $\bot$。投影保留的是指定方向的后承。

## 3　析取三段论的精确条件

记 $D(P,Q)=(P\lor Q)\land\neg P$。固定两个公式时，`ds_fixed` 证明

$$
D(P,Q)\models Q\iff P\land\neg P\models Q.
$$

从左向右，由 $P$ 引入 $P\lor Q$ 即可。从右向左，若析取成立是由于 $Q$ 成立，结论已得。剩下的情况正是 $P$ 和 $\neg P$ 同时成立。因而即使允许冲突，某些固定的 $P,Q$ 仍可使推断有效，例如 $Q=P$。

改为固定赋值 $v$ 和公式 $P$，让 $Q$ 取遍全部公式，`ds_all` 得到

$$
\bigl[\forall Q\,(H_v(D(P,Q))\to H_v(Q))\bigr]
\iff
\neg(H_v(P)\land H_v(\neg P)).
$$

必要性取 $Q=\bot$。充分性由局部一致排除析取的第一支。若从语言删除常项，取所有原子均为 $(1,1)$ 的赋值，每个无常项公式都取指定值，左式成立而右式不成立。这说明必要性证明对语言的要求。

令 $p,q$ 为两个不同原子。`Example.counterexample` 给出 $v(p)=(1,1),v(q)=(0,0)$。两前提成立而结论不成立。更强的结果来自消去 $p$。

| 允许的 $p$ 值 | 消去 $p$ 后的正位条件 | Lean |
|---|---|---|
| 全部四值 | 恒成立。对每个不含 $p$ 的 $G$，有 $D(p,q)\models G$ 当且仅当 $G$ 有效。 | `Example.unrestricted_projection`、`Example.no_extra_conclusion` |
| 排除 $(1,1)$ | 恰为 $H_v(q)$。对 $q$ 的负位不加限制。 | `Example.coherent_projection`、`Example.local_repair` |

在第一行，取 $(1,1)$ 便能满足前提，与 $q$ 无关。在第二行，取 $(1,0)$ 会使 $\neg p$ 不成立，取 $(0,1)$ 时前提化为 $q$。

还可检验联结词的等值代换。定义 $N(P,Q)=\neg(P\lor Q)$。`nor_rewrites` 和 `nor_rewrites_negative` 分别从正负两位证明 $N(N(P,Q),N(P,Q))$ 与 $P\lor Q$ 等值，$N(P,P)$ 与 $\neg P$ 等值。上面的反赋值也反驳等值代换后的推断。

## 4　可执行的后承判定

给原子集提供可判等性即可调用 `decideWithWitness`。`keys` 收集两个公式中实际出现的带符号文字，`uniqueKeys` 去重。`search` 逐个为这些布尔位选值。若有 $k$ 个不同的带符号文字，最多检查 $2^k$ 个叶节点。一次局部一致消去可能复制两份公式树，连续消去时要另外计算这部分开销。

- 若某一叶节点满足前件且不满足后件，`Answer.refuted` 同时返回赋值与两项证明。
- 若全部通过，`same_on_keys` 保证其余位不改变判断。`Answer.valid` 返回语义后承的证明，`checker_iff` 把布尔值与这个命题联系起来。
- `sequent_iff` 对有限前件表和后件表成立。前件全部取指定值时，后件须至少一个取指定值。空前件解释为 $\top$，空后件解释为 $\bot$。
- 用 `check_visible_iff` 先消去再判定时，反赋值直接反驳投影后的后承。要恢复被消去原子的取值，需要倒序应用 `project_spec`。当前检验器没有自动输出这组扩充值。

### 运行检验

在仓库根目录执行 `lean src/FourValued.lean`。以下命令可追加到源文件末尾运行。

```lean
open Foundations.FourValued Foundations.FourValued.Example Foundations.FourValued.Form
#eval bits (decideWithWitness (ds p q) q)
#eval (decideWithWitness (forget (fun _ => .coherent) [false] (ds p q)) q).accepted
#eval (decideWithWitness (premises [p, neg p]) (conclusions [q])).accepted
#eval (decideWithWitness (premises []) (conclusions [p, neg p])).accepted
#eval (decideWithWitness (premises [p]) (conclusions [q, p])).accepted
#eval (decideWithWitness (A := Bool) (premises []) (conclusions [])).accepted
#print axioms Foundations.FourValued.checker_iff
#print axioms Foundations.FourValued.check_visible_iff
```

六次计算依次给出 `some (true, true, false, false)`、`true`、`false`、`false`、`true`、`false`。第一项依次是 $p$ 正位、$p$ 负位、$q$ 正位、$q$ 负位。例子中的原子名用布尔类型编码，`false` 表示 $p$，`true` 表示 $q$。

Lean 4.8.0 单独核查了全部 32 条定理。无外部依赖、占位证明或额外公理。逐条检查内置公理依赖，仅出现 `propext` 与 `Quot.sound`，其中 `checker_iff` 只依赖前者。

## 5　已有研究与结论范围

Stefan Wintein 与 Reinhard Muskens 在 [Interpolation Methods for Dunn Logics and Their Extensions](https://doi.org/10.1007/s11225-017-9720-5) 第 1 节给出四值语义条件，期刊页 1330 的定理 2 和推论 1 给出 FDE 的插值结果，另见[作者存档本](https://repub.eur.nl/pub/99285/REPUB_99285-OA.pdf)。这里采用否定范式上的逐位单调性，固定消去集后一次构造适用于全部剩余结论的公式，并容许逐原子限制取值。一般插值性质已有证明，此处不作首创性主张。

[公开的 FDE 序列演算形式化](https://github.com/cyborg-garden/fde-lean#readme) 在 README 的 Status 一节区分了命题层面的可判定性和可执行搜索。本文的构造给出可执行的语义判定及反赋值。结论限于上述语言和指定值语义，不涉及 G3 演算推导树的生成，也没有证明不同形式化之间的翻译定理。该来源核对到公开说明。

含相干蕴涵的语言另有判定问题。Søren Brinck Knudstorp 在 [Undecidability in Relevant Logic](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/undecidability-in-relevant-logic/F61C7EA94D6F6D471607E78694B5A4FD) 第 1 节回顾了半格相干逻辑 $S$ 可判定的猜想。只含相干蕴涵与合取的片段可判定。加入析取后，论文以铺砌问题归约证明 $S$ 不可判定（定理 6.2）。若每个无效式都有有限反模型，便能同时枚举证明和有限反模型，从而得到判定法。故该系统也没有有限模型性质（推论 6.3）。论文于 2026 年 11 月 25 日在线发表，另见[预印本](https://arxiv.org/abs/2605.29880)。四值检验器的终止证明只适用于第 1 节所列语言。
