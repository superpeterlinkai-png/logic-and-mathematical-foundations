# 历史必然性与时间算子的深度限制

[Flatten.lean](../../src/Flatten.lean) · `Foundations.Flatten` · Lean 4.8.0

给定任一只含布尔运算、历史必然性 $\Box$、下一步 $X$ 和强直到 $U$ 的公式 $f$，可以把可满足性问题归约到

$$
p\ \land\ \Box G\Gamma ,
\qquad
\Gamma ::= q\mid Xq\mid \Box q\mid U(q,r)\mid\neg\Gamma\mid(\Gamma\land\Gamma).
$$

$p,q,r$ 是命题字母。$G$ 从当前时点算起。$U(q,r)$ 以 $q$ 为目标，要求在到达目标之前持续满足 $r$。这沿用 [Rong 与 Ding，v3，第 8 页定义 4(9) 与 UFix](https://arxiv.org/pdf/2510.22175v3#page=8) 的次序，第 5 页的非正式说明将两项对调。

`normal` 证明上式的语法形状。`depth_bound` 和 `nesting_bound` 分别计算嵌套深度。只数 $\Box$ 至多两层，只数 $X,U$ 也至多两层，两类合计至多三层。这里把 $G$ 展成 $\neg U(\neg\Gamma,\top)$。内层的 $\Box$ 直接作用于单个未否定的原子，整个 $\Box q$ 仍可处在否定号下。字母表随输入变化。

## 同一点上的两向构造

设 $r_t$ 是时刻 $t$ 的历史等价关系，并满足 $r_{t+1}\subseteq r_t$。对固定的历史集、关系、历史 $h$ 和时点 $t$，`at_point` 证明

$$
(\exists w\ (r,w),h,t\models \mathrm{flatten}(f))
\quad\Longleftrightarrow\quad
(\exists v\ (r,v),h,t\models f).
$$

两边可以使用不同的赋值。`sat_iff` 把结论移到每个非空主体集的 DTDS 解释系统，保留原来的行动及义务关系。`decide_iff` 在给定有限枚举和相等性判定时证明两个输入的布尔判定结果同真。

`subs` 按先根顺序列出全部子式，保留重复项。每个子式 $a$ 取其第一次出现的位置为编号，编号从零开始，写 $p_a$ 表示对应字母。相同原子在不同位置仍共用一个编号。`recover` 证明按编号可以取回原式，`below` 证明每个子式的全部后代都在表内。公式中原先的字母也重新编号，因此新旧编号相同时不会混用两套赋值。

把 $a$ 的直接子式换成表示它们的字母，所得记为 $D_a$。例如 $D_{\Box b}=\Box p_b$，$D_{U(b,c)}=U(p_b,p_c)$。若 $a$ 是原子，则 $D_a=p_a$。取

$$
\mathrm{flatten}(f)=p_f\land
\Box G\bigwedge_{a\in\mathrm{subs}(f)}(p_a\leftrightarrow D_a).
$$

`record` 在每个点把 $p_a$ 的值取为 $a$ 在原赋值下的真值。`rebuild` 证明按此赋值读 $D_a$ 就得到 $a$ 的真值，因此所有等式处处成立。`forward` 用原式在起点成立这一条件得到 $p_f$。正向无需细分。

反向用 `project` 取回每个原子所对应的值。`flat_iff` 将所有等式的适用范围写成 $s\ge t$ 且 $h\,r_t\,g$ 的点 $(g,s)$。`readback` 在整个范围内对子式归纳，证明 $p_a$ 的值恰是 $a$ 在取回的赋值下的真值。$X$ 与 $U$ 只在 $g$ 上取当前或以后的时点。对于 $\Box b$，设 $g\,r_s\,z$，由 [Recall.lean](../../src/Recall.lean) 的 `past` 得 $g\,r_t\,z$，再由传递性得 $h\,r_t\,z$。于是 $(z,s)$ 也满足各定义等式，可以对 $b$ 使用归纳假设。`backward` 最后在 $(h,t)$ 读回 $p_f$。

## 逐点保可满足性与历史细分等价

固定历史集 $H$ 和关系族 $r$，只要求各 $r_t$ 分别是等价关系。记 $\operatorname{Sat}_{r,h,t}(a)$ 为存在一个赋值使 $a$ 在 $(h,t)$ 成立。`Boundary.memory_iff` 证明

$$
\bigl(\forall t,\ r_{t+1}\subseteq r_t\bigr)
\quad\Longleftrightarrow\quad
\forall f\,\forall t\,\forall h\,
\bigl(\operatorname{Sat}_{r,h,t}(\mathrm{flatten}(f))
\leftrightarrow\operatorname{Sat}_{r,h,t}(f)\bigr).
$$

`at_point` 已给出从左到右的方向。反向只需一个公式 $b=X\neg\Box\top$。`Boundary.impossible` 证明它在每个点都不可满足。对扁平式，`Boundary.test_iff` 得到更精确的逐点结论，只用到起点满足 $h\,r_t\,h$。

$$
\operatorname{Sat}_{r,h,t}(\mathrm{flatten}(b))
\quad\Longleftrightarrow\quad
\exists z\ \bigl(h\,r_{t+1}\,z \land \neg(h\,r_t\,z)\bigr).
$$

设 $C=\{g\mid h\,r_t\,g\}$。右边表示到下一时刻，$h$ 可以通达一条原先在 $C$ 之外的历史。`Boundary.witness` 在 $C$ 外把全部字母都赋假。在 $C$ 内，令 $\top$ 的名字恒真，再逐项解释其余名字。特别地，$\Box\top$ 的名字在 $(g,s)$ 取真，当且仅当 $g$ 在 $s$ 通达的所有历史都属于 $C$。这正是 `inside` 所写的条件。`witness_laws` 验证这些取值满足 $C$ 上的全部定义等式。若 $h$ 在 $t+1$ 通达 $C$ 外的 $z$，那么 $\Box\top$ 的名字在 $(h,t+1)$ 为假，故 $b$ 的名字在 $(h,t)$ 为真。

反过来，若扁平式成立，$b$ 和 $\neg\Box\top$ 的定义等式迫使 $\Box\top$ 的名字在 $(h,t+1)$ 为假。在 $C$ 内任一点，$\top$ 的名字都由其定义等式强制为真。因此必有一条 $t+1$ 可通达的历史落在 $C$ 外。`Boundary.memory_iff_test` 将此逐点结论用于所有 $(h,t)$，得到细分恰好等价于 $\mathrm{flatten}(b)$ 处处不可满足。这里检验的是这套子式命名变换在固定框架上的适用条件。

### 两条历史的实例

`Boundary.merge` 取两条历史，在 $t=0$ 各自成类，从 $t=1$ 起合为一类。`merge_equivalences` 和 `not_memory` 分别核对逐时等价与细分失败。原式 $X\neg\Box\top$ 对任何赋值均为假。扁平化后，在第一条历史上让表示 $\top$ 的字母一直为真，在第二条历史上让它为假。在 $t=0$，外层 $\Box$ 只检查第一条历史，故第二条历史上这个字母无须满足 $\top$ 的定义等式。到 $t=1$ 时，两条历史已经合并，第一条历史上的内层 $\Box p_{\top}$ 便为假。`fake_laws` 检查这一赋值在第一条历史上的全部定义等式，`counterexample` 证明扁平式成立而原式无满足赋值。

## 长度和复杂度

令 $n$ 为 $f$ 的语法树节点数。`law_shape` 把双条件按两个蕴涵展开后，每个等式至多 15 个节点。每项再计一个合取节点，末尾以 5 个节点表示 $\top$。加上 $p_f$ 及外层算子，`linear`、`target_bound` 证明输出及其 [Tableau](../../src/Tableau.lean) 子式表长均至多 $16n+16$。`alphabet` 证明所有实际使用的原子编号都小于 $n$。以二进制写编号时，输出占 $O(n\log(n+1))$ 位。这个位数估计与以下运行时间分析属于纸面论证。显式语法树上至多做 $O(n)$ 次编号查找，每次至多比较 $n$ 个子式，一次结构比较至多线性于原输入位长。即使每次查找重新生成列表，整个变换仍可在多项式时间内完成。

可用两种来源取得这个受限片段的 2-EXPTIME 下界。

1. `knowledge_iff` 和 `knowledge_bound` 将 [Recall](Recall.md) 第 1 节的单主体同步完美回忆语义直接接到上式。外部依据是 Halpern 与 Vardi 1989 [第 226–228 页的交替机编码及推论 4.3(2)](https://www.cs.rice.edu/~vardi/papers/stoc86rj.pdf#page=32)。其第 227 页已经出现外层知识、时间全称和内层知识的组合。交替机接受到可满足性的归约给出困难性。推论 4.3(2) 本身以有效性算法的时间下界表述，不能只凭最坏时间下界推得多项式归约意义下的困难性。该文并未按这里的 `Matrix` 语法陈述结论。
2. `game_iff` 和 `game_bound` 作用于 [Blocks.lean](../../src/Blocks.lean) 的 `encode`，可满足恰对应控制方不可实现。该编码每轮长 $k+1$，用时钟标记每轮起点，在轮内记录控制位的字母到下一轮起点就改记是否停止，与 [Recall.md](Recall.md) 第 2 节的 $k+2$ 相位构造有别。以 $k,m$ 分别表示控制位和回应位数，输入显式列出变量，或先删去未使用的变量并连续重编号。删去控制方不用的位时，旧策略可以直接投影，反向任意补位。删去不用的回应位时，旧策略只需把它们固定为假，新策略扩到原游戏时可忽略这些位。若输入有 $d$ 个公式节点，所得 DTDS 子式表长至多 $16(d(k+25)+k(k+3)+20m+4k+120)+16$。由 [Determinacy](Determinacy.md) 的 `determined`，此处的回避策略等价于控制方无胜策。控制方先手和非空前缀约定可对读 [IJCAI 2024，第 3233–3234 页](https://ijcai.org/proceedings/2024/0358.pdf#page=2)。[De Giacomo 与 Vardi 2015，第 1562 页定理 6](https://www.cs.rice.edu/~vardi/papers/ijcai15b.pdf#page=5) 陈述了困难性，并指出可由交替指数空间机归约，会议稿没有展开这个归约。确定性双指数时间对补封闭，故不可实现性同样困难。

配合 [Tableau.md 第 5 节](Tableau.md) 的时间上界，所示片段在 DTDS 解释系统上的可满足性为 2-EXPTIME 完全。外部下界与逐步计算成本未在此模块中机检。不据此主张优先权。

对子式命名并在全局要求双条件是已有方法。Goranko 与 Vester 的 [《Optimal decision procedures for satisfiability in fragments of alternating-time temporal logics》，命题 3.2，文稿第 8–9 页](https://philarchive.org/archive/GORODP#page=8) 对 `CTL*`、`ATL*` 等语言给出用 $AG$ 约束状态子式名称的构造，对 LTL 用 $G$。本节在 DTDS 中让字母的真值依赖历史和时点，因此也可给包含时间算子的子式命名。`readback` 说明 $\Box G$ 的范围为何足以覆盖日后各次模态量化，`Boundary.counterexample` 检验了细分条件在这一步的作用。

## 复核

`Flatten.lean` 导入 `Encoding`、`Strategy` 与 `Determinacy`。Lean 4.8.0 以 `-DwarningAsError=true` 编译通过。45 个具名定理逐项运行 `#print axioms`，依赖限于 `propext`、`Quot.sound`、`Classical.choice`。以下例子输出 `(7, 112, 3, 2, 4)`，两次出现的原子都使用编号 4。

~~~lean
import Flatten
open Foundations.Recall.BForm Foundations.Encoding Foundations.Flatten

#eval let a := box (next (box (untilF (atom 10240000) (box (atom 10240000)))))
      (nodes a, nodes (flatten a), depth a, depth (flatten a), label a (atom 10240000))
~~~
