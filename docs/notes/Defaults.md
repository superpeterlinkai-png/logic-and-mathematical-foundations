# 有限条件推理的反例规模与 ObjectRank 复杂度

[Defaults.lean](../../src/Defaults.lean) · Lean 4.8.0 · `Foundations.Defaults`

设 $G$ 是有限集，$D$ 是有限条件规则集，分别有 $g$ 行和 $d$ 条规则。给定 $G$ 上各规则前后件的真值表，如何判定 $D$ 的有效性，如何求给定条件式在背景相对的理性闭包中是否成立？本文先给出轮数的精确界，再在逐项读取布尔表的计算模型下给出时间界。最后考察将最低秩条件改为严格比例条件后，谨慎单调性的反例在哪些基数上存在。

## 文献与问题范围

Carr、Leisegang、Meyer、Obiedkov，[Rational Inference in Formal Concept Analysis](https://doi.org/10.1007/978-3-032-03364-2_21)，CONCEPTS 2025，325–341 页。下文按 [arXiv v1](https://arxiv.org/pdf/2504.16938v1) 内页定位。第 4 页列出谨慎单调性和理性单调性。第 7–11 页的定义 5、7、8 及算法 3 给出偏好语义、秩、$\Delta$ 有效性和 ObjectRank。第 14 页定义 10 用所得的秩定义背景相对的理性闭包。第 15 页第 7 节把该闭包的复杂度列为后续研究方向。

**版本补记。** [会议稿第 11–12 页](https://iccl.inf.tu-dresden.de/w/images/f/f0/Rational-inference-in-fca.pdf#page=11)已改用相容性并给出多项式时间上界。两种条件在有空前件时有别。后续的复杂度分类、输入编码及约化见 [ContextRank](ContextRank.md)。

本文固定前件、后件和单个查询的外延均逐项给出。显式输入的结果如下。时间分析采用确定性的单位代价 RAM，每次探查一个布尔值，下标与计数器各占一个字。算法没有预建索引，计时包含初始化。

| 问题 | 结论 | 验证范围 |
| --- | --- | --- |
| 检查全部非空规则子集的有效性 | 等价于至多 $\min(g,d)$ 轮后规则表为空 | `minRounds`、`check_iff` |
| 最坏轮数 | $g=d=n$ 时存在恰需 $n$ 轮的族 | `chainLength`、`chainValid` |
| 有效性判定的确定性最坏时间 | $\Theta(gd)$，$g,d\ge1$ | `columns` 机检逻辑归约，算法及探查界见下文 |
| 保证有效时，单次闭包查询的确定性最坏时间 | $\Theta(gd)$，$g\ge2,d\ge1$ | `rows` 机检逻辑归约，算法及探查界见下文 |

这些结论针对上述输入表示。公式求值、压缩表示、预处理后多次查询、按机器字成批读取真值时所需的时间另计。这里没有对研究优先权作判断。

## 1　有效性与规则消去

对每条规则 $j$，记前件、后件为 $P_j,Q_j:G\to\{0,1\}$。设

$$
H(E,x)\iff \forall j\in E,\ P_j(x)\to Q_j(x).
$$

定义 8 的条件为

$$
\forall\varnothing\ne E\subseteq D,\quad
\exists x\in G,\quad H(E,x)\land\exists j\in E,\ P_j(x).
$$

`ObjectRank.Valid` 用列表表示有限族，`Within` 按成员关系表达包含。重复同一规则或重排规则都不影响这个条件。单条规则有效当且仅当存在同一行使它的前后件都真，见 `single`。

从 $(G_0,D_0)=(G,D)$ 出发。第 $i$ 轮先同时取出所有满足 $H(D_i,x)$ 的行，得到 $R_i$。随后消去在 $R_i$ 中有前件见证的规则，即

$$
G_{i+1}=G_i\setminus R_i,\qquad
D_{i+1}=\{j\in D_i:\forall x\in R_i,\ \neg P_j(x)\}.
$$

`nextRows` 与 `nextRules` 计算这两个剩余表，`residual` 迭代指定轮数并在规则表为空时停止。有效性的双向证明有两个关键步骤。

1. 若当前表有效，对任一非空的 $E\subseteq D_{i+1}$，它原有的见证仍在 $G_{i+1}$。若见证已进入 $R_i$，它触发的那条规则也已消去，与该规则属于 $E$ 矛盾。于是有效性保持。只要规则表非空，取 $E=D_i$ 就得到本轮至少取出一行并消去一条规则。对应 `avoid`、`remains`、`rowsDecrease`、`decreases`。
2. 反过来，若有限轮后规则表为空，任取原表中的非空子族 $E$，考虑第一次消去其中某条规则的那一轮。该轮取出的触发此规则的行满足当轮所有规则的实质蕴涵。此时 $E$ 的成员还全部在内，这一行正是所求见证。对应 `validOfExhaust`。

所以 `minRounds` 给出

$$
\mathrm{Valid}(G,D)\iff\mathrm{residual}(\min(g,d),G,D)=[\,].
$$

令 $G=\{0,\ldots,n-1\}$，第 $i$ 条规则为 $(x\ge i)\sim(x=i)$。初始只有第 0 行满足全部实质蕴涵，它只触发第 0 条规则。删去这两项后所有下标平移一位即可得到同一形式。更一般地，`chainLength` 对任意起点和轮数 $r$ 证明剩余条数为 $\max(n-r,0)$，`chainValid` 证明整个族有效。

## 2　显式真值表上的紧确时间界

### 2.1　上界

源码里的列表判定器逐轮重扫剩余表。正的 $g,d$ 下，每轮最多用 $O(gd)$ 时间，轮数上界给出 $O(gd\min(g,d))$。以下用计数器实现相同的同步更新，给出更小的时间上界。计数器实现及其运行代价在此作纸面证明。

给每个未取出的行维护

$$
c_i(x)=\#\{j\in D_i:P_j(x)=1,\ Q_j(x)=0\}.
$$

初始全表扫描一次，计算所有 $c_0(x)$，把计数为零的行放进第一批。以后按如下顺序处理每批。

1. 给本批所有行标上当前秩。逐行扫描所有前件列，将仍有效且在本批触发的规则标记一次，汇集成本批的待删列。
2. 对每个待删列，扫描尚未取出的行，把该列造成的每个违反计数减一。计数刚降为零的行只进入下一批。计数为零时，该行不可能还违反任何未处理的列。
3. 若仍有规则且下一批为空，则已无法推进，有效性失败。若没有规则剩余，把尚未分秩的所有行置于下一秩。初始规则表为空时全部行直接取秩零。

归纳不变量是每批开始时计数恰好等于上式，零计数行构成 $R_i$。在一批全部规则处理完以前不提前触发下一批，故所得分秩与算法 3 相同。每行至多进入一批，每列至多被删除一次。扫描行的总开销至多 $gd$，扫描列的总开销也至多 $gd$。初始化、队列、标记和剩余表维护共需 $O(gd+g+d)$ 时间，除输入外只需 $O(g+d)$ 个字。

对单个查询 $A\sim B$，再扫描所有行一次，保留满足 $A$ 的最小秩以及在此秩上是否存在违反 $B$ 的行。不存在这样的违反行时查询为真，$A$ 为空时也为真。这增加 $O(g)$ 时间。

### 2.2　两种下界

先考虑一个有 $u$ 组、每组 $v$ 个独立布尔项的合取式，每组内部取析取。任一确定性精确算法在最坏情况下都要读取全部 $uv$ 项。对每一组，前 $v-1$ 个首次探查的不同位置均答零，最后一个答一，重复探查给出原答。只要还有一组未读完，已观察的值便可以补成两种不同结果。让各组都至少有一个一可得真，让一个未完成组全为零可得假。

**判定有效性。** 令所有后件恒真，前件矩阵任意。`columns` 证明有效性恰好是

$$
\bigwedge_{j=1}^{d}\ \bigvee_{x\in G}P_j(x).
$$

必要性取每个单元素子族即可。充分性来自任取一列的见证都满足所有实质蕴涵。按列分组给出 $gd$ 次探查的下界。

**输入已保证有效时的查询。** 取特殊行 $z$，令所有 $P_j(z)=1$，各后件恰在 $z$ 为真。其余 $g-1$ 行的前件矩阵完全任意。$z$ 在首轮就消去全部规则，所以每种填法均有效。其余某行处在最低秩当且仅当该行前件全为零。因此

$$
\top\sim (x=z)\quad\Longleftrightarrow\quad
\bigwedge_{x\in G\setminus\{z\}}\ \bigvee_{j=1}^{d}P_j(x).
$$

`rows` 同时证明有效性、首轮规则表清空和这个二秩查询的等价式。结论 $x=z$ 可由单独一列只在 $z$ 为真的属性表示。按行分组给出 $(g-1)d$ 次探查的下界。对于 $g\ge2$，这已经达到 $\Omega(gd)$。该族只需一轮，故最坏时间下界与最多轮数是两个独立结论。

## 3　谨慎单调性与反例的基数

### 3.1　最低秩语义

对 $r:X\to\mathbb N$，记 $M_r(A)$ 为 $A$ 中秩最低的元素集，定义 $A\sim_r B$ 当且仅当 $M_r(A)\subseteq B$。若 $M_r(A)\cap B$ 有一个见证，$M_r(A\cap B)$ 中的每个元素就必在 $M_r(A)$ 中。故由 $A\sim_r C$ 得 $A\cap B\sim_r C$。这是 `rankedRM` 的正存在形式。若已知 $A\sim_r B$ 且 $M_r(A)$ 非空，就得到谨慎单调性 `rankedCM`。

对任意满射 $f:Y\to X$，同时把秩、前件和后件沿 $f$ 拉回，条件式真值不变，见 `copies`。另一方面，`fixedCounts` 在两个点上固定正权重 $1,k$，仅交换秩，就能互换两个互斥结论。权重没有决定秩。

### 3.2　严格比例语义

取整数 $k\ge2$，在有限集上定义

$$
A\sim_k B\quad\Longleftrightarrow\quad k\lvert A\setminus B\rvert<\lvert A\rvert.
$$

当 $A$ 为空时该式为假。固定分母时，任意单调的自然数值大小函数都保持例外集向下封闭，见 `sameBase`。谨慎单调性会改变分母。记 $F(k,n)$ 为存在 $\lvert A\rvert=n$ 的四格表，使 $A\sim_k B$、$A\sim_k C$ 成立而 $A\cap B\sim_k C$ 失败。

**基数判据。** `failureIff` 和 `failureCheck_iff` 分别证明

$$
\begin{aligned}
F(k,n)&\iff \exists m\in\mathbb N,\ km<n\le(k+1)m\\
&\iff n>0\ \land\ n\le(k+1)\left\lfloor\frac{n-1}{k}\right\rfloor .
\end{aligned}
$$

把两种例外数中较大的数记为 $m$。两条前提给出 $km<n$。若结论失败，保留的行数至多为 $km$，剔除的行数至多为 $m$。反向构造取 $B,C$ 皆真者 $n-2m$ 行，仅一项为真者各 $m$ 行，两项均假者零行。由于 $k\ge2$，这是合法的四格表。整数除法判据取满足 $km<n$ 的最大 $m$。

`smallestFailure` 给出最小反例基数 $k+1$。`lastGap` 证明最后一个不能实现反例的基数恰为 $k^2$。在 $n=k^2$ 时，$m\le k-1$，故 $(k+1)m\le k^2-1$。当 $n>k^2$ 时写 $n-1=km+r$，有 $0\le r<k\le m$，因此 $n\le(k+1)m$。

**最佳比例界。** 两个初始例外比例若均严格小于 $1/k$，限制到 $B$ 后违反 $C$ 的比例仍严格小于 $1/(k-1)$，见 `restricted`。保留的行数至少为 $n-m>(k-1)m$，所余例外数至多为 $m$。`sharp` 构造所余比例为 $m/((k-1)m+1)$ 的族。`sharpRational` 直接证明对任一更小的非负有理数 $p/q$，取 $m=p+1$ 就能超过它。证明只用自然数交叉相乘。

## 4　可执行例子

在仓库根目录执行 `lean src/Defaults.lean` 可检查全部证明。以下命令放在同一源文件末尾或与源码一起送入 `lean --stdin`。

```lean
open Foundations.Defaults
open Foundations.Defaults.ObjectRank

#eval [0,10,11,12,20,21,22,100,101].map (failureCheck 10)
#eval [0,1,2,3,4,5].map (fun r => (residual r (segment 0 4) (chain 0 4)).length)
#eval check [0,1] demo
#eval check [0] demo
#eval check ([] : List Nat) []
#eval check (segment 0 50) (chain 0 50)
```

| 表达式 | Lean 4.8.0 实测结果 |
| --- | --- |
| 依次检查九个基数，$k=10$ | `[false, false, true, false, false, true, true, false, true]` |
| 四行链经 0 至 5 轮后的剩余规则数 | `[4, 3, 2, 1, 0, 0]` |
| 两行示例、删去第二行、两个空表、五十行链 | `true`、`false`、`true`、`true` |

源码仅依赖 Lean 4.8.0 自带环境。共 33 个定理，其中 4 个为私有引理。`sameBase`、`fixedCounts`、`rankedCM`、`rankedRM`、`copies` 经 `#print axioms` 核对不依赖公理。算术和列表证明中用到的标准依赖包括 `propext`、`Quot.sound` 和 `Classical.choice`。时间上、下界的计费推导未在 Lean 中形式化。
