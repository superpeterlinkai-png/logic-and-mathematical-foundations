# 去掉加法正性后的多项式半连接

[Lean 声明](../../src/Split.lean) · [正存在查询的判据](Guarded.md) · [单元组多项式分解](Polynomial.md) · [正交换幺半群的对称分配](Symmetry.md)

[Kolaitis 第 2 版定义 1，第 8 页](https://arxiv.org/pdf/2603.00448v2#page=8)从正交换幺半群出发。这里有意放宽加法正性，原样保留 P1–P4 及典范预序 $a\sqsubseteq b\iff\exists c\ (a+c=b)$。仍取有 $0,1$ 的交换半环，非空有限数据域，全体赋值上的表，允许空列集。逐项多项式性指固定数据域、列模式和输出行后，存在一个半环多项式覆盖这个形状下的全部输入。允许任意系数和各形状不同的多项式。

**分类定理。** 存在满足 P1–P4 的逐项多项式半连接，当且仅当

$$K\ \cong\ L\times R,$$

其中 $L$ 是有界分配格，$R$ 是有单位元的交换环，两个因子都允许平凡。若另要求左右两侧在每个共同列纤维内独立置换行时，输出随左行置换，则还须且只须每个正整数 $n$ 在半环中都能除尽 $1$，即存在 $c$ 满足 $nc=1$。此处 $nc$ 表示 $n$ 个 $c$ 相加。有限半环上，这一额外要求排除非平凡的环因子。

[Guarded](Guarded.md) 的正存在查询仍只能统一表达格上的通常半连接。差别在非零元素也可能满足 $b\sqsubseteq0$。这时 P2 允许零左行输出非零值，而原子保护对输出行的来源还有语法要求。

## 一　从单元组取出两个因子

沿用 [Guarded 的 `scalar`](../../src/Guarded.lean)，在单元素域上取左二元、右一元关系，右列与左表第一列相同。记两行注记为 $a,b$，唯一输出为 $p(a,b)$。多项式性、P2 和 P4 给出

$$
p\text{ 是多项式},\qquad
p(0,b)\sqsubseteq0,\qquad
b\sqsubseteq a\ \Longrightarrow\ p(a,b)=b.
$$

这里最后一个条件给出 $p(a,0)=0$。令 $u=p(0,1)$，由 P2 取 $v$ 使 $u+v=0$，令 $e=1+v$。于是 $e+u=1$。以下从这三个元素推出分解，整个过程中不使用一般的加法消去律。

### 1. 格分量的单位元

由 [`splitLeft`](../../src/Polynomial.lean) 得 $p(a,1)=u+a f(a,1)$，其中 $f$ 为多项式。若 $1\sqsubseteq a$，两边加 $v$ 便有 $a f(a,1)=e$。特别地 $f(1,1)=e$。对任意 $x$，多项式的单调性给出 $f(1+x,1)=e+t$。故

$$e=(1+x)(e+t)=e+xe+(1+x)t.$$

先取 $x=1$，得到 $e+e+d=e$。设 $k=e+d$。有 $e+k=e$，所以 $k+k=(e+k)+d=k$。因 $1+v+d=k$，可将 $a=k$ 代入 $a f(a,1)=e$。加法幂等的 $k$ 乘任意元素仍加法幂等，故 $e+e=e$。回到上一个等式，给两边再加 $xe$，即得 $ex+e=e$。这一段是 `force_top`。

### 2. 乘法幂等性

若 $c+d=0$，则 $ec+ed=0$。又 $ec+ec=ec$，故 $ec=ec+(ec+ed)=0$。这说明 $e$ 消去所有加法可逆元，包括每个 $p(0,b)$。见 `kill`。

再由两次多项式分解和 $p(a,0)=0$ 写成

$$p(a,b)=p(0,b)+abq(a,b).$$

取 $a=b=x$ 并乘 $e$ 得 $ex=ex^2q(x,x)$。由 $ey+e=e$ 乘 $x$ 可知 $exy+ex=ex$。先令 $y=x$ 得 $ex^2+ex=ex$，再将同一吸收式用于 $ex^2q(x,x)$ 得 $ex+ex^2=ex^2$，所以 $ex^2=ex$。见 `force_square`。

### 3. 直积同构

`Parts` 记录 $e+u=1$、$u+v=0$、$ex+e=e$ 和 $ex^2=ex$。已知 $eu=ev=0$，把 $e+u=1$ 分别乘 $e,u$，得到 $e^2=e$、$u^2=u$。因此

$$
x\longmapsto(ex,ux),\qquad (a,b)\longmapsto a+b
$$

在 $K$ 与 $eK\times uK$ 之间互逆。`Slice` 为每个幂等元 $c$ 建立半环 $\{x:cx=x\}$，其中的单位元为 $c$。`Parts.iso` 核对双向映射以及零、单位、加乘的保持。`Parts.lattice` 证明 $eK$ 为格，`Parts.ring` 证明 $ux$ 的加法逆元为 $vx$。`ProductMap.parts` 从任意这样的直积同构反向取出三个元素。

两个因子可以直接从加法识别。`Parts.left_iff` 证明 $ex=x$ 当且仅当 $x+x=x$，`Parts.right_iff` 证明 $ux=x$ 当且仅当 $x$ 有加法逆元。`Parts.unique` 证明选出的 $e,u,v$ 唯一。

## 二　在每个纤维上构造一个解

取列嵌入 $i:Z\hookrightarrow X$ 和 $j:Z\hookrightarrow Y$，左右输入记为 $F,G$，边际记为 $A=\pi_iF$、$B=\pi_jG$。对每个共同列赋值 $z$，取一行 $x_z$ 满足 $x_z|_i=z$。可以把左侧私有列都填成域中一个固定值。选择在看到注记前完成，左表全零时也有这样的赋值。定义

$$
S(F,G)(x)=eF(x)B(z)+uF(x)+[x=x_z]\bigl(uB(z)+vA(z)\bigr),
\qquad z=x|_i .
$$

方括号是真时为 $1$、假时为 $0$ 的系数。格分量给通常半连接，环分量先保留左表，再把右总量与左总量之差加在指定行。`extend`、`cut_extend` 和 `proj_deposit` 证明每个纤维恰有一处收到这项改动。`Parts.polynomial` 证明所有输出逐项为多项式。

`Parts.project_build` 把输出投影化为

$$\pi_i S(F,G)(z)=eA(z)B(z)+uB(z).$$

考察 P1 时，相容给出 $A=B$，差额消失。因 $F(x)\sqsubseteq A(z)$，有 $eF(x)B(z)=eF(x)$，两部分加回 $F(x)$。P2 由格分量的交不超过左行、环分量的差额有加法逆元得到。投影式中 $eAB$ 不超过 $eB$，故 P3 成立。若 $B\sqsubseteq A$，则 $eAB=eB$，投影式给出 P4。见 `Parts.p1` 至 `Parts.p4` 和 `Parts.laws`。

`exists_polynomial_iff` 把构造与第一节接起来。它只断言存在逐项多项式操作，未把指定数据值或注记系数当成保护语言的常量。

## 三　哪些部分是所有操作共有的

设 $S$ 已满足四条条件及逐项多项式性。多项式运算在直积上逐分量求值。`Component.respects` 证明只要每个输入格位的某个分量相同，输出的这个分量就相同。`Component.induced` 将该分量单独作为半环，`Component.laws`、`Component.polynomial` 证明所得操作仍满足四条条件及逐项多项式性。格分量于是适用 [Guarded 的逐行唯一性](../../src/Guarded.lean)。

| 对所有解成立的等式 | Lean 声明 |
| --- | --- |
| $eS(F,G)(x)=eF(x)B(x\vert_i)$ | `Parts.forced_component` |
| $\pi_i S(F,G)=eAB+uB$ | `Parts.forced_total` |
| $p(a,b)=eab+ub$ | `Parts.forced_scalar` |
| $p(0,1)=u$ | `Parts.scalar_unit` |

环上的典范预序使任意两个元素相互可达。P2、P3 自动成立，P4 要求每组输出总量恒等于右总量。P1 的条件也可明确写出。若两表在共同列的边际相等，先把每个左行的量放在一个与之相容的指定右行上，得到左边际正确的联合表。用目标右表减去当前右边际，差额在每个共同列纤维的和都是零。再将这份差额逐行放在相容的指定左行上，右边际就得到修正，左边际不变。这是 `graph_row`、`graph_col` 和 `ring_consistent_iff` 的构造。`Parts.consistent_iff` 将环的见证与格的见证加起来，证明整个直积上也有相容当且仅当 $A=B$。

因此，取环上的任意逐项多项式族 $Q$，只要求

$$\pi_iQ(F,G)=B,\qquad A=B\ \Longrightarrow\ Q(F,G)=F.$$

第二条的前提是两张边际表相等，允许操作读取其他纤维。`Parts.merge` 让格分量按通常半连接运算，环分量按 $Q$ 运算。`Parts.classify` 和 `classify_all` 证明所得恰为全部解。`Parts.merge_induced`、`Parts.induced_merge` 给出分别取分量与合并分量的两条逆映射定律。

对于满足四条条件且逐项多项式的给定操作，`definable_iff_scalar_zero` 和 `definable_iff_left_zeros` 还把可由保护查询表达这一条件化为一次测试 $p(0,1)=0$。它等价于对所有输入，逐行保持左侧的零注记。由 $p(0,1)=u$，测试恰好检测环因子是否平凡。

## 四　从任意多项式族取得全部解

上一节的环分量还附有两个条件。可以从任意环多项式族 $P$ 出发，同时满足它们。对每个投影 $i$ 选择固定权重 $w_i(x)$，要求每个纤维的权重和为 $1$。指定行权为 $1$、其余行权为零总是可行。定义把表 $F$ 的边际调整为目标 $T$ 的运算

$$
C_i(F,T)(x)=F(x)+w_i(x)\bigl(T(z)-(\pi_iF)(z)\bigr),\qquad z=x|_i .
$$

`align_project` 给出 $\pi_i C_i(F,T)=T$。`align_fixed` 给出 $C_i(F,\pi_i F)=F$。再令

$$
G'=C_j(G,A),\qquad
H=P(F,G)+F-P(F,G'),\qquad
Q(F,G)=C_i(H,B).
$$

最后一步保证 $\pi_i Q=B$。若 $A=B$，便有 $G'=G$、$H=F$，故 $Q=F$。若 $P$ 本来已满足两条要求，则 $\pi_jG'=A$ 蕴涵 $P(F,G')=F$，从而 $H=P(F,G)$，最后一次调整也不改变 $H$。所以这一构造恰好覆盖所有合法的环分量。`substitute` 证明多项式代入仍是多项式，`normalize_rules`、`normalize_fixed`、`normalize_poly` 和 `Parts.parametrize` 给出完整结论。减法只用于环分量，在代码中以乘上 $-1$ 处理。

## 五　置换等变性与有限半环

`Equivariant` 允许两表各自在每个共同列纤维内独立置换任意赋值，输出随左表置换。这类置换固定共同列的值。统一重命名数据域元素有时也会改变共同列的值，两种要求的作用范围不同。`Parts.weighted` 只要各纤维内的权重和为 $1$ 就满足四条条件。若权重在每个纤维上恒定，就满足上述置换条件。

**必要性。** 取有 $n>0$ 个元素的域，左表只有一列，全部行注记为 $1$。右表没有列，唯一的空赋值注记为 $1$，两表没有共享列。每个左行都可以与任何其他左行对换，输出只能有一个共同值 $c$。因为 $1\sqsubseteq n1$，P4 强制 $nc=1$。`Equivariant.divisible` 只需四条条件中的 P4 和置换假设。`indexes_sum` 与 `numbered_sum` 核对了实际赋值枚举的计数。

**充分性。** 每个有 $n$ 行的纤维都取满足 $nc=1$ 的同一权重 $c$。`average`、`Parts.average_equivariant` 和 `exists_equivariant_iff` 给出所需解。`divisible_iff_units` 证明此条件等价于每个正整数倍的 $1$ 都乘法可逆。若还要覆盖全部等变解，在环分量上从任意等变多项式族出发，用上节公式和平均权重进行调整。`Parts.parametrize_equivariant` 证明这个构造的双向结论。

**有限情形。** 若 $K$ 有限，则 $0,u,2u,\ldots$ 中有两项相等。在环分量中可以消去相同部分，故有某个正整数 $n$ 使 $nu=0$。再取 $nc=1$，便有 $u=u(nc)=(nu)c=0$。`Parts.no_period` 和 `finite_equivariant_iff` 复用 [`Symmetry.Positive.collision`](../../src/Symmetry.lean) 的有限序列重复值引理，后者不依赖加法正性。因此有限半环的置换等变多项式解存在当且仅当半环是有界分配格，且解唯一。

## 六　一个实际反例与文献位置

取二元域 $\mathbb F_2$。左表为两行全零的一元表，右表没有列，空赋值的注记为 $1$。因 $1+1=0$，有 $1\sqsubseteq0$，P4 要求输出总量为 $1$。指定第一行为接收位置便得 $(1,0)$，见 `bit_rows`。若交换两左行后输出须不变，则 $c+c=1$，在 $\mathbb F_2$ 无解。`bit_separation` 对这一具体半环同时证明存在逐项多项式解、不存在统一正存在保护查询解、不存在满足置换要求的解。最后一个否证无须预设多项式性。

[Bandelt 与 Petrich，1982，*Subdirect products of rings and distributive lattices*，第 155–171 页](https://doi.org/10.1017/S0013091500016643)研究环和分配格的次直积，并讨论何时得到整个直积，见第 160 页推论 2 及后文例 2。[Mukhopadhyay，2001，第 540 页定理 2.2](https://citeseerx.ist.psu.edu/document?doi=bf5d27171205a1c2be59dcfba7766a6df45da69a&repid=rep1&type=pdf#page=2)给出加法逆半环（inversive semiring）分解为环与加法幂等半环次直积的判据。次直积只要求两个投影分别满射。这里由半连接的单元组多项式直接取得互补的 $e,u$，映射 $(a,b)\mapsto a+b$ 保证所有坐标对都实现。这个推广超出原文正幺半群的范围。

另有一个更直接的已知分裂定理。[Il’in，2012，命题 2.9](https://www.mathnet.ru/links/b0df6abd437f25b663f87234fcdd6a31/smj2305.pdf#page=8) 说明，若除去可加逆元理想后所得商半环是 zeroic，则原半环分裂为环与该商的直和。格半环显然满足这一吸收条件。分解本身已有先例。本篇关注从半连接四律推出系数、分量与全部解，见[文献核对](Priority.md)。[扩大数据域](Domain.md) 另给出一种不依赖次直积分解的正性证明和零扩张判据。
