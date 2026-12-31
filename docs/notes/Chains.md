# 有限 Łukasiewicz 链上的最小值与支撑测试

[机器证明](../../src/Chains.lean) · [非零输入的多项式判据](../../src/Support.lean) · [多项式与半连接](Polynomial.md)

在四元链 $0<1<2<3$ 上，加法取最大值，乘法取 $x\odot y=\max(0,x+y-3)$。值 $2$ 的平方是 $1$。由 [Support.lean](../../src/Support.lean) 的分类，即使只要求在两个输入都非零时给出最小值，也没有一个多项式能做到。若能对中间乘积取支撑，$\delta(2\odot x)$ 就能判断 $x$ 是否达到 $2$。仅凭 $\delta(x)$ 无法区别 $1$ 和 $2$。这一差别可以在所有有限 Łukasiewicz 链上逐项检验。

## 结果与约定

用 $C_n=\{0,\ldots,n\}$ 表示有 $n+1$ 个值的链。以下数字都是元素的**数值**，乘法单位 $\mathbf 1$ 的数值为 $n$。加法 $x\oplus y=\max(x,y)$，乘法 $x\odot y=\max(0,x+y-n)$，支撑 $\delta(x)$ 在 $x=0$ 时取 $0$，其余情形取 $n$。$n=0$ 时零与单位重合，以下结论包括这一退化情形。

| 用来表达 $\min(x,y)$ 的运算与系数 | 成立的范围 | Lean 声明 |
|---|---|---|
| 只用加乘，任意链内系数 | $n\le 1$ | `meet_polynomial_iff` |
| 加乘与 $\delta(x),\delta(y)$，任意链内系数 | $n\le 2$ | `raw_iff` |
| 对任意中间结果取支撑，系数只取 $0,\mathbf 1$ | $n\le 1$ | `endpoints_iff` |
| 对任意中间结果取支撑，再给一个数值为 $n-1$ 的系数 | 所有 $n$ | `one_extra_suffices` |

这里 $n-1$ 在自然数中作截断减法。最后一行对每个 $n$ 构造一个有限项，项的大小随 $n$ 改变。语言中没有减法、蕴涵、取反或数据次序测试。支撑沿用 [Badia、Kolaitis 与 Noguera，定义 3](https://arxiv.org/pdf/2501.16543#page=7) 的语义。

## 两种只能在短链上成立的判据

`chainRig` 验证交换含幺半环各律。例如，两次相乘无论先算哪边，数值均为 $\max(0,x+y+z-2n)$，其中用到了 $x,z\le n$。典范预序 $x\sqsubseteq y$ 定义为存在 $c$ 使 $x\oplus c=y$。它就是数值序，故反对称，且 $x\oplus\mathbf1=\mathbf1$。见 `below_iff`、`ordered`、`top`。

若多项式在全部输入上给出最小值，它在左输入为零时给零，在 $y\sqsubseteq x$ 时给 $y$。`Polynomial.rigidity` 迫使每个值的乘法平方等于自身。`square_iff` 表明恰好两个端点满足这个等式，故 $n\le 1$。在这样的链上，乘法就给最小值。

只准在两个原始输入上取支撑时，把 $x,y$ 限为非零，所有支撑测试都可替换成 $\mathbf1$，剩下一个多项式。`Raw.polynomial` 对项的构造归纳证明这一步。非零象限上只要求输出同时不超过两输入，并在 $y\sqsubseteq x$ 时返回 $y$，正是 `Support.Face`。由 `Support.classification`，非平凡链上须满足 `Shape`，即乘法不幂等的值只能是平方为零的最小非零元。

当 $n\ge3$，$(n-1)\odot(n-1)=n-2$ 既非零也不等于 $n-1$。当 $n=2$，唯一的中间值 $1$ 恰好是平方为零的最小非零元。这就给出 `shape_iff`、`face_iff` 中的 $n\le2$。单元素链的非零象限为空，证明单独处理。当 $n\le2$，令 $d=\min(1,n)$，下式连同零输入一起给出最小值。

$$
(x\odot y)\oplus(d\odot\delta(x)\odot\delta(y)).
$$

## 中间乘积怎样给出各个阈值

对 $1\le k\le n$，取

$$
t_k(x)=\delta\bigl((n+1-k)\odot x\bigr).
$$

支撑测试前的数值为 $\max(0,x+1-k)$，恰在 $x\ge k$ 时为正。于是 $k\odot t_k(x)\odot t_k(y)$ 在 $x,y$ 都达到 $k$ 时为 $k$，其余情形为零。相加得到

$$
\bigoplus_{k=1}^{n} k\odot t_k(x)\odot t_k(y)=\min(x,y).
$$

`test_eval`、`step_eval` 用从零开始的指标表示阈值。`upto_val` 归纳证明算完前 $r$ 项所得为 $\min(r,x,y)$，包括空和。`meet_eval` 取 $r=n$，`meet_glb` 验证所得正是典范序中的交。

这些系数都能从一个值生成。取 $c=n-1$，则 $c$ 的 $j$ 次乘幂为 $\max(0,n-j)$，零次幂是 $\mathbf1$。每个系数 $k$ 都可用 $c$ 的 $n-k$ 次幂替换。`power_val`、`reduced`、`reduce_eval` 证明对任意项作这样的替换，所得只用 $\mathbf1,c$ 两个系数，求值不变。

## 只有端点系数时的障碍

设 $n\ge2$，令 $a$ 为数值 $1$ 的元素。考察一个只含端点系数的项在 $(a,a),(\mathbf1,a),(a,\mathbf1)$ 三处的数值 $s,l,r$。`pattern_of_endpoints` 证明

$$
s\le l,\qquad s\le r,\qquad
s>0\Rightarrow (l=n\lor r=n),\qquad s\in\{0,1,n\}.
$$

变量和端点常数直接满足这些条件。取最大值时，若对角值为正，提供这一正值的子项已经在某一侧达到顶。相乘时，两个数值为 $1$ 的对角值相乘得零，故乘积若为正，至少一个因子的对角值为 $n$。它在两侧也都为 $n$，另一个因子达到顶的那一侧仍给 $n$。取支撑时，若对角值非零，两侧都非零，故三处一起变成顶。

要求满足 `Face` 便有 $s=1$ 且 $l,r\le1$，与上述条件矛盾。因此给定的语言在 $n\ge2$ 时至少要额外命名一个中间值。前节给出了一个足够的选法。

## 半连接的逐纤维结论

设同一公共键下左表各行为 $a_i$，左、右投影为 $A=\max_i a_i$ 与 $B$，空和为零。逐行输出 $\min(a_i,B)$，则输出投影为 $\min(A,B)$。当两表相容时投影相等，所有左行保持原值。每行不超过原值，输出投影不超过 $B$，且在 $B\le A$ 时恰为 $B$。这给出 [Kolaitis，定义 1](https://arxiv.org/pdf/2603.00448v2#page=8) 的四条性质在各个纤维上的形式。

`meet_sum`、`row_le`、`fibre_laws` 直接对任意有限行列表和任意右投影值证明这些断言，第一条使用投影相等作为充分条件。形式化对象是二元标量项与有限纤维；关于系数和支撑的结论限于表中列出的运算。
