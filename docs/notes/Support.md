# 只能预先观察输入支撑时，半连接何时可以用多项式实现

[Support.lean](../../src/Support.lean) · `Foundations.Support` · [一般多项式](Polynomial.md) · [时间边的覆盖](Coverage.md)

设 $K$ 是交换含幺半环，$1\ne0$，典范预序 $x\preceq y\iff\exists z,\ x+z=y$ 反对称。多项式由两个变量、任意半环常量、加法与乘法生成。允许先看原始输入哪些坐标为零。每种固定支撑下，选定的多项式必须对该支撑上所有数值同时正确。中间乘积是否变成零不属于这种观察。

单个左元组和单个右元组都非零时，记输出多项式为 $p(a,b)$。`Face` 要求

$$p(a,b)\preceq a,\qquad p(a,b)\preceq b,\qquad b\preceq a\Rightarrow p(a,b)=b.$$

这是 P2–P4 在非零输入上的必要条件。这里没有约束多项式在坐标轴上的值。

## 分类

`classification` 给出存在这种多项式的充要条件

$$
\forall a,\quad a+1=1,\qquad
\forall a,\quad a^2=a\ \lor\ \bigl(a^2=0\land \forall b\ne0,\ a\preceq b\bigr).
$$

因此加法是并。若有乘法不幂等的元素，它必为唯一的最小非零元 $d$，且 $d^2=0$。若乘法处处幂等，取 $d=0$。按这个选择定义

$$
g_d(a,b)=
\begin{cases}
0 & a=0\ \text{或}\ b=0,\\
ab+d & \text{其余情形}.
\end{cases}
$$

它给出序上的交。`uniqueFace` 证明任一符合要求的 $p$ 在非零象限必与该交一致。唯一性只涉及这个象限上的函数值。`Floor` 是充分性用的较弱条件，它本身允许 $d$ 为幂等的最小非零元。

## 必要性的两个步骤

1. 写 $p(x,y)=p(0,y)+x q(x,y)$。多项式对两变量单调。`scale` 按项归纳，对每个 $a,b$ 取得 $t$ 使 $q(a,b)\preceq t q(1,1)$。将 $p(1+s,1)=p(1,1)=1$ 展开，得到 $1+s q(1,1)\preceq 1$。对非零 $a$，有 $p(0,a)\preceq p(1,a)\preceq 1$。于是 $a=p(a,a)\preceq 1+atq(1,1)\preceq1$。对所有元素应用这个界，特别是 $a+1$，得 $a+1=1$。由分配律得 $a+a=a$。见 `faceTop`、`addId`。
2. 取非零 $a,b$ 且 $a^2\preceq b$。把 $p(a,a)$ 分成 $p(0,a)+a q(a,0)+a^2 w(a,a)$。首项不超过 $p(b,a)$，第二项不超过 $p(a,0)$，进而不超过 $p(a,b)$。两者都不超过 $b$。混合项不超过 $a^2$。于是 $a=p(a,a)\preceq b$。若 $a^2\ne0$，取 $b=a^2$ 便得 $a^2=a$。否则每个非零 $b$ 都在 $a$ 之上。见 `diag`、`necessary`。

## 充分性和多行输出

若 $z\preceq a,b$ 且 $z\ne0$，则两输入都非零。幂等时 $z=z^2\preceq ab$，其余情形 $z=d$。两边都给出 $z\preceq g_d(a,b)$。反向用 $ab\preceq a,b$ 与 $d$ 的最小性。由 `gateDist`，这个交对并分配。

对一个公共键，设左行注记为 $v_i$，右投影为 $B$。取 $r_i=g_d(v_i,B)$。`projection` 和 `fibreLaws` 证明

$$\sum_i r_i = g_d\left(\sum_i v_i,B\right).$$

每行不超过原行，总量不超过右投影，右投影较小时取满；两投影相等时逐行保持。这里“相等时保持”蕴含相容输入下的 P1。因自然序反对称，有限和为零当且仅当各项都为零，故 $B=0$ 由右输入支撑决定。这给出多行构造。反向的必要性只需单元组。Lean 直接核查非零象限分类和有限纤维各条等式，未定义带任意支撑测试的完整关系查询语法。

## 可区分的例子

三元链 $0<d<1$，加法取最大，乘法除 $d^2=0$ 外取最小，满足上述条件。$g_d(d,d)=d$，纯乘积只给 $0$。四元 Łukasiewicz 链则不同。用 $0,1,2,3$ 标号，单位是 $3$，$2\odot2=1$ 既非零又不等于 $2$。按输入支撑分支不足以表达交。在允许测试中间量的语言中却可用阈值重构交。见 [有限链的证明](Chains.md)。

[原笔记](Polynomial.md) 外添新底的二元域例子破坏反对称性，故不能据此略去序假设。支撑作为可嵌套算子的已有定义见 [Badia、Kolaitis 与 Noguera，定义 3](https://arxiv.org/pdf/2501.16543#page=7)。
