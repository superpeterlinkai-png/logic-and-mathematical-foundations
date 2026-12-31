# 有向图上的自然数秩、可达性与良基性

[Descent.lean](../../src/Descent.lean) · Lean 4.8.0 · `Foundations.Descent`

设 $F\subseteq X\times X$ 为有向图的边关系。允许自环，游走可以重复顶点，长度按经过的边数计算。给定 $D,T\subseteq X$，记 $F_D=F\cap(D\times D)$。下文把 $D$ 作为允许经过的顶点集，把 $T$ 作为目标集。定义在 $X$ 上的自然数值函数按逐点次序比较，即 $r\le q$ 当且仅当对一切 $x$ 有 $r(x)\le q(x)$。

| 降秩条件 | 存在自然数秩的充要条件 | 逐点最小的秩 |
|---|---|---|
| 每个 $x\in D\setminus T$ 至少有一条 $F_D$ 出边使秩下降 | 从每个 $x\in D$ 都能沿 $F_D$ 到达 $D\cap T$ | 在 $D$ 上取到目标集的最短距离，在 $D$ 外取零 |
| 每条 $F$ 边都使秩下降 | 从每个固定顶点出发的有限游走长度有界 | 对每个起点取游走长度的最小上界 |

## 1　可达性与最短距离

`Reach F x z` 表示 $(x,z)\in F^*$，其中 $F^*$ 为自反传递闭包。`Within D F` 表示 $F_D$。`Finishes D T F x n` 表示存在一条始于 $x$、终于 $D\cap T$ 的长为 $n$ 的游走，沿途每一点都在 $D$ 中。长度为零时要求 $x\in D\cap T$。`CanFinish` 量化所有 $D$ 中的起点。`Ranked` 为下式左侧，`rankedIffInducedReach` 证明这个等价式。

$$
\begin{aligned}
&\exists r:X\to\mathbb N\ \forall x\in D\
\left(x\in T\lor\exists y\in D\,(F(x,y)\land r(y)<r(x))\right)\\
&\quad\Longleftrightarrow\quad
\forall x\in D\ \exists z\in D\cap T\ F_D^*(x,z).
\end{aligned}
$$

给定这样的 $r$，`finishBound` 对 $r(x)$ 作良基归纳。若 $x\in T$，零步可达。否则选取下降的直接后继 $y$，由归纳假设得到长度至多 $r(y)$ 的游走。把第一步接到前面，长度至多 $r(y)+1\le r(x)$。

反向设所有允许的起点都能到达目标集。`pathsIffInducedReach` 将闭包形式的可达性与存在有限长度的游走互相转换。`leastRank` 令 $d(x)$ 为从 $x$ 出发的最短成功游走长度，在 $D$ 外取零。若 $d(x)=n+1$，沿这条游走走一步到 $y$，余下的部分说明 $d(y)\le n$，所以 $d$ 满足降秩条件。对任一满足同样条件的 $q$，由 `finishBound` 知 $d(x)\le q(x)$。这证明了逐点最小性。

`Step D T F R` 把下降条件换成 $R(y,x)$。若 $R$ 良基，`canFinishWF` 对 $R$ 归纳得到 `CanFinish`。反向用最短距离，取 $R(y,x)\equiv d(y)<d(x)$。故 `rankedIffWF` 中量化一个良基关系与量化一个自然数秩等价。这里的 $R$ 只需覆盖选中的下降边。

## 2　所有游走的长度上界

`Walk F x k` 表示从 $x$ 出发存在长度恰为 $k$ 的游走，终点任意。`Cap F x b` 表示这些长度都不超过 $b$。`allDropIffCaps` 证明

$$
\begin{aligned}
&\exists r:X\to\mathbb N\ \forall x,y\,(F(x,y)\to r(y)<r(x))\\
&\quad\Longleftrightarrow\quad
\forall x\ \exists b\in\mathbb N\ \forall k\,
(\operatorname{Walk}(F,x,k)\to k\le b).
\end{aligned}
$$

左侧记作 `AllDrop F`。`capFromRank` 对有限游走归纳，证明 $r(x)$ 就是一个可用的上界。反向对每个 $x$ 取最小上界 $h(x)$。若 $F(x,y)$，从 $x$ 出发至少可走一步，故 $h(x)=m+1$。从 $y$ 出发的每条游走前面都能添上这一步，于是 $m$ 是从 $y$ 出发的长度上界。这给出 $h(y)\le m<h(x)$。`leastHeight` 同时证明任何满足 `AllDrop` 中下降条件的函数 $q$ 都满足 $h\le q$。上界可随起点变化。

## 3　无无限游走、有限分支与确定性

为配合 Lean 的良基归纳方向，定义 $\operatorname{Rev}(F)(y,x)\equiv F(x,y)$。`Infinite F` 断言存在 $f:\mathbb N\to X$ 使所有 $F(f(n),f(n+1))$ 成立。

- `wfNoInfinite` 对 $\operatorname{Rev}(F)$ 作良基归纳。若存在始于 $x$ 的无限游走，去掉第一步就得到从某个后继开始的无限游走，与归纳假设冲突。
- `noInfiniteWF` 证明逆向。若某点不满足 `Acc (Rev F)`，必有一个也不满足它的直接后继，否则由 `Acc.intro` 该点已满足它。用经典选择反复选这样的后继，便得到无限游走。
- `finiteCaps` 另要求每点的直接后继都能列成有限表。对良基关系归纳时，先用 `listCap` 取后继长度上界的最大值，再加一步，就得到当前起点的上界。无后继时可直接取零。`finiteIff` 因而在有限分支下得到 $\operatorname{AllDrop}(F)\leftrightarrow\neg\operatorname{Infinite}(F)$。
- `deterministicIff` 假设每一点至多有一个直接后继，以无出边的顶点为目标，取 $D=X$。此时每点都能到达某个无出边顶点，当且仅当存在使每条边下降的自然数秩。唯一性保证了每条实际存在的出边恰是可选的下降边。

还可在到达目标时截断游走。`Continue D T F` 从 $F_D$ 中删除所有起点在 $T$ 中的边。若所得图无无限游走，且每个 $D\setminus T$ 中的点仍有直接后继，`canFinishOfNoInfinite` 给出 `CanFinish`。后一条件排除了停在目标集之外的情形。

## 4　三个反例

| 声明 | 图 | 区分的条件 |
|---|---|---|
| `Gap.erasedMiddle` | $a\to b\to c$，$D=\{a,c\}$，$T=\{c\}$ | 在全图中，每个 $D$ 中的点都能到达 $c$。在诱导子图中，$a$ 已无出边。只限制两个端点会改变可达性。 |
| `loopSeparation` | $u\to u$，$u\to v$，$T=\{v\}$，$D=X$ | $r(u)=1,r(v)=0$ 满足 `Ranked`。自环同时给出无限游走。 |
| `Fan.separation` | 根向每个 $(0,n)$ 连边，分支上的边为 $(i,j+1)\to(i+1,j)$ | 逆关系良基，每条分支都在余数到零时结束。对任意 $n$，`Fan.unbounded` 给出一条从同一根出发、长度为 $n+1$ 的游走。因此 `AllDrop` 不成立。取余数为零的顶点作目标，根赋 1，其他点赋余数，根选 $(0,0)$ 即满足 `Ranked`。 |

## 5　证明依赖

在仓库根目录可单独用 `lean src/Descent.lean` 检查。Lean 4.8.0 下共 30 条定理，逐条执行 `#print axioms`，18 条无公理依赖，包括两类给定秩的长度界、诱导子图的可达性转换、由良基性和有限分支构造上界以及三个反例。其余 12 条依赖 `Classical.choice`、`propext`、`Quot.sound`。其中 `minima` 对任意非空自然数谓词逐点取最小值，`noInfiniteWF` 从不满足可及性的顶点中选出无限后继链。公理依赖记录的是这些证明实际使用的常量。
