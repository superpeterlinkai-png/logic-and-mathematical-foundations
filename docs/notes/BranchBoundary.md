# 历史分离、原子同值与完整路径

[BranchBoundary.lean](../../src/BranchBoundary.lean) 讨论 [FibExtFrame.lean](../../src/FibExtFrame.lean) 的公式

$$
G\Box\bigl(\neg p\land(FG\neg p\land G\neg\Box\neg Xp)\bigr).
$$

记 $C_t(g)$ 为历史 $g$ 在时刻 $t$ 的等价类，各类逐时细分。以下三个条件各有不同的作用。

| Lean 定义 | 条件 |
| --- | --- |
| `FibExt.Distinct` | 两条历史若每一时刻都同类，它们就是同一条历史。 |
| `BranchBoundary.Determined` | 同一时刻同类的历史对每个原子都取相同真值。 |
| `BranchBoundary.Full` | 任一嵌套类链 $C_0(g_0)\supseteq C_1(g_1)\supseteq\cdots$ 有共同历史。 |

[Rong 与 Ding，v3 定义 3，第 6–7 页](https://arxiv.org/pdf/2510.22175v3#page=6) 的解释系统允许原子随历史和时刻取值，三项均未列入 D0–D8。按照 [Ciuni 与 Lorini，作者稿定义 10–14](https://iris.uniroma3.it/bitstream/11590/402165/1/Comparing%20semantics%20for%20temporal%20STIT%20logic.pdf#page=16)，若以环境等价关系作历史同类，环境决定性给出表中第二项。第三项另要求历史集合囊括每个相容的无限选择。

`BranchBoundary.excluded` 证明，原子同值和类链完整性合用便排除满足模型，无需另加历史分离。由初始时刻的箱子，初始类内每条历史最终都要永久满足 $\neg p$。可是该类中的每一时刻、每个类都能找到一条下一刻使 $p$ 为真的历史。沿着真后继逐层选择，类链完整性给出一条贯穿全部所选类的历史。原子同值保证这条历史从时刻一开始每刻都有 $p$，与前述条件矛盾。

`BranchBoundary.independent` 给出两个满足模型。都以全零路径为指定历史，时刻 $t$ 比较前 $t$ 位，都满足历史分离。

- `CompleteTree.model` 取全部无限二进制路径，每条嵌套类链都有极限。令 $p$ 仅在一条路径最后一次走过真边的下一刻为真。无限次走真边的路径没有这样的时刻。任何前缀都可再走一条真边，随后永远走假边。例如路径 $1000\ldots$ 与 $1100\ldots$ 在时刻一同类，$p$ 在前者为真，在后者为假。
- `Bundle.model` 只取最终全零的路径。令 $p$ 在零时刻为假，此后读刚走过的边，因而同类恒值。每个前缀仍能接一条真边再永远取零。所有有限的全真前缀都有代表，却没有一条入选路径把它们全部延长。

## 与 Reynolds 的极限路径原理对读

[M. Reynolds, “An axiomatization of full Computation Tree Logic”, *The Journal of Symbolic Logic* 66(3), 2001, 1011–1057](https://doi.org/10.2307/2695091) 在刊页 1021 说明，以 $\mathbb N\times W$ 表示历史中的各点时，同一等价类中的标记对所有原子一致。刊页 1022 的引理 3 对照完整树与极限封闭的路径语义。同页 §4.8 随即给出在完整 $\omega$ 树上有效、在一般路径束上可以失效的公式

$$
\gamma=AG(p\to EXp)\to(p\to EGp).
$$

$A$ 与 $E$ 分别量化当前节点的全部延续与某条延续。若每个可达的真节点都有一个真后继，且起点为真，就有一条始终为真的路径。Reynolds 用 $AG(p\to EXp)\land p\land AF\neg p$ 说明路径束可能遗漏这条极限路径。

在本题中，`FibExt.formula` 要求指定历史的起点满足 $\neg p$，所以应用 $\gamma$ 的位置在**第一步的真后继**。初始类中每条历史都满足 $G\neg\Box\neg Xp$，对应 $AG\,EXp$。因此存在第一步的真后继，且从该处仍有 $AG(p\to EXp)$。在该处用 $\gamma$ 得 $EGp$，接回根点便与 $AFG\neg p$ 矛盾。`chain` 和 `excluded` 在逐时等价类上直接证明这一步。极限路径原理已有先例，这里还分别检查了放开原子同值和放开路径完整性时同一个公式的满足模型。

Lean 4.8.0 开启 `-DwarningAsError=true`，13 条定理均通过逐条核查，内核依赖限于 `propext`、`Classical.choice`、`Quot.sound`。
