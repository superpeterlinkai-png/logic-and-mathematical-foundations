# 单字母挑战式在固定满二叉树上的可满足性

[满二叉树的证明](../../src/BinaryTree.lean) · [路径范围的反例](../../src/TreeBoundary.lean) · [单字母编码](OneLetter.md) · [行博弈](Challenge.md) · [合并外层算子](../../src/Nine.lean)

取 `D : Input k 1 r`。每行完成后环境给一位回应，[前缀检验](Challenge.md)再添一位，故 `D.output` 有两个环境位。写 $\Phi_D$ 表示 `OneLetter.goal D`。固定一棵每个节点都恰有两个后继的无限树，保留根出发的所有无限路径。允许变化的只有各节点上一个命题字母 $p$ 的真值。`BinaryTree.challenge` 和 `all_signatures` 分别证明

$$
\begin{aligned}
 D.\mathrm{Wins}&\iff\neg\operatorname{Sat}_{\rm bin}(\Phi_D),\\
 \operatorname{Sat}_{\rm bin}(\Phi_D)&\iff
 \operatorname{Sat}_{\rm DTDS}(\operatorname{embed}_I\Phi_D).
\end{aligned}
$$

第二式对每个非空有限主体集 $I$ 成立。$\operatorname{Sat}_{\rm bin}$ 先选定整棵树的标记，所有路径共享这份标记。`restricted_tree` 同时给出单字母、历史模态深度二、下述精确语法和 $13P(N)+200$ 个结点的上界。$N$ 和 $P$ 取自 [Challenge 第 5 节](Challenge.md)。

## 1　从一棵树读回解释系统

`Path` 是所有函数 $h:\mathbb N\to\{0,1\}$。深度 $n$ 的节点为长度 $n$ 的字串，`node n h` 截取 $h(0),\ldots,h(n-1)$。`extend_node` 用末尾补零给出经过任意节点的一条路径。`children` 证明两种下一位都能实现，经过同一节点的两条路径在下一层到达同一节点当且仅当它们选择的下一位相同。

令 $h\sim_n g$ 表示这两条路径有相同的长度 $n$ 前缀。`same_node` 将它与节点相等对齐，`prefix_mem` 证明这些等价关系逐层细分。`Label` 把真值赋给节点。`value` 用这个真值解释唯一的字母，历史必然性 $\Box$ 遍历经过当前节点的所有路径，$X$ 沿所选路径前进一步。`Recall.dst` 的 $U(b,a)$ 在目标 $b$ 到达前检查守卫 $a$，允许当前点就达到 $b$。

`Sat` 要求根上沿每条路径满足公式。`at_node` 和 `root_iff` 证明，具有下文所列两个外层 $\Box$ 的公式，其真值只取决于当前节点。因此在根上任选一条路径求值也有相同结果。`to_dtds` 将行动关系及义务关系都取成 $\sim_n$。任意这样的树标记给出 DTDS 解释系统。

## 2　由避免策略得到同一棵树上的节点标记

反向需要[有限迹博弈](Synthesis.md)的具体见证。`Encoding.sat_tree` 和 `TraceGame.tree_iff` 把多字母目标式的可满足性还原为环境有策略 $\sigma$，使每个控制输入流的每个非空前缀都未达到有限迹规格。环境在一轮内可以看见本轮控制值，不能读未来控制值。

先把有限迹游戏的一轮展开成 $k+1$ 个时刻，各时刻的控制或停止位由 `BitHistory.bit` 读出。再用单字母编码把每个时刻展开成 12 层。对 $t>0$，用

$$
 h(12t-1)
$$

作为原时刻 $t$ 的位。它恰是进入第 $12t$ 层那条边的选择。原时刻零的位按 `BitHistory.bit` 固定为假。其余边上仍有两个选择。这样，同一个游戏前缀可以由许多树节点表示。

**标记由当前前缀确定。** 在第 $n$ 层，$t=\lfloor n/12\rfloor$。每个已经读出的位 $h(12u-1)$ 都满足 $0<u\le t$，下标严格小于 $n$。`same_sample` 保证到该节点为止的位一致。时钟与路径无关，`BitHistory.same_reply` 则用 $\sigma$ 的因果性保证回应一致。`source_local`、`spread_local` 把这个结论传给编码后的字母。`label` 先在有限字串之后补零再求值，`label_eq` 证明换成任何延长都得到同一个真值。

**保留全部控制选择。** 在第 $12t$ 层，要使下一原时刻的位为指定布尔值，只改路径的 $12(t+1)-1$ 位就够了。`split` 证明此举保持当前前缀。`sampled_tree` 据此取得全部分支条件，并用原策略对所有输入流的避免性质验证每个停止位置。`marked` 在每条路径上检查 12 步时钟。`from_strategy` 随后利用 `OneLetter.decode`、`OneLetter.recover` 和 `Blocks.encode_iff`，从这些条件得到同一标记在所有根路径上满足 $\Phi_D$。`strategy_iff` 对任何编码后只使用原子 $0,1,2,3$ 的有限迹规格给出双向结论。

## 3　内层历史算子的八次出现

`scopes` 沿语法树依次列出所有 $\Box$ 的参数，保留重复。`Shape` 要求整式为 $\Box a\land\Box b$，其中 $a$ 没有历史算子，$b$ 中各历史算子的参数按出现顺序恰为

$$
 X^3p,\quad\neg X^3p,\quad X^9p,\quad\neg X^9p,\quad
 X^7p,\quad\neg X^7p,\quad\neg X^{15}p,\quad X^{15}p.
$$

`shape` 对每个 `Finite k 2` 证明此式。前六项分别检查控制或停止位、两位环境回应在当前历史类上是否恒定。时钟占偏移 5，不需要历史测试。最后两项检查下一原时刻的控制或停止位能否取到两种值，故偏移为 $12+3=15$。外层两次、内层八次是语法树上的出现次数，沿路径的实际求值可以重复任意多次。

[Nine.point 与 Nine.resources](../../src/Nine.lean) 把 $\Box a\land\Box b$ 合为 $\Box(a\land b)$，保留所有内部参数，总共出现九次 $\Box$，结点上界降为 $13P(N)+199$。`Nine.reduction` 证明合并后的公式在两种语义下仍给出同一个归约。 [新三处构造](Sharp.md) 另用时分复用，普通解释系统只需三处，满二叉树按本文的外部根全称约定只需一处。

## 4　相同的八个测试并不保证全路径可满足性

[TreeBoundary.lean](../../src/TreeBoundary.lean) 的 `BinaryTree.Limit.exampleF` 用同样八个参数写出另一条公式。令 $\Diamond a=\neg\Box\neg a$，下式把每对可能性放在一起书写。`same_shape` 逐项核对代码中的确切顺序。

$$
 \Box FGp\ \land\
 \Box G\!\!\bigwedge_{d\in\{3,7,9,15\}}
   \bigl(\Diamond X^d\neg p\land\Diamond X^d p\bigr).
$$

只保留最终一直选 1 的路径。每个有限节点都还在，给任意字串补上无限个 1 即可，见 `all_nodes`。根上 $p$ 为假，其他节点的 $p$ 读取进入该节点的那条边。于是每条保留路径上 $p$ 最终恒真。在任一节点，每个正距离 $d$ 都可以先把到第 $d$ 步的最后一条边指定成 0 或 1，随后一直选 1。`both` 和 `bundled` 给出这组延长和满足公式的解释系统。

保留所有路径时，任意更换节点标记也无法满足该式。从根开始，每次用 $\Diamond X^3\neg p$ 选一条延长，到三步后的节点再选。在深度 $3j$ 作的选择保留前面已经固定的 $3j$ 位。`limit_path` 把这些相容前缀接成一条无限路径，它在深度 $3,6,9,\ldots$ 上都满足 $\neg p$，与 $\Box FGp$ 冲突。`no_full` 证明全路径不可满足。`Nine.boundary` 证明合并两个外层算子后差别仍在。两种模型中各节点的标记都只依赖前缀。第 2 节把每条路径都交给同一避免策略检验，正是 $\Phi_D$ 能通过这一步的根据。

## 5　文献与结论范围

单字母分块和单变量 CTL* 的复杂度结果见 [OneLetter 第 4 节](OneLetter.md)。这里直接核对的是固定满二叉树、一个命题字母、路径量词深度二和上述固定八个内部参数同时成立的下界。全路径与指定路径集合的差别已有先例。可对读 [McCabe-Dansted 2011，第 147–148 页，第 2.3–2.4 节](https://doi.org/10.1016/j.entcs.2011.10.012) 的有限但无上界的输入，以及 [Ciuni 与 Lorini，作者稿第 19–21 页，式 (2) 与图 4](https://iris.uniroma3.it/bitstream/11590/402165/1/Comparing%20semantics%20for%20temporal%20STIT%20logic.pdf#page=19)。上面的反例专门保留本归约的八个内部参数。

[McCabe-Dansted 与 Reynolds 2017，第 2 节定义 1–6](https://www.sciencedirect.com/science/article/pii/S1570868316301252) 分别考察两个条件。其一，原子值只取决于当前状态。其二，允许的路径包含所有无限路径。两条件都要求得到 CTL*，只要求前者得到 BCTL*，只要求后者得到 NL-CTL*，两者都可放宽得到 NL-BCTL*。四种语义都要求允许路径集非空，覆盖每条边，且对截尾和在相同状态处拼接封闭。该文第 3.1 节已给出一般 NL-BCTL* 的双指数时间判定方法。

把 $\Box$ 读作全称路径量词，把 $U(b,a)$ 写回 $a\,U\,b$。若公式在上述任一种模型的路径 $h$ 上成立，就取所有以 $h_0$ 为起点的允许路径作历史。令两条历史在时刻 $t$ 等价，当且仅当它们在下标 $0,\ldots,t$ 的状态逐一相等。这些等价关系逐时细分。把第 $j$ 个原子在 $(u,t)$ 的真值定义为它在后缀 $u_{\ge t}$ 上的真值。截尾封闭使这个赋值有定义，包括原子值依赖未来路径的情形。

对 $\Box$ 的归纳步，任何与 $u$ 在时刻 $t$ 等价的历史都给出一条从 $u_t$ 出发的允许后缀。反过来，任取以 $u_t$ 开始的允许路径 $w$。若 $t=0$，$w$ 本身就在根类中。若 $t>0$，把 $u_0,\ldots,u_{t-1}$ 接到 $w$ 之前，拼接封闭保证所得历史仍然允许，且与 $u$ 在 $t$ 等价。两套全称量词因此检查完全相同的后缀。沿原路径前进即可核对 $X$ 和 $U$。这就逐式保真地得到了 DTDS 解释系统。

对实际的挑战式，反方向已有固定满二叉树见证。取节点为状态，以所有节点出发的全部无限路径为允许路径集，以节点标记为原子赋值，就同时满足上面两个条件。由 [Challenge 第 6 节](Challenge.md) 的交替机论证，四种语义下的相应单字母片段均有 2-EXPTIME 困难性。第 4 节对角路径上的矛盾用到了原子在同一节点取值相同，故该反例的不可满足性不由此推广到非局部赋值。

Lean 在这里核查了固定二叉树的节点和路径语义、挑战式等价、语法和结点数，以及指定路径集合的反例。[Alternation](Alternation.md) 和 [Tape](Tape.md) 已补入从机器生成行博弈的实作。一般转移系统的展开、归约生成成本到普通机器步数的换算仍属纸笔论证。全路径语义的一般判定上界不能由 `all_signatures` 推出。
