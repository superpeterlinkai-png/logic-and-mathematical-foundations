# 行博弈、有限接受树与交替转移

[Lean 证明](../../src/RowTree.lean) · [五类命题式、指数宽度与 DTDS 归约](Challenge.md)

一行有 $W=2^r$ 格。对第 $q$ 行，控制方只看到第 $0$ 至第 $q-1$ 行之后的环境选择。用 $e_q$ 表示写完第 $q$ 行后收到的选择。以下声明都在 `Foundations.TurnOrder.Challenge` 中。

## 1　为什么逐流制胜足以产生一棵有限树

`Arena.Wins` 的末位量词位于每一条环境流之内。不能直接把某一次对局的成功时限拿来截断其他分支。设 $\mathrm{tip}(q)=qW+W-1$，对固定策略 $\tau$ 令

$$
 R(e,q) = \mathrm{Valid}\big(\tau(e),e,\mathrm{tip}(q)\big).
$$

若环境流在 $q$ 之前相同，前 $q+1$ 行完全相同。更关键的是，在末格为 $\mathrm{tip}(q)$ 的配置表里，需要检查的任意跨行关系都起于第 $q$ 行之前。对应的环境选择也在 $q$ 之前。最后一行写完之后的回应没有出现在 $R$ 的条件中。`Arena.valid_tip` 证明此时接受条件随共同前缀保留。`Arena.bounded_rows` 再用 `Play.finite_cover` 得到同一策略的统一界 $N$，每条环境流上都有某个 $q\le N$ 满足 $R(e,q)$。

`Arena.Certificate` 是归纳定义。一个结点已经写完第 $q$ 行。它可以用截至该行的合法接受前缀闭合，或者为每个可能的 $e_q$ 给出一个子结点。所有孩子必须保留截至第 $q$ 行的全部格。这一条件排除了根据新选择回改旧配置。结点用流承载有限前缀，标签以后的流值不受检查。环境每次写 $m$ 位，分支集合在命题外延性下有限。

`Arena.certificate_of_bound` 以剩余行数归纳。在当前行不能闭合时，任何延长都不能在当前行闭合，否则由 `valid_tip` 可回传同一见证。因而能把所有子问题的下界推进一行。逆向 `Arena.strategy_of_certificate` 把子树策略按 $e_q$ 拼接。在第 $q$ 行及以前，各策略有共同前缀，在更晚的行已能读到 $e_q$。归纳得到

$$
 \mathrm{Wins}(A)\ \longleftrightarrow\
 \exists y\;\mathrm{Certificate}(A,0,y,\mathrm{blank}).
$$

见 `Arena.certificate_iff`。初始环境流取零只给尚未填写的部分提供默认值，根处没有观察过环境位。

## 2　从格序号到行转移

`Grid.Line k r` 是 $W$ 个 $k$ 位格子的向量，`Grid.Table k r` 是行序列。`Grid.view` 和 `Grid.flatten` 通过 $qW+j$ 与商、余数改变索引。`Arena.matrix_of_valid` 把一个完整的成功前缀读成逐行路径，取包含接受格的行作为终点。前缀中后面的行不再需要。`Arena.valid_of_matrix` 把从初行出发的合法接受路径写回按格排列的流。

`Arena.path_iff` 将策略量词和这一变换合并。存在一个逐行因果策略和统一上界 $N$，使每条对局都有合法初行、在不迟于 $N$ 的某行结束的路径、以及该行上的一个接受格。每个行间转移都使用刚写完的整行和环境随后的选择。

## 3　从交替机接受到 DTDS

`Machine.Accept` 的两个构造分别表示当前状态接受，以及存在一个控制选择 $d$，使每个环境选择 $u$ 对应的后继都有接受树。`Alternating.Accept` 则直接区分存在状态和全称状态，各有两条转移。`Alternating.accept_iff` 证明二者在相应机器上等价。存在状态下转移只用 $d$，全称状态下只用 $u$，每个输入各一位。某个选择未被转移表采用时，后面的策略仍可能记住它，逆向证明可在被忽略的一方固定一个值。

要把具体机器和一组命题式连起来，`Presentation M D` 只要求下列局部性质。

| 字段 | 核对内容 |
|---|---|
| `state`、`action`、`write` | 从行取配置和控制选择，也能将任意配置与选择写成行 |
| `legal`、`decode`、`act` | 写出的行满足格内和横向条件，读回配置与选择恰为原值 |
| `initial`、`goal` | 对任一合法行，初行条件和接受格条件分别等价于初始配置和机器接受状态 |
| `move` | 对任意两个合法行和一个环境向量，跨行关系等价于后一行配置正是前一行配置经本轮两个选择得到的后继 |

`Presentation.solves_of_accept` 对接受树归纳，为每个环境回应选取一条子策略，取有限个子时限的共同上界，再在前面加一行。`Presentation.accept_of_solves` 反过来对上界归纳。若当前配置未接受，所有输入流的首行由因果性固定。取这一行的选择，为每个环境回应删去首行，子对局的上界减一。这样归纳得到机器接受，整个证明不要求所有对局在同一轮停下。

`Presentation.accept_iff` 与 `Presentation.certificate` 分别连接行博弈和有限证书。对普通二叉交替机，`Alternating.rows` 及 `Alternating.lower` 给出，在满足上述局部条件时，

$$
 T\text{ 接受初态}
 \quad\Longleftrightarrow\quad D.\mathrm{Wins}
 \quad\Longleftrightarrow\quad
 \neg\mathrm{Sat}\big(\mathrm{embed}_I(D.\mathrm{target})\big).
$$

主体签名 $I$ 可为任意非空有限签名。`D` 的环境向量只有一位，随后 [挑战位构造](Challenge.md) 再加一位。该定理并未假定存在制胜策略，也未假定机器与行博弈的全局结果一致。它仍需具体编码满足 `Presentation`。

## 4　让每个合法行恰有一个读头

在 [固定机编码](Challenge.md) 中，一格的中心符号可以附带唯一读头及其状态。只用局部三格窗口排除多个头会漏掉相隔较远的两个头。两者甚至可以分属存在和全称状态。虽然从合法初行经正确转移到不了这种行，`Presentation.move` 量化的是任意两条合法行。为了把机器状态取为全体单头配置，需要在合法行本身排除这种情况。

第 $j$ 格增加一位 $s_j$，记录其严格左侧是否已经有头。$h_j$ 表示中心符号带头。把以下约束放进单格条件 $C$ 和相邻格条件 $H$，

$$
 \neg s_0,\qquad
 s_{j+1}\leftrightarrow(s_j\lor h_j)\quad(j+1<W),\qquad
 h_j\to\neg s_j,\qquad
 s_{W-1}\lor h_{W-1}.
$$

`Head.scan_correct` 证明 $s_j$ 精确表示存在 $i<j$ 满足 $h_i$。最后一个条件保证至少有头，第三个条件排除第二个头。`Head.scan_iff` 证明对任意正宽度，存在这样的辅助位列当且仅当全行恰有一个头。`Head.shared` 证明相邻格选择位相同足以推出整行选择相同。只用了一项额外控制位，地址零和行末仍以 $r$ 个文字检验。

对单头配置和控制位，写入真实的中心、邻格副本、地址、左侧标记及共同选择即可。反向从合法行读出中心和唯一头，控制位取首格。读非法行的值可取任一固定配置，它不会进入上述条件。局部表现在只需对单头行满足正确性。

**证明边界。** 本模块已验证有限树、行路径、交替接受的等价和上述辅助位引理。[Tape](Tape.md) 已把有限扫描规则编译成五式并构造 `Presentation`。[Alternation](Alternation.md) 给出本归约需要的确定时间到交替模拟方向。一般交替空间刻画的两个方向和标准模型变换仍以 [Challenge §6](Challenge.md) 所引文献为据。
