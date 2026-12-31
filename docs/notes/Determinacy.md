# 有限迹游戏的确定性与停止时刻

[Determinacy.lean](../../src/Determinacy.lean) 证明了控制方先手的有限迹游戏满足

$$
\operatorname{Realizable}(f)\;\longleftrightarrow\;\neg\operatorname{Avoid}(f).
$$

命名空间为 `Foundations.TraceGame`。`determined` 的证明只从 [Strategy.lean](../../src/Strategy.lean) 取用前缀一致关系 `Agree`、有限迹语义的局部性 `read_prefix` 及其导入的定义。它不要求预先给定时间上界、有限状态的策略或游戏确定性假设。经 `tree_iff`，也可把右边换成 `¬ HasTree f`。

## 两套策略与同一条对局

记控制动作流为 $y$，环境回应流为 $e$。每轮分别给出 $k$ 位和 $m$ 位。$R_f(y,e,t)$ 表示 `read y e t f 0`，即用第 $0$ 至第 $t$ 轮共 $t+1$ 轮评价 $f$。$t=0$ 对应一轮。

| 位置 | 已知信息 | Lean 中的约束 |
| --- | --- | --- |
| 控制方选择 $y_i$ | $e_0,\ldots,e_{i-1}$ | `Strict τ` 要求 `Past e w i` 足以确定 `τ e i` |
| 环境选择 $e_i$ | $y_0,\ldots,y_i$ | `Avoid` 中 `Agree y z i` 足以确定 `σ y i` |
| 决定能否在第 $i$ 轮结束 | 两条流第 $0$ 至第 $i$ 轮 | `read_prefix`，固定控制策略后用 `read_strict` |

因此，`Realizable f` 与 `Avoid f` 分别表达

$$
\begin{aligned}
&\exists\tau\;\bigl[\operatorname{Strict}(\tau)\land
          \forall e\,\exists t\;R_f(\tau(e),e,t)\bigr],\\
&\exists\sigma\;\bigl[\operatorname{Causal}(\sigma)\land
          \forall y\,\forall t\;\neg R_f(y,\sigma(y),t)\bigr].
\end{aligned}
$$

这里的 $\operatorname{Causal}$ 缩写表中第二行的条件。`Play.interaction` 证明 $y=\tau(\sigma(y))$ 有唯一解。求第 $i$ 轮控制动作时，所用回应最晚在 $i-1$ 轮，而这些回应又只用到第 $i-1$ 轮及以前的控制动作。`Play.feed` 因此可以按轮数递归。对尚未生成的位一律补假，`Play.feed_eq` 用严格因果性验证补位不影响结果，`Play.feed_unique` 用强归纳证明唯一性。

`against_strategies` 把上式第一行的“对所有回应流”换成“对所有因果环境策略”。由流到策略，取唯一共同对局上的回应流。由策略到流，对每个 $e$ 取忽略全部控制动作、按轮输出 $e$ 的环境策略。若两方同时制胜，共同对局既有满足公式的前缀又没有这样的前缀。`exclusive` 由此得到正向蕴涵。

## 反向蕴涵中的策略选择

直接否定控制方可实现性，所得的回应流可以依赖整套控制策略。要得到 `Avoid f`，同一个环境策略必须应付所有控制流，只能依照当时见到的动作选择本轮回应。

`Play.Win f n y e` 表示经过 $n$ 轮后控制方还能获胜。见证策略对任意回应流都重放前 $n$ 轮既定控制动作，只需在延续既定回应前缀的流上保证获胜。这个条件让后续策略能按本轮回应拼接。设控制方选 $a$ 后，每个回应 $b$ 都有一套制胜续策 $\tau_b$。对输入流 $w$ 取 $\tau_{w_n}(w)$。在第 $n$ 轮及以前，所有续策都输出相同的既定动作和 $a$。到了第 $n+1$ 轮，$w_n$ 已经可见。`Play.win_step` 由此验证拼接后的严格因果性。

取逆否，若当前位置无制胜续策，则每个 $a$ 都有某个 $b$ 使下一位置仍无制胜续策。`Play.escape` 与 `Play.respond` 对每个前缀和当下的 $a$ 固定一次这样的选择。`Play.counter` 逐轮生成回应。`Play.counter_causal` 验证相同的控制前缀得到相同的本轮回应，`Play.stays_out` 验证从不可实现的初局出发，沿途每个位置都没有制胜续策。

若某条对局在第 $t$ 轮成功，`read_prefix` 保证重放这 $t+1$ 轮动作就足以在所有相符的延续上保留这一成功见证。`Play.win_now` 于是给出一个制胜续策，与前一步冲突。`Play.avoid_of_failure` 得到环境制胜，`determined` 遂成立。这里保留的是**同一段有限迹**的真值，公式在更长有限迹上的真值可以改变。

## 同一策略的统一时限

`uniform_horizon` 保留任意给定的严格因果制胜策略 $\tau$，证明

$$
\forall e\,\exists t\,R_f(\tau(e),e,t)
\quad\Longrightarrow\quad
\exists N\,\forall e\,\exists t\le N\, R_f(\tau(e),e,t).
$$

`Play.Covered` 表示某个回应前缀的所有延续有共同上界。每轮只有 $m$ 位，因此若每个下一轮回应下都存在上界，`Play.vector_bound` 可以把各分支的上界合成一个上界。若根处没有上界，便能逐轮选择一个仍无上界的前缀。由此生成的流若在第 $t$ 轮成功，所有共享前 $t+1$ 轮回应的流也都在第 $t$ 轮成功，矛盾。`Play.finite_cover` 证明这一一般引理。`read_strict` 让它适用于固定控制策略后的有限迹公式。此处用到了每轮回应的有限性，前面的 `determined` 证明没有用到这一取界步骤。

`first_stop` 取最早成功轮次 $T(e)$，并证明 $T(e)\le N$，且

$$
e_{\le T(e)}=w_{\le T(e)}
\quad\Longrightarrow\quad T(w)=T(e).
$$

第 $T(e)$ 轮的回应到达后即可决定停止。`realizable_bounded` 给出带上界的可实现性等价式。$N$ 可以依赖于策略和公式。这里没有按公式长度估算 $N$，选择续策和反策略也使用了经典选择。

## 两个可复查的反例

1. `Examples.bound_not_common_last` 取零个控制位和一个回应位，公式为 $e_0\leftrightarrow X\top$，其中 $e_0$ 表示首轮的回应位，$X$ 为强下一步。首轮回应为假时只有 $t=0$ 成功。首轮为真时所有 $t\ge1$ 都成功。上界 $N=1$ 足够，任何预先固定的终止轮次都会漏掉一类回应流。
2. `Examples.current_reply_changes_game` 取双方各一位，要求首轮两位相等。若允许控制方读取当轮回应，复制函数即可通过对所有回应流的检查。按先手约定，环境看见当轮动作后逐位取反，足以使控制方在任何长度都不能成功。

## 依据与核查

这是开集游戏确定性在控制方先手、有限前缀见证胜出的情形下的直接证明。一般定理的背景见 David Gale 与 F. M. Stewart，[“Infinite Games with Perfect Information”](https://doi.org/10.1515/9781400881970-014)，1953，书页 245–266。此处原章只核对出版书目。子局拼接和逐步保持对手无胜策的论证，可对读 Yiannis N. Moschovakis，[Descriptive Set Theory](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf#page=233)，2009 年 4 月 8 日稿，书页 219，引理 6A.1、定理 6A.2。书中以先手胜集闭为例，这里闭的是环境胜集，因而 `Play.escape` 的次序是每个控制动作之后选一个环境回应。

双方策略的先后约定与非空前缀的语义可对读 Giuseppe De Giacomo、Antonio Di Stasio、Lucas M. Tabajara、Moshe Y. Vardi、Shufang Zhu，[“Finite-trace and generalized-reactivity specifications in temporal synthesis”](https://doi.org/10.1007/s10703-023-00413-2)，第 2.4 节开头关于一般综合问题的定义。这里只考虑环境可以任意回应的情形。

Lean 4.8.0 已用 `-DwarningAsError=true` 检查本模块。34 项具名定理逐项检查了 `#print axioms`，依赖限于 `propext`、`Quot.sound`、`Classical.choice`。
