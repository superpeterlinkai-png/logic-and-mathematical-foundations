# 迫使模型宽度超过任意线性界的最少次数

单字母三处的[逐层最小宽度](FibSplit.md)和两处的[统一最优框架](FixedFrame.md)给出更精细的界。原子仍允许在同类内取不同值。

[主类的线性分叉](Linear.md) · [两处的数值上界](../../src/SampleCount.lean) · [三处的采样层](../../src/ThreeWidth.lean) · [分界证明](../../src/SampleThreshold.lean)

在主历史 $h$ 的初始等价类内，记 $W_h(t)$ 为时刻 $t$ 的等价类数。`Beyond` 表示

$$
\forall C\in\mathbb N\;\exists t\in\mathbb N,\qquad W_h(t)>1+tC.
$$

Lean 将不等式写成 `¬AtMost s h t (1+t*C)`，即没有这么多个编号足以区分该层各类。`Forces a` 要求 $a$ 可满足，且每个满足模型都具有上述性质。`models_iff` 对任意非空有限主体集把它换算为 DTDS 模型在时刻零的表述。

**单字母公式达到这一要求，最少需要三处历史必然。** `threshold k` 给出存在这样的可满足公式且出现次数至多为 $k$，当且仅当 $3\le k$。

[两处的取样上界](../../src/SampleCount.lean) 对任一可满足且至多有两处历史必然的 $m$ 结点公式给出一个满足模型，其中所有时刻同时有 $W_h(t)\le 1+t\,2^m$。取 $C=2^m$ 即与 `Beyond` 矛盾。这一步只需找到一个满足模型。`mixed` 进一步排除了严格嵌套在其他历史必然之内的各次出现相对整式同极性的情形，即使总次数不限。

达到下界的公式是 `Three.full Sharp.never`，模态深度为二。`Three.width_lower` 为长度为 $n$ 的每个二进制字给出一条初始同类历史，不同字在实际时刻 $12n+9$ 已经分开。`bits_inj` 将 $0,\ldots,2^n-1$ 单射到这些字，`count_lower` 因而迫使该时刻的任何编号方案使用至少 $2^n$ 个编号。对每个 $C$ 取 $n=2C+6$，由 $2^C\ge C+1$ 得

$$
2^n\ \ge\ 64(C+1)^2\ >\ 1+(12n+9)C.
$$

`exact_model` 再用 `Three.width_upper` 给出一个满足模型，在所有这些采样时刻同时恰有 $2^n$ 类。这个等式限定于所构造的模型和采样时刻。
