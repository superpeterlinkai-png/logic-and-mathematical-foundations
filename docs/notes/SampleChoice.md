# 从逐步离开到一组共同见证

[模型宽度](Linear.md) · [有限层的计数](../../src/SampleCount.lean) · [可数选择的等价式](../../src/SampleChoice.lean)

令 $C_n(h)$ 为时刻 $n$ 与主历史 $h$ 同类的历史，$D_n=C_n(h)\setminus C_{n+1}(h)$。记忆使这些类逐步缩小。[LinearSplit.Strict](../../src/LinearSplit.lean) 断言每个 $D_n$ 都有成员。要在所有时刻同时嵌入 [LinearSplit.Contains](../../src/LinearWidth.lean) 所说的分叉结构，还需要一条序列 $g$，使每个 $g(n)$ 属于 $D_n$。

## 1　固定一层与取出整条序列

固定 $t$，用有限次存在量词消去即可取出 $g(0),\ldots,g(t)$。当 $i<j\le t$ 时，在时刻 $i+1$，$g(i)$ 已离开而 $g(j)$ 仍属主类。若它们在时刻 $t$ 同类，记忆会使它们在 $i+1$ 也同类，产生矛盾。即使 $t=0$，也有一个代表。`finite_lower` 和 `strict_width` 因而给出该层至少有 $t+1$ 类。`fan_exact` 证明这个界可以达到。这三个定理均不依赖额外公理。

给定整条序列后，将主历史对应于 $\infty$，$g(i)$ 对应于 $i$。由记忆知，$g(i)$ 在时刻 $k$ 与主历史同类当且仅当 $k\le i$。两条历史都还在主类时彼此同类。若已离开者与另一条选定历史同类，它们过去的主类成员资格必须处处相同，于是离开时刻也相同。反过来，从嵌入中读取每个有限下标的像即得所需序列。`sequence_iff` 在任意满足记忆的给定框架上证明这两个要求等价。

## 2　一般原则的逻辑强度

`FanPrinciple` 要求对所有满足记忆的框架和指定历史，从 `Strict` 推出 `Contains`。`fan_iff_countable` 证明这条一般原则等价于下面的可数选择命题。

```lean
∀ A : Nat → Type, (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)
```

* `of_countable` 把 $A(n)$ 取为 $D_n$ 的子类型。可数选择给出的序列已足以应用第 1 节的等价式。
* `to_countable` 从任意逐项非空的类型族 $A$ 构造历史集 $\{\infty\}\sqcup\sum_n A(n)$。将 $(n,a)$ 投影到 $n$，沿投影拉回分叉结构的同类关系。每个 $D_n$ 恰由所有 $(n,a)$ 组成。检查第 $n$ 步时只需该项非空。若一般原则给出嵌入，它选出的第 $n$ 条离开者必形如 $(n,a)$。`Family.index` 核对下标，`Family.value` 取出 $a$，合起来就得到一条选择函数存在的证明。

这里的 `Type` 与库中 `Slice` 的历史类型同为 `Type 0`。`Nonempty` 把两端的存在性都表述为命题。等价式比较的是对全部框架成立的一般命题。它没有断定每个具体框架都须借助选择，也没有给出可执行的统一选择程序。

`SampleChoice.lean` 中 11 个定理的 `#print axioms` 结果均为空。`of_countable` 和 `to_countable` 分别把相应原则列为前提，不直接使用 `Classical.choice`。[LinearSplit.contains_iff](../../src/LinearWidth.lean) 则在库的经典逻辑中直接选取可数序列。
