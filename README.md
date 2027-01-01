# Logic and Mathematical Foundations · 逻辑与数学基础

| Research area | Start here |
| --- | --- |
| 论证形式化与语义核验 · Methods | [研究方法](docs/methods/README.md) · [逻辑工具选用](docs/methods/Toolkit.md) · [独立复核](docs/methods/Review.md) |
| 语义检验程序 · Finite checks | [非空后承与理由撤回](docs/methods/Checks.md) · [Lean](src/Reading.lean) · [Python](src/readings.py) · [Sample input](examples/Readings.json) |
| 时态与模态逻辑 · Research | [DTDS and finite tests](#dtds-satisfiability-and-finite-tests-for-universal-frames) · [中文](#中文) · [All results](docs/README.md) |

The [methods guide](docs/methods/README.md) is in Chinese. The finite checker compares required and permitted joint readings, tests non-vacuous consequence and searches for counterexamples after premise withdrawal. Try `python -B src/readings.py examples/Readings.json` from the repository root. Run its [independent tests](examples/test_readings.py) with `python -B examples/test_readings.py`.

## DTDS Satisfiability and Finite Tests for Universal Frames

**Temporal and modal logic** · [中文](#中文) · [Check the proofs](#check-the-proofs) · [Research guide](docs/README.md) · [Lean sources](src/)

In discrete-time temporal deontic STIT logic (DTDS), a formula can constrain what agents do, what they ought to do, and what holds on every history still possible now. We prove that **satisfiability over interpreted systems is 2-EXPTIME-complete**. [Rong and Ding, §4.4](https://arxiv.org/pdf/2510.22175v3#page=19) proved a 2-EXPSPACE upper bound and proposed the time classification.

The unrestricted historical fragment already has a counterpart in [temporal epistemic logic with perfect recall](https://arxiv.org/pdf/cs/0208033#page=7). Our lower bound still works with **one letter and three occurrences of historical necessity**. Counting occurrences connects the decision problem to the branching that a model must provide. We then fix a single frame for an entire fragment. A [Lean 4 generator](src/SingleTest.lean) gives an optimal formula testing that frame for universality whenever a finite test exists.

## From satisfiability to branching

Historical necessity $\Box A$ quantifies over histories equivalent at the current time. Classes can split as time advances and can never merge. Write $X$ for the next time and $\Diamond$ for the dual of $\Box$. Consider

$$
\Diamond Xp \land X\Box\neg p.
$$

On some history possible now, $p$ holds at the next step. At that step, every history still possible from the designated history makes $p$ false. The witness to the first conjunct must therefore have left the class. This [two-occurrence example](src/Sharp.lean#L49) explains why a fixed accessibility relation, as in [static PTL × S5](https://arxiv.org/pdf/2408.08557#page=3), misses even a very small formula.

Keep only Boolean connectives, next, strong until and historical necessity. Count occurrences in the expanded syntax tree, including one for each diamond. With **at most two** occurrences, satisfiability is [EXPSPACE-complete](src/ExpSpace.lean#L22), even with exactly two and one propositional letter. **Three** suffice for [2-EXPTIME-hardness](src/DTDSComplete.lean#L22) with [one letter and historical modal depth two](src/AlternationResult.lean#L13).

There is a precise semantic change. With two occurrences one can force the designated class to shrink at every step. With three one can force **every history in the initial class to keep branching arbitrarily late**. [Three are necessary for this property](src/Sharp.lean#L22). Minimality for the time lower bound would additionally require separating the two complexity classes.

The [full upper bound](src/DTDSComplete.lean#L43) handles a finite nonempty set of agents supplied in the input, independent choices, joint action by intersection and obligations. It extends the scope of [single-agent perfect-recall tableaux](https://doi.org/10.1007/978-3-642-36039-8_8). Both completeness proofs connect the semantics to deterministic single-tape deciders on arbitrary bit strings and polynomial-time many-one reductions. [Proof outline](docs/notes/Complete.md) · [Two occurrences](docs/notes/ExpSpace.md) · [Prior work](docs/notes/PriorArtAudit.md)

## What the frame must supply

Fix a frame and a history at time zero. Write $U_k$ if every satisfiable pure historical formula with at most $k$ occurrences can be satisfied at that same point. Each formula gets its own valuation, which can depend on both history and time. A test asks whether a formula can be satisfied at this point by some valuation.

**No finite test exists exactly when** $k=2^p+p$ for some positive integer $p$. The first failures are 3, 6, 11, 20 and 37. Even an adaptive procedure that can query all jointly realizable truth vectors for finite lists cannot recognize those levels by finite acceptance. At every other level a single formula suffices.

[`Spectrum.compile`](src/SingleTest.lean#L34) takes a budget and returns a formula with the fewest possible occurrences, or `none` at a failure. A separate satisfiability check on the given frame is still required.

| Input budget | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum occurrences in one test | 2 | — | 4 | 6 | — | 7 |

The recovery at four has a model-theoretic explanation. Distinct histories may stay equivalent forever and still carry different valuations. Count these histories as the multiplicity of one complete path. A binary frame can support $U_3$ only if, for every $n$, **some** path first leaving the designated branch between $n$ and $n+1$ has multiplicity at least $n+1$. One frame attains this bound on **every** departing path simultaneously.

The non-recognition proof uses a second universal binary frame with a finite multiplicity bound at each departure time. Given any finite list of queries, we can [replace a sufficiently late subtree](src/ThreeProbe.lean), preserving every observable truth vector while violating the multiplicity requirement there. At four occurrences a third successor is necessary, and a frame with no such duplicate histories suffices.

[The general equivalence](src/SeparationCriterion.lean#L33) holds for $k\ge 2$. Finite recognition is possible exactly when requiring distinct histories eventually to separate never raises the minimum branching degree for $U_k$. [Classification](src/HistorySpectrum.lean#L22) · [Exact multiplicities](src/TightFibre.lean#L94) · [Proof and examples](docs/notes/HistorySpectrum.md) · [Related work](docs/notes/HistoryPriorArt.md)

## Check the proofs

Use [Lean 4.8.0](lean-toolchain) and Python 3.10 or newer. No Mathlib checkout is needed. In a fresh clone, run the following from the repository root.

```sh
python -B verify.py
LEAN_PATH=.build/checked lean -DwarningAsError=true examples/Check.lean
```

[The first command](verify.py) rebuilds 453 proof modules with warnings treated as errors, audits 5,334 named theorems including helper lemmas, and runs 142 Lean evaluations and five Python checks. [The second](examples/Check.lean) prints the precise statements, selected axiom dependencies and the generator outputs. The final list should be `[3, 6, 11, 20, 37, 70]`. [PowerShell and audit details](docs/README.md#lean) · [Declaration index](results/theorems.csv)

## Related results

**An S5 model bound.** The [AAAI-17 bound, Theorem 2](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=3), allows two worlds for a formula that needs three. Under a box, different worlds can require different disjuncts. We give an [unbounded family and a corrected recurrence](docs/notes/S5Degree.md) for unflattened negation normal form. [Independent check](src/S5Review.lean#L111) · [Scope and earlier work on K](docs/notes/S5Review.md)

**Testing a translation.** Two theories may agree on each observation separately while disagreeing on which observations can hold together. Given required and permitted truth patterns, [the checker](docs/notes/Fidelity.md) finds a smallest set of observations exposing a mismatch. A [separate test](docs/notes/Conservation.md) distinguishes preserving old consequences from extending each old model on its original frame in a bounded temporal fragment.

[English proof map and literature](docs/README.md) · [Review of priority claims](docs/notes/Priority.md). These comparisons identify the specific results proved here. Priority remains subject to independent review.

[Anthropic data use opt-out](ANTHROPIC-OPT-OUT.md)

## 中文

[论证形式化的研究方法](docs/methods/README.md)说明怎样从文本确定需要保留的判断。[有限检查器](docs/methods/Checks.md)检验候选模型能否同时容纳它们，以及一条推论在撤去特定理由后是否仍然成立。独立测试请运行 `python -B examples/test_readings.py`。

### DTDS 的可满足性与通用框架的有限检验

[English](#dtds-satisfiability-and-finite-tests-for-universal-frames) · [复核](#复核) · [研究索引](docs/README.md#按问题查找证明) · [Lean 源码](src/)

离散时间道义 STIT 逻辑（DTDS）可以表达主体做了什么、应当做什么，以及此刻仍可能的所有历史共有的事实。[Rong 与 Ding 的论文 §4.4](https://arxiv.org/pdf/2510.22175v3#page=19) 给出了可满足性的双指数空间上界，并预期可以取得双指数时间完全性。本库证明了这一预期。**在解释系统上，DTDS 可满足性是 2-EXPTIME 完全的。**

不限制历史必然次数的纯历史片段，在[具有完美记忆的时序知识逻辑](https://arxiv.org/pdf/cs/0208033#page=7)中已有对应结果。本库把时间困难性压到**一个命题字母、三处历史必然**。按出现次数限制公式，可以追踪判定代价和模型所需分叉的变化。再固定一个框架和起点，就可以考察它能容纳哪些片段的全部可满足公式。为此我们构造了[检验公式生成器](src/SingleTest.lean)，并确定了哪些层级无法用有限次检验辨认。

### 核心成果与贡献

**一条公式怎样迫使历史分开。** 历史必然 $\Box A$ 要求同一时刻与指定历史等价的所有历史都满足 $A$。这些等价类随时间只能细分，不能合并。用 $X$ 表示下一时刻，用 $\Diamond$ 表示历史可能。考虑

$$
\Diamond Xp \land X\Box\neg p.
$$

第一个合取项要求，当前可能的历史中，至少有一条在下一刻使 $p$ 成立。第二项要求，到下一刻，与指定历史仍同类的每条历史都使 $p$ 为假。因此，第一项所需的那条历史此时已与指定历史分开。[这个例子](src/Sharp.lean#L49) 只用两处历史算子，已经超出[静态 PTL × S5](https://arxiv.org/pdf/2408.08557#page=3) 的固定关系所能实现的范围。

只保留布尔运算、下一步、强直到和历史必然。按展开后的语法树计数，每个菱形也计一处。至多两处时，可满足性是 [EXPSPACE 完全](src/ExpSpace.lean#L22) 的，即使限制为恰好两处、一个命题字母也成立。[三处、一个字母、历史模态深度二](src/AlternationResult.lean#L13)，已足以达到 [2-EXPTIME 困难性](src/DTDSComplete.lean#L22)。

两处可以迫使指定历史所在的类每步缩小。要迫使**初始类中的每条历史在任意晚的时刻之后仍会分叉**，[最少需要三处](src/Sharp.lean#L22)。这个语义下界无须假定复杂度类分离。若要证明三处也是达到上述时间困难性的最少次数，还须证明 EXPSPACE 与 2-EXPTIME 不相等。

[完整语言的上界](src/DTDSComplete.lean#L43) 处理输入给出的有限非空主体集、行动独立性、按交集解释的联合行动及义务，扩展了[单主体完美记忆表法](https://doi.org/10.1007/978-3-642-36039-8_8) 所处理的范围。两项完全性证明都从任意输入位串接到确定型单带判定机及多项式时间多一归约。[完整推导](docs/notes/Complete.md) · [两处片段](docs/notes/ExpSpace.md) · [文献对照](docs/notes/PriorArtAudit.md)

### 固定框架需要提供什么

在时刻零固定一个框架和指定历史。记 $U_k$ 为逐式普适性，即任意一条在某个框架上可满足、至多用 $k$ 处历史算子的纯历史公式，在这个固定起点也能满足。每条公式可以另选赋值。一次检验询问某条公式能否在这里满足。

**有限检验恰在 $k=2^p+p$ 且 $p$ 为正整数时失效。** 最初几个失效点是 3、6、11、20、37。即使每轮都能查一组公式在同一赋值下所有可共同实现的真假向量，再按答案调整下一轮查询，也无法在这些层级用有限步接受全部且仅有的正例。其余层级都能用单一公式检验。

把次数上限交给 [`Spectrum.compile`](src/SingleTest.lean#L34)，它会生成历史算子出现次数最少的检验公式，失效时返回 `none`。生成后仍须判断这个公式在指定框架上能否满足。

| 输入上限 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| 单一检验公式最少需要的次数 | 2 | — | 4 | 6 | — | 7 |

四处时检验恢复，可以从模型构造看出原因。不同历史可以始终同类，却承载不同的原子读值。沿同一条完整路径始终无法分开的历史名有多少，便是这条路径的重数。满足 $U_3$ 的二叉框架必须在每个时刻 $n$ 都有**至少一条**于 $n$ 到 $n+1$ 间首次离开指定分支的路径，其重数不低于 $n+1$。一个固定框架可以让**每一条**离开路径同时达到相应下界。

不可有限检验的证明另用一个三处通用的二叉框架，每个离开时刻都有相应的有限重数上界。给定任意有限查询表，都可以[替换足够晚才分出的一棵子树](src/ThreeProbe.lean)。查询所能观察到的全部真假向量保持不变，替换处的重数却已不够。到四处时，框架至少需要三叉，此时不同历史最终都分开也能实现普适性。

[一般定理](src/SeparationCriterion.lean#L33) 表明，当 $k\ge 2$ 时，能否有限检验，恰好取决于要求不同历史最终分开是否会提高实现 $U_k$ 所需的最小分叉度。若不提高，就能有限检验。[完整分类](src/HistorySpectrum.lean#L22) · [精确重数](src/TightFibre.lean#L94) · [模型构造与算例](docs/notes/HistorySpectrum.md) · [文献对照](docs/notes/HistoryPriorArt.md)

### 复核

使用 [Lean 4.8.0](lean-toolchain) 和 Python 3.10 或以上版本，无须安装 Mathlib。在新签出的仓库根目录运行下列命令。第一条重建 453 个证明模块，检查 5,334 条命名定理（含辅助引理）的公理依赖，运行 142 项 Lean 求值和五项 Python 检查。第二条打印所选定理的准确陈述、公理依赖和生成器结果。最后一行应为 `[3, 6, 11, 20, 37, 70]`。

```sh
python -B verify.py
LEAN_PATH=.build/checked lean -DwarningAsError=true examples/Check.lean
```

[检查程序](verify.py) · [Lean 示例](examples/Check.lean) · [PowerShell 与复核说明](docs/README.md#lean) · [声明清单](results/theorems.csv)

### 相关工作

**S5 模型界。** [AAAI-17 印本定理 2](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=3) 给一条实际需要三个世界的公式只分配了两个世界。外层的必然算子使同一析取在不同世界被迫选择不同分支。本库给出未展平的否定正规形上的[无界反例族与修正递推](docs/notes/S5Degree.md)，并[直接复核翻译](src/S5Review.lean#L111)。[原界的适用范围及 K 的先例](docs/notes/S5Review.md)

**形式转换的语义检查。** 两套理论可以逐项同意每个判断的可能取值，却容许不同的联合读值。给定必须保留和允许出现的组合，[检查器](docs/notes/Fidelity.md) 能找出显示差异所需的最少观察项。[另一项检验](docs/notes/Conservation.md) 在限定的时序片段中区分保留旧语言的后承和在原框架上扩张每个旧模型。

[完整研究索引](docs/README.md#按问题查找证明) · [学术先例与贡献范围](docs/notes/Priority.md)。各项增量以所列文献和命题为准，学术优先权尚待独立复核。

[拒绝 Anthropic 抓取和使用数据](ANTHROPIC-OPT-OUT.md)
