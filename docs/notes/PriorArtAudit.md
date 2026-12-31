# DTDS 的时间界、历史必然次数与分叉门槛

核对至 2026 年 12 月 30 日。以可满足性、框架条件和展开后的语法树为比较单位。以下对读的是文献中列出的定义、定理和证明段落。具体翻译与反例若由这里补出，分别注明。

| 本库结论 | 已有结果覆盖到何处 | 此次未定位到同范围先例的部分 |
|---|---|---|
| [完整语言](Complete.md) 2-EXPTIME 完全 | 不限次数的纯历史片段有等价的知识逻辑结果。完整语言的普通下界可直接推出。单主体完整上界也可由旧结果简短推出 | 有限非空主体、各行动独立、联合行动取交、解释系统不补全路径时的统一时间上界。形式化另含位串、判定机和输出机 |
| [单字母三处](Sharp.md) 2-EXPTIME 困难 | 交替机、两层知识、单变量 CTL* 困难性、单字母时间分块均有先例 | 逐时细分、原子可依历史、单字母、整树仅三处历史必然、内式固定为 $p$ 与 $X^{12}p$ 的联合限制 |
| [单字母两处](Two.md) EXPSPACE 完全 | 静态关系的一般上界已有。最外层为 $\Box$ 的两处上界经极性化简即可得到 | 两处位置不限和严格嵌套处同极性时的上界，以及仅一次内部单字母查询的安全性下界 |
| [分叉与宽度](SampleThreshold.md) | 细分表示分支、有限字计数、用公式迫使无穷多条历史都有先例 | 主类每步缩小最少两处，全初始类持续分叉或超过任意线性界最少三处，以及[同一短式的逐层最小宽度](FibSplit.md) |

## 1　原问题的范围

[Rong 与 Ding，arXiv:2510.22175](https://arxiv.org/abs/2510.22175) 列出 v1、v2、v3，末次修订为 2025 年 11 月 12 日。以下取 [v3，定义 1、3、4，PDF 第 5–8 页](https://arxiv.org/pdf/2510.22175v3#page=5) 及 [§4.4，第 19 页](https://arxiv.org/pdf/2510.22175v3#page=19)。定义 4 的 $U(\varphi,\psi)$ 先写目标、后写维持条件，允许立即实现。下文中缀 $\psi\,\mathsf U\,\varphi$ 用通常的相反参数序。作者先给双指数规模的前模型，再逐个枚举，得 2-EXPSPACE 上界。文末预期可由参考文献 [26]、[27] 的证明改造得到 2-EXPTIME 完全性。这里有明确预期，原文没有写出该时间算法。

[`DTDS.end_to_end`](../../src/DTDSComplete.lean) 同时量化任意规范输入包，主体数包含在输入内。单主体和任意固定正主体数的普通困难性已由下面的知识逻辑结果给出，因为 `Recall.forget`、`Recall.extend` 对每个非空有限主体集都可用。若固定主体数不是一，把纯历史公式重新打包到该固定主体集即可。`DTDS.exact_lower` 的额外内容可在 [`ReductionAt`](../../src/AlternationResult.lean) 核对，那里限制了实际输出的语法。二者的强度须分开报告。

### 义务可以消去

这是按原文 D5–D8 与第 7 页许可行动解释补出的多项式归约。对每个用到义务的主体 $i$ 引入新原子 $d_i$，译 $O_i\varphi$ 为 $\Box(d_i\to\varphi^*)$，全式另合取

$$
\Box G\bigwedge_i\big(\Diamond d_i\land(d_i\to[i]d_i)\big).
$$

取 $d_i(u)$ 当且仅当 $uR_{O_i}u$。D5、D8 保证在同一历史类内，任一点 $w$ 都满足 $wR_{O_i}u$ 当且仅当 $d_i(u)$。D6 保证至少有一个许可点，D7 保证许可扩展到整个个人行动类。反向令 $wR_{O_i}u$ 当且仅当 $wR_\Box u$ 且 $d_i(u)$。只保留求值点的初始类及其未来即可，D1、D3、D4 保证这些点对后续所需关系封闭。四条义务条件都成立。此译法会增加历史算子和原子，只用于完整语言。查重须把无义务的同类语义也包括在内。

### 单主体可以把两种关系排进同一条时间线

这是本次从已知定理补出的第二个推论。消去义务后，唯一的个人行动就是联合行动。把 $R^t_\Box$ 放到 $2t$，$R^t_{[1]}$ 放到 $2t+1$，由 D1、D3、D4 得到逐时细分的一条等价关系链。反向交错读取它们，唯一主体的 D2 自动成立。

目标语言只要一个历史关系 $K$。加新原子 $e$，根上要求 $K(e\land G(e\leftrightarrow X\neg e))$。对子式 $\chi$ 引入 $q_\chi$，在 $KG$ 下要求每个偶位 $q_\chi\leftrightarrow Xq_\chi$，并在偶位要求 $q_\chi$ 等价于下表中的右侧。根上再要求 $q_f$。布尔运算照常对子式名运算。

| $\chi$ | 偶位的定义 |
|---|---|
| $p$ | $p$ |
| $\Box\varphi$ | $Kq_\varphi$ |
| $[1]\varphi$ 或 $[\mathrm{Agt}]\varphi$ | $XKq_\varphi$ |
| $X\varphi$ | $X^2q_\varphi$ |
| $\psi\,\mathsf U\,\varphi$ | $(\neg e\lor q_\psi)\,\mathsf U\,(e\land q_\varphi)$ |

奇位读到的是同一条历史在紧邻偶位的子式值，故 $XKq_\varphi$ 正好遍历该处行动类。直到只能在偶位实现，过渡的奇位不受维持条件约束。按子式归纳即得两向保满足，局部定义仅引用直接子式名，长度多项式。采用 [Ajspur 与 Goranko 的定理 3](https://philarchive.org/archive/AJSTDM#page=13) 就有单主体上界。两个主体各有两种独立行动时，同一时刻四个组合可以构成两行两列。行等价与列等价互不包含，无法依这个办法依次排进细分链。

### 多主体的相邻工作

- [Ciuni 与 Lorini 2018，作者稿定义 10–14、定理 3–5、式 (2) 与图 4](https://iris.uniroma3.it/bitstream/11590/402165/1/Comparing%20semantics%20for%20temporal%20STIT%20logic.pdf#page=16) 比较解释系统、离散 Kripke 模型和指定历史束。定义 11 要求环境决定原子，PDF 第 17 页的时间算子为严格未来与严格过去 $G,H$。第 19–20 页已给出补全分支会改变有效式的例子。
- [Boudou 与 Lorini 2018，定义 2.2–2.3、§6、定理 9.5](https://www.ifaamas.org/Proceedings/aamas2018/pdfs/p381.pdf#page=2) 的时间完全性结论限个人片段，原子由时刻决定，历史取全部极大链。§6 对任意群体的不可判定性也不能移到这里只有个人与全体两个层级的语言。即使只看纯历史式，$p\land\neg\Box p$ 就可区分原子的两种约定。
- [Lyon 与 van Berkel，v2 定义 1](https://arxiv.org/pdf/2402.03148v2#page=7) 的道义 STIT 判定语言没有 $X,U$。[清华 2025 年 2 月 27 日报告摘要](https://tsinghualogic.net/JRC/tsing-cha-past-session-from-2025/) 讨论单主体、$X,F$ 和指定历史束的公理化。[McCabe-Dansted 与 Reynolds 2015，BATL*](https://doi.org/10.1007/978-3-319-24312-2_3) 的[摘要](https://www.researchgate.net/publication/300254129_A_Tableau_for_Bundled_Strategies) 报告策略语言的 2-EXPTIME 结果。未取得其全文，尚未核实能否用该策略量化保持当前个人行动与联合行动的取值。

## 2　知识逻辑和非局部历史束语义

[Ajspur 与 Goranko，ICLA 2013](https://doi.org/10.1007/978-3-642-36039-8_8) 的[带附录作者稿](https://philarchive.org/archive/AJSTDM) 是直接的表法先例。定义 1–2 允许赋值依运行和时刻变化。同步加 no forgetting 等价于 $R_{t+1}\subseteq R_t$，另加 no learning 才得到静态关系。定义 5–8 用状态集组成等价类，对目标集中的各状态检查前驱，再检查直到任务。定理 1–3 给出正确性和双指数时间，定理 4 在 no learning 下压到指数空间。本库 [`Recall.tr` 与 `preserve`](../../src/Recall.lean) 把 $K$ 换为 $\Box$，互换直到的参数。任意历史集都可取以历史本身为常值的互异运行。反向以运行作历史即可。只讨论可满足性时，允许从任意时刻开始与截取后缀从零开始相容。

[Halpern 与 Vardi 1989，刊页 227–228，推论 4.3](https://www.cs.rice.edu/~vardi/papers/stoc86rj.pdf#page=33) 已用交替空间机证明单主体同步无遗忘下的双指数时间下界。第 227 页的 $\delta_6$ 已用 $K_1G(p_u\to K_1p_u)$ 统一同类真值，$\delta_7$ 用备选运行表示全称后继。下界证明使用多个字母及多次 $K_1$。[Halpern、van der Meyden 与 Vardi，表 1](https://arxiv.org/pdf/cs/0208033#page=7) 汇总的是有效性，经典否定连接可满足性与无效性，确定性时间和空间类均对补封闭。他们的 $ad$ 计不同主体知识算子的交替，同一 $K_1$ 再出现，甚至中间隔着时间算子，$ad$ 仍可为一。它不计整棵树上有多少处 $K_1$。

[McCabe-Dansted 与 Reynolds 2017，§§2–3](https://www.sciencedirect.com/science/article/pii/S1570868316301252) 对 NL-BCTL* 的非局部赋值、路径束和双指数时间表法同样构成先例。以下两向构造说明一般纯历史可满足性可以互用，且无须改动公式。

1. 给定该文的路径束，固定求值路径的起点，取束内从此点出发的路径作历史。到 $t$ 为止前缀相同就同类。原子读路径从 $t$ 起的后缀。束对取后缀及拼接封闭，所以从当前节点出发的每个备选后缀恰好都可接到这条前缀上。
2. 从 DTDS 出发，先限于初始类。直接记录各层历史类会把永远同类的两条历史合并。为此给历史 $g$ 配任意一条最终恒等于 $g$ 的历史名序列 $u$。第 $t$ 个节点取 $(t,C_t(g),u{\upharpoonright}t)$，边取这些路径的相邻节点，路径束取这些路径和全部后缀。任一后缀能由不断增长的标签恢复 $u$ 及其最终值 $g$，故原子可读原来 $g,t$ 的赋值。若两路径在某层同节点，前缀中的标签相同，记忆保证此前各层的类也相同，拼接仍属束。任取 $w\in C_t(g)$，保留标签前 $t$ 位后改为恒等于 $w$，就在同节点得到 $w$ 的后缀。按公式归纳得各时间和模态子式同值。

**此构造会改变分叉。** [`Sharp.unbounded`](../../src/Sharp.lean) 的 $\Box(FGp\land G\neg\Box p)$ 在 DTDS 可以由全程一个类满足，取历史 $i\in\mathbb N$，$t>i$ 时 $p$ 真。若把历史认作互异节点路径、以含当前节点的前缀定义同类，则同一公式会强制每条根路径持续分开。否则某条路径的类从某刻起恒定，其中路径在所有位置相同，只余一条，和 $FGp\land G\neg\Box p$ 冲突。可满足模型取所有最终恒为真的二进制串作边标签序列，$p$ 读下一条边，任一前缀仍有一条先走假边再恒真的路径。故把三处最小性移给以路径为历史的语义会出错。 [外延历史的机检](FibExt.md) 给出另一条两处公式，同时强制主类每步缩小、所有历史持续分开，并刻画全部两处式都可逐式赋值的固定框架。外延性使持续分叉的门槛降为两处，超过全部线性上界仍需三处。

## 3　计数限制需要重新核算

### 三处和一处

[Rybakov 与 Shkatov，定理 3.5–3.6，PDF 第 9–10 页](https://arxiv.org/pdf/1810.09142#page=9) 已给单变量 CTL* 的 2-EXPTIME 完全性。他们用 $B_m=\exists X A_m$ 替换变量，各次替换都会引入路径量词。[Johannsen 与 Lange，定理 1，PDF 第 4–8 页](https://www.ifi.uni-muenchen.de/institut/personen/jjohannsen/jj_papers/ctlp.pdf#page=4) 限制 CTL+ 中路径量词下的时间组合，编码多处用到路径量词。[Branching-depth hierarchies 的摘要](https://cris.huji.ac.il/en/publications/branching-depth-hierarchies/) 讨论嵌套深度的区分力。要从这些结果得到 [`Three.full`](../../src/Three.lean) 的约束，仍要控制全部展开后的出现次数及其内式。

[Demri 与 Schnoebelen，命题 3.3–3.4、推论 3.3](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DS-ICOMP2001.pdf#page=9) 已有单字母时间编码，并给单字母 $F,X$ 的 PSPACE 完全性。纯时间式无需历史算子即有此下界。至多一处的上界使用 [`Polarity.one_scope`](../../src/OneScope.lean) 对唯一出现的正负极性分开处理。固定满二叉树标记问题的根全称若从外部给定，就有额外语义条件，不能把 [`Three.path`](../../src/Three.lean) 的一处计数替代 DTDS 的三处。

### 两处和静态乘积逻辑

[Demri 与 Wałęga 2024，§2.3、引理 1、定理 5](https://arxiv.org/pdf/2408.08557#page=3) 说明 $\mathrm{PTL}\times S5$ 静态版本的 EXPSPACE 完全性及其与 Standpoint LTL 的归约。对外形 $\Box b$、$b$ 内至多一处的公式，若内部为正，缩成恒等关系，若为负，扩大到每时刻都使用初始关系，根量化范围不必扩大。见 [`Polarity.at_most_two`](../../src/Polarity.lean)。去掉固定根箱的限制后，不能直接复用这一步。$\neg\Box X\neg p\land X\Box\neg p$ 可以满足，却与任一恒定关系冲突。

[Hodkinson 等 2003，作者目录的论文摘要](https://www.doc.ic.ac.uk/~imh/frames_website/monodic.html) 也值得对照。静态全关系的 $\Box$ 可译为恒域一阶时态逻辑中的 $\forall x$，字母 $p$ 译成 $P(x)$。同一变量可重复约束，因而“一个变量”允许多个谓词和多次量化。该文报告一变量片段即使只留全局时态也有 EXPSPACE 完全性。检到[会议稿的铺砖证明](https://citeseerx.ist.psu.edu/document?doi=87c0d495788165240fae6c975032749c0ceb8ee8&repid=rep1&type=pdf)，抽取的符号破损，未把细部当作已核准的计数结论。

[Bollig、Függer、Nowak 与 Zeinaty，v2，2026 年 12 月 1 日，第 10 页定理 16](https://arxiv.org/pdf/2607.13981v2#page=10) 给出单次知识算子的 EXPSPACE 困难性。其输入含给定的有限 Büchi 自动机，唯一知识算子在标出的结束位置回查过去，隐藏标签由自动机控制。这里判断一个未来式能否找到满足模型。[`TwoColumn.sharp`](../../src/TwoColumnSharp.lean) 的输出还可以作如下不增加出现次数的书面化简。把 [原式 (1)](TwoColumn.md) 的 $x,y,a$ 合成 $A$，把 $z,b$ 合成 $B$，由 $G$ 对合取的分配律得

$$
\Box\big(A\land G(B\land(t\to\neg\Box p))\big).
$$

$A,B,t$ 只含一个字母、布尔运算和 $X$。因而安全性困难式还可只用一个 $G$，这一步保留内层查询位置与两处历史算子。原生成器的实际语法有三个 $G$。在恒定全关系上，同一式对应 $\forall x(A(x)\land G(B(x)\land(t(x)\to\exists x\neg P(x))))$。该对应给出单谓词、两次量化、末端只检查当前位的更窄比较范围。

两处不限位置时，[`Polarity.normal_signed`](../../src/TwoSpine.lean) 在主类外按离开时刻或单条历史分组，允许主类继续缩小。静态算法只能直接处理离开后的部分。[`DTDS.two_profile`](../../src/DTDSComplete.lean) 已给判定值、可数模型与空间数字界。按 [Two 第 6 节](Two.md) 原有证明，局部带操作和归约机的计时还含书面环节。此处仅据所引模块划分证据，后续机检须以对应新模块为准。

## 4　历史数、类数和出现次数

[Demri 与 Wałęga，§4.1 命题 6](https://arxiv.org/pdf/2408.08557#page=5) 已有 $G\Diamond_s(C_n\land p\land XG\neg p)$，迫使无限多迹，并在足够晚的时刻有至少 $2^n$ 种计数器赋值。去掉计数器后，只用 $G\Diamond(p\land XG\neg p)$ 就迫使无限多历史。每一时刻都要见证，且见证不能再用。取自然数作历史，关系恒全，历史 $i$ 仅在 $i$ 时为真即可。此时每层只有一个类。

[`LinearSplit.minimum`](../../src/LinearSplit.lean) 的条件是主历史每步都失去一条同类历史。`Sharp.minimum` 要求初始类中每条历史从任意晚的时刻起仍会分开。`SampleThreshold.threshold` 则对每个常数 $C$ 都要求某层类数超过 $1+tC$。后两项的下界分别靠主类外不再分裂的改模和 [`Sample.two_width`](../../src/SampleCount.lean) 的同时取样。上界可同用 [`FibSplit.formula`](../../src/FibSplit.lean)。这些都是模型性质的无条件最小次数。由两处 EXPSPACE 完全、三处 2-EXPTIME 完全不能无条件断定“达到 2-EXPTIME 困难至少三处”。这还取决于这两个复杂度类是否相等。

## 5　固定框架、路径补全与同极性片段

[Reynolds 2001，第 1022 页 §4.8](https://doi.org/10.2307/2695091) 已给出完整树与路径束的有效性差异。从每步存在后继得到一条极限路径，是已知原理。见[原子同值、完整性及独立反模型](BranchBoundary.md)。单靠这个原理不能推出同类原子允许异值时的最小出现次数。本库[三处式](FibFull.md)用一处历史算子在模型内强制相关原子同值，又由[两处固定框架](FixedFrame.md)给出下界。另一个三处式即使保留路径补全仍能[区分二叉和三叉](../../src/FibThird.lean)。这两个反例检验了不同的限制。

本轮还把 perfect recall、no forgetting、synchronous、EXPSPACE 与 polarity、negation、positive、path quantifier 交叉检索，并检索 universal frame、fixed frame、bundled、non-local、binary tree、number of paths、branching degree、Fibonacci 和历史必然的组合。对公开网页与 arXiv 全文索引中可定位的结果，区分给定模型的模型检查、任意框架可满足性、固定树上的节点标记，以及允许按整条历史赋值的固定框架问题。后两者尤其容易混淆。

优先复核的主张是用单个两处式识别所有适合两处片段的带根框架、同一检验式适用于严格内层全负片段、固定可数框架的逐层最优宽度、分离历史上的精确附加宽度条件，以及根外任意出现位置的同极性空间界。对完整 DTDS，重点是多主体上界及其原文模型条件。经典复杂度类、单变量编码、纯历史不限次数的复杂度、完整树与路径束之间有差别等都有更早工作。上述检索没有为本库的优先权提供排他证明。

## 6　检索范围与缺口

本次另用公开题名及通用术语检索，没有上传研究稿。查过 arXiv 正文索引、公开网页、[Ding 的研究目录](https://voidprove.github.io/research.html)、[清华报告目录](https://tsinghualogic.net/JRC/tsing-cha-past-session-from-2025/)、OpenAlex、Crossref 和 OpenCitations。用 DTDS、DT-STIT、TSTIT、bundled STIT、NL-BCTL*、synchronous perfect recall、no forgetting、no learning、PTL×S5、standpoint LTL、one-variable first-order temporal、single-variable CTL*、path quantifier、branching depth、occurrences、width 及中文“离散时间、道义、主事性、可满足性”等追查同题、异名和受限版本。未通过订阅库穷尽学位论文与会议稿。

[OpenAlex 原预印本](https://openalex.org/W7101769327) 的[前向查询](https://api.openalex.org/works?filter=cites:W7101769327) 和 [OpenCitations 的 DOI 查询](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2510.22175) 均返回零项。OpenAlex 用题名过滤反而漏掉原文，直接查 DOI 才能定位。对其他起点另按 OpenAlex 的 cites 过滤，取题名、年份与 DOI 或记录号，合计数包括跨起点重复命中。下表为实际返回的记录数，和网页显示的被引总数可能有差别。

| 起点与可复查查询 | 条数 |
|---|---:|
| [Boudou–Lorini](https://api.openalex.org/works?filter=cites:W2808100995)、[Ciuni–Lorini](https://api.openalex.org/works?filter=cites:W3147386043)、[van Berkel–Lyon 的 TDS](https://api.openalex.org/works?filter=cites:W2953743309) | 16、19、9 |
| [Halpern–Vardi 会议版](https://api.openalex.org/works?filter=cites:W2010508644)、[期刊版](https://api.openalex.org/works?filter=cites:W2055092188)、[Halpern 等](https://api.openalex.org/works?filter=cites:W1645519945) | 103、285、181 |
| [BATL*](https://api.openalex.org/works?filter=cites:W2236969929)、[Rewrite rules](https://api.openalex.org/works?filter=cites:W2565989685)、[非局部 CTL*](https://api.openalex.org/works?filter=cites:W1999942765)及[早期版本](https://api.openalex.org/works?filter=cites:W1888192111) | 0、2、15、3 |
| [Standpoint LTL](https://api.openalex.org/works?filter=cites:W4385437624)、[复杂度论文](https://api.openalex.org/works?filter=cites:W4403488013)、[单变量预印本](https://api.openalex.org/works?filter=cites:W2896904638)、[有限变量期刊论文](https://api.openalex.org/works?filter=cites:W4225423377) | 9、5、18、8 |

数量较大的集合按题名中的知识、时间、回忆、复杂度和可满足性等词筛选。表中数量只表示取回的书目条目。六组附加主题查询各向 OpenAlex 取前 50 条，实际返回 50、16、50、50、50、8 条。Crossref 仅 bundled temporal STIT 和 one-variable first-order temporal 两组各返回 30 条，其余四组 HTTP 429。Semantic Scholar 返回 429，Elicit 本账户未开通 API。这批数字独立于 [Priority 记录的旧批次](Priority.md)。Halpern–Vardi 1989 按扫描页核对。McCabe-Dansted 等 2019 的 Liverpool 全文链接本轮未读通，前述表法判断只依能打开的 2013 与 2017 文本。未检出同范围先行定理所支持的是继续送审的理由，仍可能有未合并版本或用其他语义表述的结果。
