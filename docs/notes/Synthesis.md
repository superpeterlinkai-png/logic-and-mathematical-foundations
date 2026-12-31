# 从有限迹综合到 DTDS 可满足性和两套可证性

[规格与轨迹](../../src/TraceGame.lean) · [策略](../../src/Strategy.lean) · [确定性与截止轮次](Determinacy.md) · [语法](../../src/Blocks.lean) · [大小](../../src/Encoding.lean) · [证明系统](../../src/Decision.lean) · [总定理](../../src/Integration.lean)

## 归约的结论

给定一个有限迹时态规格 $f$，每轮控制方先写 $k$ 位，环境看到本轮的选择后写 $m$ 位。控制方可以根据更早的环境回应行动。要求每条对局都有一个**非空**有限前缀满足 $f$。末轮编号从零起算。控制方具有这种策略记作 $\operatorname{Realizable}(f)$。

在任一非空有限主体签名中构造一个只用布尔运算、历史必然性 $\Box$、强下一步 $X$ 和强直到 $U$ 的公式 $E_f$。以下分别写 $H$ 和 $H^+$ 表示 [原系统与补入逆向模式的系统](Repair.md)。

$$
\operatorname{Realizable}(f)
\iff \neg\operatorname{Sat}(E_f)
\iff H\vdash\neg E_f
\iff H^+\vdash\neg E_f .
$$

这里的不可满足性在全 DTDS 解释系统类上判断。右边两个可证性是单主体推导。它们共享的公式没有个人行动、联合行动或义务算子，因此两套证明系统在此一致。一般公式仍会区分它们。`Integration.negative`、`old_synthesis`、`repaired_synthesis`、`check_agrees` 在 Lean 中连接这三个判断，`synth_correct` 给出布尔判定器的正确性。它判定有无制胜策略，未实现策略自动提取。

## 减少一个时刻，复用一位

[Recall §2](Recall.md) 保留用 $k+2$ 个时刻、独立停标与多个相位字母的推导。以下是另一个已经逐式机检的编码。

记 $L=k+1$，第 $i$ 轮在 $iL$ 开始。只用一个时钟 $P$、一个可分支位 $y$ 和 $m$ 个环境字母 $e_j$。在 $iL+1,\ldots,iL+k$ 依次读出控制位，在 $iL+k$ 读出全部环境位。在 $(i+1)L$ 再读取 $y$。若真，就检查刚完成的前缀。若假，就继续。这一时刻也是下一轮的起点。时间零规定 $y$ 为假。因此即使 $k=0$，第一次检查也至少包括一轮。

时钟约束 $D$ 由 $P$、最初的 $k$ 个后继点上 $\neg P$ 及 $G(P\leftrightarrow X^L P)$ 组成。写 $s=P\land y$，$C(z)=(z\to\Box z)\land(\neg z\to\Box\neg z)$。记

$$
B=C(y)\land\bigwedge_{j<m} C(e_j)\land\Diamond Xy\land\Diamond X\neg y.
$$

目标逻辑写 $U(\text{目标},\text{守卫})$，依 [Rong 与 Ding，定义 4 第 9 条及 UFix](https://arxiv.org/pdf/2510.22175v3#page=8)。第 5 页文字解释采用另一参数顺序。源规格的直到按惯例写守卫在前。控制位和环境位都从下标零算起。布尔运算递归保留，其余译式为

$$
\begin{aligned}
T(\mathrm{play}_j)&=X^{j+1}y,\\
T(\mathrm{reply}_j)&=X^k e_j,\\
T(X_f a)&=X^L(\neg s\land T(a)),\\
T(a\,U_f\,b)&=U(\neg s\land P\land T(b),\,\neg s\land(P\to T(a))),\\
E_f&=\Box\bigl(\neg y\land D\land G B\land(Fs\to\neg T(f))\bigr).
\end{aligned}
$$

为什么目标和守卫都含 $\neg s$？第一次 $s$ 出现在已经读完最后一轮的下一个起点。若只在守卫加条件，直到式仍能把该点当成终点，多读一轮。若只限制终点，守卫就允许越过该点。`Blocks.encode_iff` 将完整公式与轨迹树条件对齐，强下一步在末轮为假，直到允许当轮达成。

## 历史、策略及量词

存在环境策略能令每条对局的所有有限前缀失败，记为 `Avoid`。给定该策略，把历史取为从第一个后继开始任意的位流，按截至当前的前缀划分等价类。在回应位置用已写出的控制位计算环境回应。反过来，在根时刻的等价类中为每个有限控制历史选代表。$B$ 提供每个下一位的两个备选，同一时刻的回应由 $C(e_j)$ 固定。时间细分保留所有早先已记录的结果。取停标为真检查本前缀，再取假继续选择。如此定义的环境回应只依赖截至本轮的控制位。每个有限前缀都能找到代表，证明无须假设每条无限选择链都有共同代表。见 `TraceGame.tree_iff`。

`Encoding.sat_tree` 将该树与完整的解释系统相接。忘掉行动和义务后留下逐时细分的历史等价关系。反过来，所有个人关系和义务关系都取当前历史关系即可。`TraceGame.determined` 独立证明 $\operatorname{Realizable}(f)\leftrightarrow\neg\operatorname{Avoid}(f)$。`uniform_horizon` 给定制胜策略后得到适用于全部环境的有限时限。达到时限之前可以因对局而异选择停止轮次，见[量词反例](Determinacy.md)。

## 复杂度的依据

[行博弈归约](Challenge.md) 和 [有限接受树](RowTree.md) 提供了独立路线，绕过有限迹综合困难性的引用，见 [反审记录](Review.md)。下列项目保留原来的综合路线。[先后手及勘误](TurnOrder.md) 已将读入顺序的转换、严格前缀和可达前缀的差别接入 Lean。

- **外部定理。** 有限迹综合的双指数时间完全性见 [De Giacomo 与 Vardi 2015，定理 6](https://www.cs.rice.edu/~vardi/papers/ijcai15b.pdf#page=5)。先手约定及复杂度另核 [IJCAI 2024，§2](https://ijcai.org/proceedings/2024/0358.pdf#page=2)。2015 年定理的困难性援引交替机归约。本库不把外援定理计为自证。[TurnOrder](TurnOrder.md) 给出机检的先后手转换。
- **机检的归约。** `Encoding.depth_two` 证明 $E_f$ 的历史模态嵌套深度为二。若 $N$ 是源公式的结点数，`Encoding.quadratic` 对目标结点数给出 $N(k+25)+k(k+3)+20m+4k+120$ 的上界。`Integration.actual_bound` 把这个大小与实际搜索入口的子式表长相连，取否定恰多一个结点。`keep_size`、`up_size` 证明单主体两种译入不增结点数。[Flatten](Flatten.md) 再把内层历史算子的参数限制为正原子。
- **编码及成本。** 变量集合显式给出，或先把实际出现的字母连续重编号。前一种约定直接有 $k+m=O(n)$，后一种删除未用位时把删去的输入固定为零，反向忽略它们，不改变可实现性。若只给巨大二进制上界，直接按上界生成时钟没有多项式保证。递归生成译式只复制常数个连接符和长度 $O(k)$ 的下一步链，索引的二进制长度仍为多项式。确定性时间在取补下封闭。
- **上界。** [Tableau §5](Tableau.md) 的候选数和轮数已机检。显式实现可将每行写成长 $w$ 的位向量、每表写成长 $2^w$ 的位集。逐对扫描相容性和同块见证以建立邻接矩阵。每轮在存活诱导子图上对各通过条件反向搜索，最后同时删除不合格时刻。每轮只需候选点数及列数的固定次多项式时间。两套可证性均可调用固定双主体的可满足性判定，见 [Fine](Fine.md)。

由此，按上述编码，完整 DTDS 解释系统可满足性、历史深度二片段可满足性、原单主体可证性及修订单主体可证性均为 **2-EXPTIME 完全**。这是结合 Lean 定理、外援下界和手写成本论证得出的数学结论。[位串程序](../../src/Pipeline.lean) 现已将解析、生成、筛选和搜索的计数统一证明。其中完整 DTDS 的可满足性已有[统一单带机上的完全性证明](Complete.md)。本节关于可证性的推论另用证明系统的对应结果。Halpern 与 Vardi [1989，第 226–228 页](https://www.cs.rice.edu/~vardi/papers/stoc86rj.pdf#page=33) 的知识逻辑归约已有双层知识测试，不能把深度二本身当作独立的首创，详见[查重记录](Priority.md)。
