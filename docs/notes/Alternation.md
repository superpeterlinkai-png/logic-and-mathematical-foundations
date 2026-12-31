# 从确定性双指数时间到 DTDS 的有限归约生成器

[最终定理](../../src/AlternationGeneration.lean) · [输出的语义与形状](../../src/AlternationResult.lean) · [源语言定义](../../src/AlternationProgram.lean) · [有限扫描到五式](../../src/TapeCompiler.lean) · [三处历史算子](../../src/ThreeResult.lean)

## 1　结果与量词

令 $L$ 为布尔串到布尔值的函数。§2 指定的某台固定单带机若在每个输入 $x$ 上至迟于 $2^{2^{p(|x|)}}$ 步给出 $L(x)$，其中 $p$ 由自然数常数、恒等函数、加法与乘法生成，则存在一个只含**有限数据**的生成器 $G$ 和一个多项式 $q$，对所有 $x$ 同时成立以下各项。

- $G$ 生成的规范位串 $s$ 编码一个单主体公式 $f$。实际执行 `Pipeline.decideBits s` 的布尔结果等于 $L(x)$。
- $f=\Box(\mathrm{uniform}\land g)$。$f$ 只有一个命题字母，三处历史算子，最大深度二。外层 $\Box$ 的参数中按树序遇到的两处 $\Box$ 的参数依次为 $p_0,X^{12}p_0$。对任意非空、可枚举且有可判定相等性的有限主体类型，$f$ 可满足当且仅当 $L(x)$ 为真。
- 在固定满二叉树上，为节点赋一个命题字母的真值，使**所有**无限路径都满足 $g$，也等价于 $L(x)$ 为真。$g$ 中只有一处 $\Box$，参数是 $X^{12}p_0$。这份较短的公式用到树语义已经提供的根上全路径量化和节点取值的一致性。
- $|s|$ 和 §5 列明的生成计数都至多为 $q(|x|)$。对同一位串，已有判定器的计数至多为 $2^{2^{6q(|x|)+8}}$。

主声明是 `Foundations.Alternation.finite_lower`，结果字段见 `ReductionAt`。中间结论 `Program.reduction` 可直接用于一台给定的机器和一个给定的多项式。`finite_lower` 又将机器相关的有限表和多项式本身化为生成器可读取的数据。没有把交替空间刻画、交替接受与行制胜的等价、可用的行表示或归约正确性列为前提。

## 2　从机器的一步到原点的一格

[Alternation.lean](../../src/Alternation.lean) 中的 `Program Q Γ` 给出状态、空白、输入字母的写法、部分输出和一张确定转移表。状态集 $Q$ 与带字母集 $\Gamma$ 在 `DoubleTime` 中有穷。单带向右无限，原点左移仍在原点。一次转移读取当前状态与头下符号，写入新符号，更新状态并左移、停留或右移。输出为 `some b` 后保持状态和带内容，每步把头向左移一格。未决定用 `none` 表示。判定时限要求正、负两类输入都得到明确答案。

每格由带符号和可选的头状态组成。`Program.local_step` 按头在中心、右邻、左邻或三个位置以外分情形，证明局部函数与全局的一次读写移动相符。原点的左邻参数重复中心，在非头分支中忽略它。`evolution_eq` 逐步恢复整个计算。若时刻 $t$ 已有答案，`head_bound` 给出头位置至多为 $t$，`returning` 给出继续 $s$ 步后的位置为原位置减 $s$，下截到零。故 `origin` 允许在任意 $H\ge 2t$ 从原点读出答案。

这一步的时间余量有实际作用。若机器第一步决定并右移，此时状态在第 1 格。原点尚无头，读取该格的可选状态只会得到 `none`。下一步返回后原点才带有该答案。

## 3　回溯核验与空间

Chandra、Kozen 和 Stockmeyer 的 [“Alternation”，JACM 28(1), 1981，第 122 页定理 3.4，第 124–125 页证明](https://users.cs.fiu.edu/~giri/teach/5420/f01/papers/p114-chandra.pdf#page=11) 从单带计算的符号表回溯。原文把状态单列成一个符号，用四个前驱符号，先猜时间和位置。这里状态附在头下符号上，§2 又固定了输出位置和检查时刻，因而每次只猜左、中、右三格。

记 $Y(t,j)$ 为格值，$C(t,j,a)$ 为“声称 $Y(t,j)=a$ 的核验状态有有限接受树”。[AlternationCheck.lean](../../src/AlternationCheck.lean) 的 `Check.at_succ` 证明

$$
\begin{aligned}
 C(t+1,j,a)\ \longleftrightarrow\ \exists l,c,r.\quad
 &F([j=0],l,c,r)=a \\
 {}\land{}& C(t,j\dot-1,l)\land C(t,j,c)\land C(t,j+1,r).
\end{aligned}
$$

$\dot-$ 为截断减法。`probe` 用二叉存在分支逐项选择固定表中的三元组。三元组定下后，先全称分出左侧与余下两侧，再全称分出中心与右侧。第二个全称分支沿用已经猜定的值。`sink_iff` 从有限接受树归纳证明自环只能凭终态接受。时间归零时，每步将输入轨左移一格，同时把 $j$ 减一，直至能在原点作比较。`at_zero`、`test_iff` 和 `output_iff` 分别证明初始读取、逐格双向核验和最终判断。

[AlternationBits.lean](../../src/AlternationBits.lean) 与 [AlternationCounter.lean](../../src/AlternationCounter.lean) 把上述指令编译为 [Tape.Rule](../../src/Tape.lean)。令 $W=2^r$。每格存有限控制、时间和地址各一位，以及输入轨的一格。严格左侧全一给出进位，严格左侧全零给出借位，两端扫描连同本格给出整条轨道是否为零。物理右端以空白补入。`right_input` 需要初始输入装得下。若宽度为一而输入含两个不同字母，第一次左移就可能丢失第二个字母。

初始 $H=2^W-1$，时间轨全一，地址轨全零。`Check.nonexpanding` 在每种控制状态和两个分支上证明 $t+j$ 不增。于是每次读寄存器时都满足 $t,j<2^W$。`Control.step_eq` 验证一整步，`refine_accept` 用这个不变量在两个方向上搬运有限接受树。证明里记录已经左移的次数以描述原输入上相应的偏移量，物理行上无此额外寄存器。两条轨道只用 $2W$ 位，其余每格信息来自固定有限集。

取 $n=|x|$，$r=p(n)+n+2$。`room` 证明 $n+1\le 2^r$ 及 $2\cdot2^{2^{p(n)}}\le H$。空串在第 0 格留下带初态的空白。`Program.five` 经 `Tape.Rule.rows` 接入五式。`rows_iff` 证明以 $b$ 为核验目标时行制胜等价于 $L(x)=b$。最终取 $b=\mathrm{false}$，抵消 `Three.reduction` 的一次否定。这不要求把一个可能不停止的识别器直接取反。

这里的空间是具体扫描行的空间 $O(W)=O(\log(H+1))$，$H$ 是经过填充的时间上界。$p(n)$ 很小时，$W$ 可远大于原来 $2^{p(n)}$。本结果只用到指数空间足够，未证明任意给定 $T$ 下的最紧常数，也未重建 CKS 的反向定理。

## 4　固定表与生成器

`IsPoly p` 约束的是函数的值。若直接调用一个与多项式外延相等的任意程序，不能从这个命题取得其运行时间。[AlternationArithmetic.lean](../../src/AlternationArithmetic.lean) 的 `Arithmetic.reify` 给出同值的有限加乘树。`evaluated` 证明一元列表复制和逐次复制实现加乘，`cost_poly` 逐子树建立遍历计数的多项式界。即使某个大中间值最后乘以零，取得它的费用也会计入。

[AlternationFixed.lean](../../src/AlternationFixed.lean) 将固定机器的有限枚举、相等判断、局部转移、左右端点和接受判断制成布尔表。首行有六种表项来源，分别是默认空白、空输入头格、两种有头字母和两种无头字母。`Program.frozen` 证明固定表生成的 `Input` 与原构造相等，连地址表中的索引也相同。所有表都在对 $x$ 取全称量词之前固定。枚举有重复项不影响正确性，常数取决于实际表长。这里按**固定语言的一台固定机器**计算归约复杂度。若机器描述也作为输入，表长不能当作常数。

## 5　已计支出与通常时间

[AlternationAddress.lean](../../src/AlternationAddress.lean) 的 `Print.halve` 每次消费两个一元单位，得到商和余数。对 $i\le m$、$j<r$，第 $j$ 位的计数至多为 $(j+1)(i+2)$。一整个地址至多使用

$$
 A(m,r)=1+r\big((r+1)(m+2)+1\big)
$$

次计数。`word_ok` 只对输入的至多 $n+1$ 个位置逐个写地址，剩余空白共用一个末项。左右端点分别直接写 $r$ 个零和 $r$ 个一。生成过程不展开 $W$ 格，也不计算 $H$。

[AlternationGeneration.lean](../../src/AlternationGeneration.lean) 的 `Generator.generate` 同时返回位串和计数。计数相加的项目为

1. 一元算术树的遍历计数。
2. 逐地址取位和输入表递归的计数，至多 $1+(n+1)(A(n+1,r)+1)$。
3. 三次输入遍历的额度 $3(n+1)$。
4. `visits` 对五式输入长度、有限迹树、重命名前后两棵主式树、单字母全式与其嵌入、写出的位串计数。

令 $s$ 为 `Fixed.sourceBound` 给出的源长上界。`source_poly` 展开为机器常数、$n+1$、$r$ 及 $(n+1)r$ 的和。末端位长至多为 $2+13(13\,\mathrm{Input.bound}(s)+400)$。`visits_bound`、`limit_poly`、`emitted` 给出同一生成器的上界。`Program.generated` 和 `finite_lower` 将这一结果与 §1 的全部语义、形状及判定结果合并。

[印字程序](Front.md) 给出了同一个输出的多项式时间实现。`PrintLower.printable` 逐步支付取位、构造、顺序扫描与复制，`Single.print_origin` 计入单带输出、擦除和归零。`Generator.limit` 的构造访问量和机器的时间多项式分别证明。[DTDS.exact_lower](../../src/DTDSComplete.lean) 将机器存在性与逐输入的归约规格放到一起。

## 6　复核

这十个 `Alternation*.lean` 模块用 Lean 4.8.0 和 `-DwarningAsError=true` 独立编译。100 条具名定理逐项检查公理依赖，仅见 `propext`、`Quot.sound` 与 `Classical.choice`。重查时从 `finite_lower` 依次回查 `Program.generated`、`Program.rows_iff`、`Program.five`、`Check.physical_iff` 及 `Program.origin`，即可分清闭合生成器、五式表示、物理行、交替核验与源机局部演化的依赖。

