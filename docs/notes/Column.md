# 两处历史必然的 EXPSPACE 完全性

输入是任意有限位串。合法包只声明一个主体，只用命题字母 $p_0$，历史全称 $\Box$ 按语法树中的出现次数计数。布尔构造为否定与合取，时间构造为下一步和非严格强直到。行动、义务与大联盟算子都不在这个片段内。

[ColumnResult.lean](../../src/ColumnResult.lean)、[ExpSolve.lean](../../src/ExpSolve.lean) 和 [ColumnExactShape.lean](../../src/ColumnExactShape.lean) 给出三种语言的完全性。下表各声明都在 `Foundations.Machine.Bounded` 中。导入 `ColumnExactShape` 即可使用全部声明。

| 语言 | 可接受的公式形状 | 语义等价 | 完全性 |
| --- | --- | --- | --- |
| `language` | $\Box$ 至多两处 | `language_iff` | `complete` |
| `exactlyTwo` | $\Box$ 恰好两处，允许并列和嵌套 | `exactlyTwo_iff` | `exactlyTwo_complete` |
| `safety` | [TwoColumn.md](TwoColumn.md) 式 (1) 的精确树形 | `safety_iff` | `safety_complete` |

三条语义等价都要求输入等于某个合格公式的整个 `BitSyntax.packet (Encoding.embed (Fin 1) f)`，且该公式满足 `Interpreted.Sat`。包头、构造标签、索引和末尾必须全部合规。一个有效包如果落在所选片段以外，同样被拒绝。

[RetainSemantics.lean](../../src/RetainSemantics.lean) 把模型取为非空历史集与自然数时间的直积。可满足性要求存在一个满足框架条件的模型和其中一个使公式为真的点。历史全称在同刻的历史等价类上量化，未来的等价类只能细分。原子值可随历史和时刻变化。`Fin 1` 固定包头的主体数，模型的历史数没有相应限制。

## 单带模型与归约

`Complete K` 合并两个结论。`Single.StandardSpace K` 给出判定机，对每个也满足 `Single.StandardSpace` 的语言 $L$ 都有 `DTDS.Reduces L K`。这里借用 `DTDS` 命名空间下的多对一归约定义。源语言的空间条件由 `Bounded.Complete` 指定。

[CellClass.lean](../../src/CellClass.lean) 的 `Single.FirstSpace` 从第零格起计，输入长度至多 $2^{p(n)}$，首次给出正确答案前及该时刻的每个机头位置都严格小于 $2^{p(n)}$。首次答案后机器冻结。状态集与带字母表都有限，两个输入字母互异且均异于空白。机器和自然系数多项式 $p$ 在所有输入之前选定。`Single.standardSpace_iff` 把这一约定与 [TwoColumnMachine.lean](../../src/TwoColumnMachine.lean) 的 `ExpSpace` 对齐。

[ColumnPrint.lean](../../src/ColumnPrint.lean) 的 `TwoColumn.print_origin` 固定源机 $M$ 和多项式 $p$，用半径 $r=p(n)+n+2$ 输出 `(fromProgram M x).packet (radius p x.length)`。它按输入位置、地址位、块内槽位和固定的机器局部转移表生成语法树。长度为 $2^r$ 的带在模型里由历史表示。打印过程只需生成对地址的约束。参见 [ColumnPrint.md](ColumnPrint.md) 对初始带、进位、时间块与单带步数的核算。

`Single.AtOrigin` 要求首个停机时刻不超过一个固定多项式，机头回到零格，整个带恰好等于把输出字作为初始输入得到的带。`common_reduction` 同时给出这样的编码函数、输出位长多项式，以及对每个输入 $x$ 的结论

$$
\mathrm{language}(e(x))=\mathrm{exactlyTwo}(e(x))
=\mathrm{safety}(e(x))=L(x).
$$

归约的否实例也输出 `TwoColumn.SafetyShape` 公式，语法检查同样通过。`TwoColumn.ReductionAt` 还给出历史深度二、恰两处历史全称、字母上界一以及实际包和长度界。它的 `decision` 字段对任意非空有限主体集都成立。

## 从任意位串到公式和真值行

[ExpBasic.lean](../../src/ExpBasic.lean) 中 `K n a b` 的见证包含一个固定的有限栈程序。对每个 $x$，它只读到字 $a(x)$，输出 $b(x)$ 并恢复输入、清空工作栈。`Bit` 要求输出恰好是一位。`Small` 要求有统一多项式 $q$，使空间界至多 $2^{q(n(x))}$。[ExpLoop.lean](../../src/ExpLoop.lean) 的 `K.fixed` 将各次运行的界统一到这个数。证明中的公式、子式和顶点可随 $x$ 变化，程序取得这些对象的编码都要有相应的 `K` 证明。

[ColumnParse.lean](../../src/ColumnParse.lean) 的 `fragment` 对任意 $x$ 返回 `decide (Packet x)`。它有三步。

1. [ColumnParseHeader.lean](../../src/ColumnParseHeader.lean) 保留输入，复制到验证区交给 `Front.validate`。验证失败得到空字，验证成功才可能通过单主体包头 `10` 的检查。
2. [ColumnParseColumns.lean](../../src/ColumnParseColumns.lean) 在合法包上按前序枚举子式。每项保存该子式的完整编码，以字段边界隔开。相同子树出现几次就列几次。若包长为 $N$，本次遍历的栈程序有 $(N+256)^{10}$ 步的上界。
3. [ColumnParseCount.lean](../../src/ColumnParseCount.lean) 每遇一个历史全称记一，遇非零原子或其他模态记三，其余记零。累计到三或以上一律拒绝。[ColumnParseSpec.lean](../../src/ColumnParseSpec.lean) 的 `recover` 和 `boxes` 从两侧证明该判据。每个有限公式都有原子叶，故合格公式恰用 $p_0$。

设 $m$ 是公式的节点数。由 `Fragment.nodes_le` 有 $m\le N$。一行给各子式指派真值。[ColumnRows.lean](../../src/ColumnRows.lean) 枚举长度 $m$ 的位向量并对重复键取第一次出现的值，行表仍有 $2^m$ 项，允许重复。例如 $p_0\land p_0$ 的三列得到 `000`、`011`、`100`、`111` 各两次。这里只生成候选行，合取约束在后续检查。若子式表的编码长度为 $C$，生成行表所用的 `Front.Masks.vectors` 有 $(256+C+2^m)^{13}$ 步的上界。

[ColumnLocal.lean](../../src/ColumnLocal.lean) 中 `K.one` 检查否定、合取和历史全称。历史全称为真当且仅当当前掩码选中的每一行都使其直接子式为真。`K.link` 检查两行间的下一步和强直到。对于 `u = untilF b a`，$b$ 是目标，$a$ 是守卫。当前行 $q$ 与后继行 $r$ 应满足

$$
q(u)\;\leftrightarrow\;q(b)\lor(q(a)\land r(u)).
$$

检查器枚举子式和子式对，用完整编码相等判定构造关系，并按键读取位。`Fragment.raw_inj` 保证编码相等恰好对应公式相等。[FieldRead.lean](../../src/FieldRead.lean) 的 `readVector` 把查位落实为有限程序。

这个递推本身允许目标被无限推迟。[ColumnClock.lean](../../src/ColumnClock.lean) 给每个直到出现安排一项任务。前序表中 `u` 后紧接着 `b`，故扫描器从相邻两位计算 $\neg q(u)\lor q(b)$。当前任务通过时前进一步，未通过时停在原位。最后一个位置表示完成一轮，下一步回零。无任务时只有位置零。即使两个直到子式相同，扫描器也保留两个任务位置。

## 图搜索及空间界

[ExpFamily.lean](../../src/ExpFamily.lean) 的 `Input.width` 算出顶点字长。记 $R=2^m$ 为含重复项的行表长度，则

$$
w=R+2R(m+1).
$$

顶点由 $w$ 位解码为当前行集合、未完成任务集合以及指定的行与时钟位置。每个二进制顶点编号都有解码结果。[FieldVertex.lean](../../src/FieldVertex.lean) 为重复键使用相同的首次匹配规则，若指定标记区没有置位，则取默认行与末位置。

[ExpEdges.lean](../../src/ExpEdges.lean) 的 `transfer` 要求当前层合法，指定行能转到后继的指定行，后继层的每一行都有前驱。当前层中仍须延续的行要有合法后继，尚未完成的任务也要传给相应后继。任务集合清空后，新一轮从当前活动行开始。`Plan.arc` 把整组条件变成可执行的边测试。

[CellSearch.lean](../../src/CellSearch.lean) 的 `RealizableSearch.check` 依次扫描四个顶点 $s,u,v,z$，要求 $s$ 是起点，$u$ 的时钟到达完成位置，$v$ 的任务集合已空，并检查

$$
s\leadsto u,\qquad u\leadsto v,\qquad v\to z,\qquad z\leadsto u.
$$

可达性允许零步，单独的一条边 $v\to z$ 保证回路非空。至多有 $2^w$ 个顶点。每个候选顶点用 $w$ 位表示，搜索另记是否已穷尽候选者，通过枚举中点把可达性分成两个较短的可达性问题。[CellSearchReach.lean](../../src/CellSearchReach.lean) 证明递归深度至多 $w$，能覆盖长度至多 $2^w$ 的路径。[CellSearchCode.lean](../../src/CellSearchCode.lean) 的 `Savitch.code_size` 给单次搜索的控制栈编码长度界 $(w+2)(8w+8)$。每次压栈只对新帧的字段编码，保存的旧栈原样留在尾部。

[ExpSolve.lean](../../src/ExpSolve.lean) 的 `Input.branch` 实现一次后缀搜索，该搜索关闭继续退出的选项。`Input.result` 在外层搜索需要出口时调用这个后缀测试。`Diagram.goal` 连接图搜索与语义条件，`Bridge.two_result` 在历史全称至多两处时给出可满足性等价。这条等价的计数前提只在 `onFragment` 用到。`algorithm_of` 在合法输入分支调用它，其他输入返回零。`Single.language` 在语言定义中规定答案，实际空间证明使用上述搜索程序。

[CellCmd.lean](../../src/CellCmd.lean) 的 `Space` 逐条限制每个栈的长度，覆盖开始、结束及指令之间的全部数据。[ExpLoop.lean](../../src/ExpLoop.lean) 的 `iterate` 要求每次迭代有同一个可执行程序、同一空间上界和有限的终止路径。迭代复用栈空间。行表、顶点字、控制栈和各项局部测试都保留原始包长 $N$ 作复杂度参数。由 `Small` 的加法、乘法和多项式封闭性，所需栈长统一受某个 $2^{q(N)}$ 限制。

[CellCompile.lean](../../src/CellCompile.lean) 的 `Single.program_space` 将固定有限个栈编译到单带。栈长至多 $B$ 时，机头位置至多为 $B$。取 $B=2^{q(N)}$，则 $B<2^{q(N)+1}$，空列也计入空间。[CellClass.lean](../../src/CellClass.lean) 的 `Tiny.standardSpace` 给出带首次停机保证的判定机。这里的多项式 $q$ 来自实际程序的空间证明，`Bridge.solve` 的抽象峰值估计只用于其原有的分析。

## 两种更窄的语言

[ColumnExact.lean](../../src/ColumnExact.lean) 给出 `Refine.UniformCheck`。它要求额外的语法条件能由同一有限程序对可变公式族作检查。`Refine.upper` 合并语法检查和可满足性检查。`Refine.lower` 要求所有归约输出都通过附加检查。于是同一套归约可用于两种更窄的语言。

`exactlyTwo` 另计历史全称的实际出现次数，只在等于二时保留。`safety` 要求

$$
\Box\bigl(((x\land(y\land Gz))\land(a\land Gb))
            \land G(t\to\neg\Box p_0)\bigr).
$$

六个参数 $x,y,z,a,b,t$ 分别只由 $p_0,\neg,\land,X$ 生成。$G$、蕴涵和常真式均按 [Blocks.lean](../../src/Blocks.lean) 的定义展开。这一限制涉及具体树形，逻辑等价的任意改写未必合格。

[ColumnExactTree.lean](../../src/ColumnExactTree.lean) 用前序表取左子式，用二元构造标签长度和左子式编码长度定位右子式。若所需孩子不存在，选择器返回原式。[ColumnExactLocal.lean](../../src/ColumnExactLocal.lean) 检查每个参数中的全部构造。[ColumnExactPattern.lean](../../src/ColumnExactPattern.lean) 的 `Safety.check_iff` 证明取出六个参数、检查后按原模板重建并逐位比较整式，恰好识别 `TwoColumn.SafetyShape`。因此缺少子式、固定常量被改动、合取位置变化等情形都无法借选择器的默认值通过检查。`Safety.profile` 推出历史全称出现两次、深度二且只用 $p_0$。[ColumnExactShape.lean](../../src/ColumnExactShape.lean) 的 `K.checkShape` 实现整项检查。

## 复核范围

本组 `Column*.lean` 共 25 个模块、173 条定理。Lean 4.8.0 开启 `-DwarningAsError=true`，逐条检查内核公理，出现的只有 `propext`、`Classical.choice`、`Quot.sound`。三个完全性定理都没有待补前提。

另以 `#eval` 检查了 15 个包、重复子式的行表、零项与重复两项的时钟，以及 8 个安全模板样例。把内层的 $\Box p_0$ 改为 $\Box\neg p_0$，仍通过恰两处的语法检查，模板检查则拒绝。给整式加双重否定也得到这个差别。这些样例运行了语法检查、枚举和时钟函数。完整单带机的正确性、终止和资源界由上列定理证明。
