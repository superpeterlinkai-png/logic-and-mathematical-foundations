# 纯历史公式的判定机与单带空间界

[CellFixed.lean](../../src/CellFixed.lean) 的 `Foundations.Machine.Bounded.History.fixed_variants` 证明，**每个固定的正主体数**下，以下五类公式的可满足性都对确定性指数空间完全。输入是任意二进制串，包头须与指定的主体数一致。语法错误、主体数不符或超出各自限制的输入一律拒绝。归约采用 [DTDSComplete.lean](../../src/DTDSComplete.lean) 的 `DTDS.Reduces`，归约机首次停机时已在原磁带上写好全部输出，机头回到零。

以下用 $m+1$ 表示主体数。表中声明均在 `Foundations.Machine.Bounded` 下，`adapt` 与 `fixed` 在其子命名空间 `History` 中。

| 固定包头的语言 | 允许的公式 |
| --- | --- |
| `adapt m safety` | [TwoColumn.md](TwoColumn.md) 的安全性公式 |
| `adapt m exactlyTwo` | 只用原子 0，历史必然恰出现两次 |
| `adapt m language` | 只用原子 0，历史必然至多出现两次 |
| `fixed m History.language` | 任意自然数编号的命题字母，历史必然至多出现两次 |
| `fixed m Signed.language` | 任意命题字母，位于其他历史算符内部的历史算符极性一致，出现次数不限 |

前三类的原始筛选器读取单主体包，`adapt` 先检查原包头再转换。后两类的原始语言已经允许主体数随输入变化，`fixed` 只加原包头检查。`History.adapt_iff`、`History.fixed_iff` 与 `Signed.fixed_iff` 把固定版本的接受条件回译为原主体集上的 `Interpreted.Sat`。允许主体数随输入变化时的两个完全性结论分别见 [ExpSpace.lean](../../src/ExpSpace.lean) 的 `History.complete` 和 [SignResult.lean](../../src/SignResult.lean) 的 `Signed.complete`。

## 主体数与字母编号

`Recall.BForm` 包含原子、否定、合取、下一时刻、强直到和历史必然。`untilF goal guard` 在目标时刻要求 `goal`，在当前时刻起到目标时刻之前要求 `guard`。主体的个别行动、联合行动和义务算符均不在此语法内。

[CellHistorySpec.lean](../../src/CellHistorySpec.lean) 的 `change_agents` 处理任意两个非空主体集，公式没有出现次数限制。经 [RetainSemantics.lean](../../src/RetainSemantics.lean) 的 `Interpreted.sat_iff`，从原系统取逐时切片。任取主体 $i$，D4、D3 和 D1 依次给出

$$
R_{\Box,t+1}(h,g)\ \Longrightarrow\ R_{\mathrm{grand},t}(h,g)
\ \Longrightarrow\ R_{i,t}(h,g)\ \Longrightarrow\ R_{\Box,t}(h,g).
$$

[Recall.lean](../../src/Recall.lean) 的 `forget` 由此得到历史关系的逐时细分。`extend` 在目标主体集上令每个主体的行动关系和义务关系都取该时刻的历史关系。历史、时间点和每个原子的赋值保持不变。[Encoding.lean](../../src/Encoding.lean) 的 `embed_iff` 于是把原模型上的真值带到新模型。交换主体集即可反推。

非空条件确实有用。[CellHistoryChecks.lean](../../src/CellHistoryChecks.lean) 的 `merge_zero` 与 `merge_impossible` 检验

$$
\Box X p\ \land\ X\neg\Box p .
$$

两条历史在时刻零各自成类，下一时刻起同属一类。让 $p$ 只在第一条历史上成立。零主体时 D3 的联合行动条件为空全称，D4 允许这次合并。公式在第一条历史的时刻零成立。若有任一主体，下一时刻能看见的每条历史在当前已经可见，第一项便推出 $X\Box p$。这个反模型解释了为什么包头必须至少有一个 1。

包头是若干个 1 后接一个 0。`payload` 证明纯历史公式的正文不依赖主体数。`shrink` 保留第一个 1 和分隔 0，删去中间的 1。`shrink_iff` 给出双向校验，转换结果恰为某个纯历史单主体包，当且仅当原输入是同一公式的正主体数包。转换后长度不增加。`empty_reject`、`zero_reject`、`unterminated` 与 `forbidden` 分别验证空串、零主体、缺分隔符和非历史模式的拒绝。

[CellHistoryPure.lean](../../src/CellHistoryPure.lean) 的 `pureTest` 单独验证纯历史语法，`extract` 给出合法分支的 `Input`。[CellHistoryParse.lean](../../src/CellHistoryParse.lean) 和 [CellHistory.lean](../../src/CellHistory.lean) 另按语法树累计出现次数。`two_atoms` 证明 $p_i\land\neg p_j$ 的包被接受当且仅当 $i\ne j$。`repeated_out` 检验三个相同的 $\Box p$ 子树，深度为一，出现次数为三。`History.fixed_exact_lower` 在 [ColumnPrint.lean](../../src/ColumnPrint.lean) 的单主体印字程序前多印 $m$ 个 1，位长上界增加 $m$。归约输出仍只用原子 0，历史必然恰出现两次，深度二。

## 从图搜索到有限程序

[ExpBasic.lean](../../src/ExpBasic.lean) 的 `K n a b` 给出一个固定程序，在输入 $a(x)$ 上写出 $b(x)$，各栈在整个计算中长度至多 $2^{q(n(x))}$，其中 $q$ 是自然系数多项式。程序和多项式先于 $x$ 量化。`Bit` 要求输出为只含答案的单元素串。[ExpLoop.lean](../../src/ExpLoop.lean) 的 `iterate` 要求每次迭代都由同一个程序完成，所有中间状态都有同一空间界，并且每个输入都有有限执行路径。

[CellSearchLocal.lean](../../src/CellSearchLocal.lean) 的 `RealizableSearch` 要求能写出宽度 $w$ 的一元串，并能在原输入附加一个或两个 $w$ 位顶点后检验起点、两项反复出现条件及边。空间参数仍按原输入计算。[CellSearchBits.lean](../../src/CellSearchBits.lean) 与 [CellSearchScan.lean](../../src/CellSearchScan.lean) 实现低位在前的减一和降序扫描。从全 1 串开始，遇到成功的测试即返回。若始终失败，检查完零再结束。宽度零仍有唯一顶点。

[SearchStack.lean](../../src/SearchStack.lean) 的 `Stack.execute` 在深度 $w$ 完成一对顶点的可达性检查，所有时刻挂起的调用不超过 $w$ 个。[CellSearchCode.lean](../../src/CellSearchCode.lean) 只为本层的深度和三个顶点加分隔，余栈直接作为后缀。每次压栈使挂起部分增加至多 $8w+5$ 位。含当前调用的状态编码长度至多

$$
(w+2)(8w+8).
$$

`Savitch.faithful` 证明同宽度下相同编码对应相同状态。这个式子只计编码，读写临时字段和原输入的开销经 [CellSearchJob.lean](../../src/CellSearchJob.lean)、[CellSearchStep.lean](../../src/CellSearchStep.lean)、[CellSearchReach.lean](../../src/CellSearchReach.lean) 的 `K` 证明另行计入。`Search.reach_iff` 保证深度 $j$ 能检验至多 $2^j$ 步的路径。[CellDepth.lean](../../src/CellDepth.lean) 的 `depth_tight` 给出每个 $w\ge2$ 的边界例。沿 $2^w$ 个顶点组成的有向直线从首到尾需要 $2^w-1$ 步，深度 $w-1$ 会漏掉这对端点。

[CellSearch.lean](../../src/CellSearch.lean) 的 `RealizableSearch.check` 扫描 $s,a,b,c$，要求起点 $s$，两项反复出现条件分别在 $a,b$ 成立，并检查

$$
s\leadsto a,\qquad a\leadsto b,\qquad b\to c,\qquad c\leadsto a .
$$

三个可达关系允许零步，$b\to c$ 必须有实际的一条边。[CellChecks.lean](../../src/CellChecks.lean) 的 `needs_edge` 让唯一顶点满足所有点条件，答案恰好等于其自环是否存在。`one_vertex_machine` 把这一例也编成单带机。[CellGraph.lean](../../src/CellGraph.lean) 的 `Diagram.goal` 用 `Lasso.Tests.kernel` 的语义等价接到逻辑图。实际空间证明依赖上述四项测试的程序。[ExpSolve.lean](../../src/ExpSolve.lean) 的 `onFragment` 再接到至多两处历史必然的可满足性。

## 逐格空间核查

[CellCmd.lean](../../src/CellCmd.lean) 的 `Space p d e N` 包含终止性。各栈入口、出口和中间长度都至多为 $N$。[CellTrace.lean](../../src/CellTrace.lean) 的 `stack_space_iff` 证明它等价于存在一次完整的 `Exec` 执行，且编译所得栈机从第零步至最后一步均满足长度界。`CellChecks.peak` 取先压入再弹出的命令，两个端点都是空栈，运行至少需要一格。[CellCompose.lean](../../src/CellCompose.lean) 的 `Tiny.Runs` 保留原输入、清空辅助栈并写出答案。串接、调用、分支、加字段分隔和替换输入的程序在共同界 $N$ 下都可用 $10N+10$ 作界。

[RetainSingle.lean](../../src/RetainSingle.lean) 将各栈的第 $j$ 个符号放进单带第 $j$ 格的不同轨道。轨道总数由固定程序决定。右行移位完成压入，左行移位完成弹出。空白列决定折返位置，第零格上的标记决定回程终点。[CellCompile.lean](../../src/CellCompile.lean) 的 `simulation_space` 对每个栈机步的去程、回程和终点逐步给出机头位置 $\le N$。若栈机在 $k$ 步后停机且输出栈首为指定答案，则单带机至多用 $(2N+2)k+1$ 步首次回答，机头在原点。空间界独立于 $k$。

当最长栈的长度为 $N$ 时，恰有下标小于 $N$ 的列存有栈符号，首次空白列在 $N$。`CellChecks.last_blank` 证明保留输入的命令实际到达该列。若 $N=2^{q(n)}$，改用 $2^{q(n)+1}$ 即可得到严格机头界，也覆盖 $q(n)=0$。[CellClass.lean](../../src/CellClass.lean) 的 `Single.standardSpace_iff` 在两种单带约定间双向转换。`TwoColumn.ExpSpace` 约束全部时刻的机头。`Single.StandardSpace` 另计输入长度，要求两个输入字母互异且都区别于空白，并按首次回答冻结机器。原机回答后只向左回退，故首次回答以前的界足以推出全时刻界。反向转换给字母加标签，并把指数多项式 $p(n)$ 换为 $p(n)+n$ 以容纳输入。

[CellTape.lean](../../src/CellTape.lean) 与 [CellWitness.lean](../../src/CellWitness.lean) 把下列保证放在同一台固定机器上。`Bit.tape` 给出 `Single.CleanSpace`，`CleanSpace.standard` 得到通常的 `Single.StandardSpace`。

- 初始输入轨逐格装入原串，其他轨为空。机头在时刻 $j\le |x|$ 读到原始第 $j$ 格，包括末尾空白。空串在时刻零读到空白，首次回答严格晚于该次读取。
- 每一时刻，界外带格都还是空白，机头从未到达这些格。
- 首次回答时机头位于零，输入轨恢复原字，输出轨仅第零格存放答案，工作轨清空，所有方向标记都已消去。

判定机使用单带上的独立输入轨和答案轨。归约印字机使用 `Single.AtOrigin`，停机时整条带与装入输出串的初始带相同。这两个输出约定分别用于上界和下界。

## 有限执行例

下列代码直接读取首次回答后冻结的机头轨迹，再检查宽度三的直线图。命令保留原字，输入为 0 到 3 个 1。空串的机头始终在零。长度三时依次读到位置 0、1、2 和空白位置 3，在 3 折返，回到零。直线图从 0 到 7 的五个布尔值依次对应递归深度 0 到 4，前三项为假，后两项为真。

```lean
import CellFixed
open Foundations Foundations.Machine Foundations.Machine.Bounded
#eval (List.range 4).map (fun j =>
  let x := Front.bars j
  let T := Single.compile CellChecks.identity.stack CellChecks.identity.entry false false
  (List.range (2*j+5)).map (fun k => (Single.freeze T x k).head))
#eval (List.range 5).map (fun j => (CellChecks.line 3).reach j ⟨0,by decide⟩ ⟨7,by decide⟩)
```

## 核查记录

本组 24 个 `Cell*.lean` 文件在 Lean 4.8.0 下逐个启用 `-DwarningAsError=true`，沿用 [verify.py](../../verify.py) 的声明索引和内核依赖检查。共 199 条命名定理，23 条无公理依赖，150 条依赖 `Classical.choice`。全部依赖均限于 `propext`、`Classical.choice` 与 `Quot.sound`。本记录只统计本组文件。复核全库可在项目根目录运行 `python verify.py`。
