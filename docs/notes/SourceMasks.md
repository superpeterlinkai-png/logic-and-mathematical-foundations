# 主体编号、语法列和逐主体掩码的栈程序

[机器语义](Machine.md) · [列包](../../src/FrontColumns.lean) · [行的四段编码](../../src/MachineKeys.lean) · [动作与理想性](../../src/MaskLaw.lean) · [完整测试](../../src/QueryProgram.lean)

公式包的开头以一进制给出主体数 $m$。列包 `Sweep.pack Keys.key (parts f)` 按语法树次序保存每一列的完整公式键，包含重复出现的列。下面的程序直接操作带上的零一串。每个 `Front.Writes` 结论同时规定初态、终态和步数上界。初末参数带相同，工作带在返回时全部清空。

## 1　行长与主体号

[SourceCols](../../src/SourceCols.lean) 扫描列包，解开每一条 `Fetch.field`。`code_label` 验证两种短前缀识别。模态结点的种类标记是 `1110`，接着按低位在前的顺序读取带分隔位的模式数。正偶数 $2i+2$ 编码 `stit i`，数 $1$ 编码 `grand`，奇数 $2i+3$ 编码 `ought i`。项内的嵌套模态不改变当前项的最外层标记。

* `stitBits_run` 输出与 `parts f` 一一对应的位向量，恰在最外层为 `stit i` 的列上取真。
* `rowMarks_run` 每列写一位，每个最外层为 `grand` 的列再写两位。随后读原包头，补上 $m$ 个标记。`width_eq` 按 `Enum.select` 的实际顺序和次数证明所得长度为 `Tableau.Bound.width f`。
* [SourceCols.agents_run](../../src/SourceAgents.lean) 每读一个主体标记，向已有输出前面加一条主体号。枚举顺序为 $m-1,\ldots,0$，与 `BitSyntax.agentsList m` 一致。编号 $0$ 的裸键为空，用 `Fetch.field` 打包后仍占一个终止位。

这三项各有 $T^{10}$ 的统一上界，$T$ 取 `Keys.limit f`。另外保留了随列包长度和原包长度变化的 `flags_raw`、`width_raw` 及 `agents_raw`。

## 2　从主体号到四段掩码

[SourceDigits](../../src/SourceDigits.lean) 和 [SourceTag](../../src/SourceTag.lean) 先写 $2i+2$ 或 $2i+3$ 的最低位。这两个数除以二取整，结果都是 $i+1$。每轮从一进制带上成对消去标记，把完整对数送入下一轮，余下的单个标记给出奇偶位。将累计的倒序串加上终止位并复原，`tagger_run` 得到完整的 `Masks.tag`，用时至多 $40i+60$。

[SourceSections](../../src/SourceSections.lean) 按 `Keys.row` 的四段布局写出各位。令 $d$ 为 `holders 0`，当前主体为 $i$。

| 行内位置 | 动作掩码 | 理想性掩码 |
|---|---|---|
| 每一列 $p$ | $p$ 的最外层为 `stit i` | 假 |
| 每个主体 $j$ | $j=i$ | $j=i$ |
| 每个 `grand` 列的第一段附加位 | $i=d.l$ | 假 |
| 每个 `grand` 列的第二段附加位 | $i=d.r$ | 假 |

检测 `stit i` 时，程序在列包中寻找一个子式键，与模态标记和 $i$ 的头码拼接后应等于当前公式键。`modal_split` 用子式封闭性证明该测试的两个方向。左侧保管者是 $0$，右侧保管者是枚举的最大下标。`highest` 将后一条件化为枚举中找不到紧邻的更大编号。`holder_r` 还覆盖只有一个主体时两者相同的情形。

[SourceMasks](../../src/SourceMasks.lean) 对每个主体生成动作掩码、理想性掩码、两种头码以及掩码接相应头码的两个串。六种结果分别以 `act_run`、`ideal_run`、`st_run`、`ot_run`、`actionPair_run` 和 `idealPair_run` 证明。这里要求 $m\ge 1$。每个程序读已有的主体号表，涉及子式时再读列包，每次最多 $T^{100}$ 个栈步骤。

## 3　程序组合与时间

[SourceWire](../../src/SourceWire.lean) 与 [SourceWrites](../../src/SourceWrites.lean) 处理寄存器接线、复制、拼接和分支。设两个子程序的预算是 $a,b$，第一项产生的词为 $x$。把 $x$ 作为下一项额外的输入，成本至多 $a+b+2|x|+3$。将两项输出拼接，成本至多 $a+b+4|x|+6$。给 $x$ 加上逐位分隔标记和终止位，成本至多 $a+6|x|+6$。分支预算加上测试和两支上界，再加四步。

逐条转换复用 [Front.flat_run](../../src/FrontFlat.lean)。[SourceBudget](../../src/SourceBudget.lean) 对这些预算取共同底数 $T^4$，再按嵌套次序放大有限次。[Query.goodAt_run](../../src/QueryProgram.lean) 从规范原包和已经筛出的活行表出发，计算列包、主体号与六份结果后再测 `Good`。其总成本 $T^{5308}$ 已含这八次绑定。由表向量筛出活行所需的测试另见 [Query.active_run](../../src/QueryFilter.lean)。

## 4　快速回归

[SourceExamples](../../src/SourceExamples.lean) 取两个主体和公式 $[1]p_0\land[\mathrm{grand}]p_0$。两个原子列均保留，五个公式位加两个主体位和两段各一个的附加位，实际行宽为九。第一行在栈机上检查主体表、`stit` 列标记和行宽，三项均应为真。第二行对 $0,1,2,3,4,7,8,15,16$ 逐一检查两种模式的头码，结果应全真。这两行将终止状态、输入、输出与每条工作带一同核对。第三行直接列出规范定义给出的真位位置，从零开始，顺序为两个动作掩码和两个理想性掩码，结果为 `[[6, 7], [1, 5, 8], [6], [5]]`。

```lean
import SourceExamples
open Foundations.Machine.SourceExamples
#eval (agentsTest,stitTest,widthTest)
#eval tagCases
#eval masks
```
