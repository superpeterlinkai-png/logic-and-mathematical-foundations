# 两处历史必然归约的单带印字机

[ColumnPrint.lean](../../src/ColumnPrint.lean) 中的 `Foundations.TwoColumn.print_sharp` 为 [TwoColumn.md](TwoColumn.md) 第 5 节的归约补上了机器步数证明。对每个满足 `TwoColumn.ExpSpace L` 的语言，存在公式族、编码函数和位长多项式。编码函数满足 `Machine.Single.AtOrigin`。每个输入都同时满足 `SafetyShape` 与 `ReductionAt`。同一份输出有一个主体、恰一个命题字母、恰两处历史必然、历史深度二。主体数只规定了输出包的编码。`ReductionAt.decision` 仍对每个非空有限主体集给出可满足性与源机接受等价。

## 输出和时间

固定源机 $M$ 和空间指数中的自然系数多项式 $p$，半径为 $r=p(|x|)+|x|+2$。`TwoColumn.print_origin` 的目标函数逐位等于

```lean
fun x => (fromProgram M x).packet (radius p x.length)
```

`Poly.Can` 的见证是一个与输入无关的有限程序和一个栈指令步数多项式 $q$。由 [RetainOutput.lean](../../src/RetainOutput.lean) 的 `Single.print_origin`，清理、将输出移回原输入位置等操作计入 $k(n)=5q(n)+2n+6$。编译后的单带步数至多为

$$
(2(n+k(n))+2)k(n)+1.
$$

首次给出答案时，磁带在每个位置都与用输出字初始化所得的磁带相同，机头位于零。停机答案位不承担语言判定。输入字母彼此不同且与空白不同。原来的 `packetBudget` 给出位长界，以上步数界单独由程序得到。

## 证明怎样接到编码

| 文件 | 证明所用的编码细节 |
| --- | --- |
| [ColumnPrintSyntax.lean](../../src/ColumnPrintSyntax.lean) | `Raw.adv` 每个 $X$ 只印一个标签。`Out.accumulate` 对左结合二元树先印合取标签、基式，再升序印各项。`Out.finite` 按原枚举降序印各项，末尾保留常真测试。 |
| [ColumnPrintAddress.lean](../../src/ColumnPrintAddress.lean) | `address` 从一元位置数求二进制位。`carry` 只枚举当前位置的低位。`countUp` 与 `fixed` 分别生成扫描计数器和本列地址的约束。 |
| [ColumnPrintRules.lean](../../src/ColumnPrintRules.lean) | 双层三元组表和符号枚举都是固定表。`until_mark` 将下一块首与声明槽的距离写成半径为零时的距离加 $4r$，请求槽和声明槽的距离与 $r$ 无关。 |
| [ColumnPrintInitial.lean](../../src/ColumnPrintInitial.lean) | `raw_cond` 和 `raw_word` 利用条件式中余表只在末尾出现一次，按升序枚举输入位置，末尾补一次空白。`word_cell` 单独处理空输入时带初态机头的空白格。 |
| [ColumnPrint.lean](../../src/ColumnPrint.lean) | `Print.valid` 结合时钟、初值和更新。`Print.formula` 接上请求与根历史全称。`Print.packet` 添加单主体包头。`print_sharp` 调用 `Tape.safety`、`reduce` 和 `polynomial`。 |

打印地址识别式需要 $r>0$，以保证代码访问的第零个地址位存在。归约所取 $r\ge 2$。生成器只遍历输入、地址位、块内位置和固定表。$2^r$ 只出现在语义检验中。

五个文件共 59 条定理，按表中顺序使用 Lean 4.8.0 和 `-DwarningAsError=true` 编译。逐条检查内核依赖，仅出现 `propext`、`Classical.choice`、`Quot.sound`。
