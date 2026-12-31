# 双向语义检查与最小差异见证

[语义](../../src/Fidelity.lean) · [可执行搜索](../../src/FidelityGap.lean) · [模型反证](../../src/FidelityWitness.lean) · [最小性](../../src/FidelityHit.lean) · [测试](../../src/FidelityTrials.lean) · [已有的观察表](Knowledge.md)

### 从可接受的读值到模型

将要保留的 $k$ 个判断列成观察项。写 $x_i$ 表示第 $i$ 项在同一次解释中的真假。每行 $x$ 同时记录所有项。原材料对一些组合有明确支持，对一些组合明确排除，其余组合仍待判断。可以先给出两个集合 $L,H$。$L$ 中的读法必须保留，$H$ 之外的读法不得引入。证据充分时可取 $L=H$。对每个候选读法，应在调用处保留来源、范围、否定位置、语境、判断理由与具体配对。这里的布尔值是一次解读下的取值，悬而未决的解读由两个集合间的余地表示。

把形式理论的前提列为 $\Gamma$，给每个观察项指定公式 $q_i$。对有限项集 $m$，令 $\pi_m$ 只保留该组坐标。`Knowledge.table r Γ q` 产生集合 $T$。一个读值组合进入 $T$，当且仅当存在**同一个**满足 $\Gamma$ 的模型点实现这组读值。这里沿用单主体的两种框架开关，`r=true` 要求个人行动与联合行动关系相等，`r=false` 使用辅助框架。若实际的来源和目标都是逻辑理论，可以两边各自成表，公式表和框架开关可不同。

`audit L H T m` 的正确条件是

$$
\pi_m L\subseteq\pi_m T\subseteq\pi_m H.
$$

`at_model` 对左侧给出同时实现原读法的模型点。`from_model` 对右侧要求每个目标模型点可回到一个允许的读法。`possible` 给出两侧约束相容的充要条件。若连 $\pi_m L\subseteq\pi_m H$ 都不成立，先核对源表。在新的观察项加入时重新检查。

`contextual` 给出投影包含的推理意义。若 $\pi_m S\subseteq\pi_m T$，则 $T$ 的每条仅依赖这些观察的条件后承在 $S$ 也成立。逆向同样成立，取“能与某个 $T$ 行在 $m$ 上一致”为结论即可检出投影遗漏。`all_contexts` 把逐项观察的两向包含与所有可见条件后承的一致性联系起来。`pipeline` 允许逐段替换等价的中间编码。每段都须保留约定的观察项及其对应。若缩小接口，只能相对于留下的坐标谈保真。

### 定位差异发生在哪一环

| 输入 | 检查 | 失败见证 |
|---|---|---|
| 受控释义、范围标注 | 指定必须保留和暂可容许的联合读值 | 互相矛盾的源表约束，或尚无对应公式的判断 |
| 释义到逻辑 | `lost L T m`，再算 `lost T H m` | 被遗漏的必要读法，或多出来的越界模型 |
| 一种逻辑到另一种逻辑 | 两边各建一张模型表，交换方向运行 `shortest` | 最少几项须一起观察，以及在哪组取值上分开 |
| 语法树、编码与解析 | 检验规范包的往返等式及语法限制 | [同值异形的例子](ExpSpace.md) 中，双重否定完全保留真假，却改变模板归属 |
| 回译到原句 | 对有来源的读法逐一固定对应，检验 `Anchored` | 交换“真”“假”再交换回来，往返成功，联合值域不变，却逐点错配 |

`paired` 证明逐点对应在两边确实穷尽各自行集时推出双向包含。`roundtrip_blind` 是上述换位反例。只比较两张表无法推断哪种释义属于哪个原句。缩小原文歧义、选择原子指称、判断两个描述是否共指同一次经历，都需要独立证据。形式上的成功不会给这些判断自动提供依据。

### 最小反例的算法

给定源行 $x$，对每个目标行 $y$ 取差异集 $D_y=\{i\mid x_i\ne y_i\}$。某组观察项足以排除每个目标行，恰好是它命中全部 $D_y$。`minimal` 证明 `shortest` 同时在所有候选源行与可用观察项子集间取最小基数，并枚举所有达到它的掩码。`diagnose` 证明只要包含失败，一定能在其中找到有差异的源行。若源非空而目标为空，空掩码已可检出失败。候选项清单可能有重复，基数按去重后的项计，输出列表可能有重复。最小性只涉及固定词表中不同观察项数。

`literals q m x` 把所选位译回带否定或不带否定的目标公式。`refutation` 证明，目标理论的任何模型点都不能同时满足这些文字。`mismatch` 在两端均为逻辑理论时给出一边有模型而另一边无模型的证书规格。枚举算法适合小词表。实际扩大词表时，可以按这里的命中集刻画改用增量搜索，仍要另外验证新算法的实现。

投影、后承保持和命中集都有既有理论。参见 [Lang、Liberatore 与 Marquis，2003，推论 5–7 和命题 21](https://arxiv.org/pdf/1106.4578#page=21) 及 [Ignatiev、Narodytska 与 Marques-Silva，2019，算法 2](https://cdn.aaai.org/ojs/3964/3964-13-7023-1-10-20190703.pdf#page=4)。这里实现的是它们与本库模型表、容许范围及反证文字的组合。

## 小例

`even` 与 `odd` 分别接受三个布尔值中真值个数为偶数和奇数的组合。任意两列都能补成两种奇偶性。第二项运行结果 `([3], 4, 4)` 说明必须三列联看，两侧各有四行无法在对面实现。另一个例子用两个实际的逻辑理论 $p\leftrightarrow q$ 和 $\neg(p\leftrightarrow q)$。它们各自都允许 $p$ 真或假。程序找到的最小组是两列，向一个方向丢失同值两行，反过来丢失异值两行。

```lean
import FidelityTrials
open Foundations Foundations.Fidelity Foundations.Fidelity.Trials
#eval (audit even unrestricted unrestricted all3, audit even even unrestricted all3,
       audit even unrestricted odd all3)
#eval ((shortest even odd all3).map size,
       (lost even odd all3).length, (lost odd even all3).length)
#eval (audit agreeRows agreeRows evidence full, audit agreeRows agreeRows reversed left,
       audit agreeRows agreeRows reversed full)
#eval ((shortest evidence reversed full).map size,
       (lost evidence reversed full).map fun x => (x false,x true))
#eval ((lost reversed evidence full).map fun x => (x false,x true))
#eval ((shortest unrestricted odd all3).map size, (shortest even unrestricted all3).map size)
```
