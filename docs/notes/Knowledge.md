# 从两套前提生成能区分它们的公式

比较同一材料在翻译前后的可见后承、输出遗漏读值和反证文字，见[双向语义检查](Fidelity.md)。

[Knowledge.lean](../../src/Knowledge.lean) · [单主体后承](Consequence.md) · [多项式半连接](Guarded.md) · [极小性证书](Certificates.md)

给定两套有限前提 $L,R$ 和一组允许观察的公式 $q_i$，每个观测记录为真或假。公式可以含时间、行动与义务。要找一个只根据这些观测就能判断的公式 $a$，使 $L\models a$ 且 $R\models\neg a$。这项任务也可用来检查已有知识库中的某项分类。把背景条件同时放在两边，左边另加待识别的命题，右边另加它的否定。如果某个观察结果同时容许左右两种情况，依赖这些观察的任何判断都会在其中一种情况出错。

## 1　每一行都要有共同的解释

取 `r=false` 检查原单主体系统刻画的辅助框架。取 `r=true` 检查联合关系与个人关系相同的原文解释系统，对应增加反向公理后的系统。一个点包含模型、赋值、历史和时间所确定的全部公式读值。给定布尔向量 $x$，写

$$
D_q(x)=\bigwedge_i\begin{cases}q_i & x_i=1,\\ \neg q_i & x_i=0.\end{cases}
$$

`table r L q x` 判断 $L\cup\{D_q(x)\}$ 是否可满足。`table_iff` 对每个向量证明，返回真恰好表示存在一个点，同时满足 $L$ 和所有这些读值。不同位分别从不同模型抄来的真值不能算一行。`raw_iff` 经 `Consequence.checkLocal` 归约到经 [Fine](Fine.md) 验证的 DTDS 判定。纯布尔输入可直接检查出现的原子赋值。`brute_iff` 把满足赋值变成单历史模型，反向从任意满足点读出赋值，`agrees` 证明快路径等于通用程序。快路径按出现次数枚举，允许重复，适合小例。

## 2　从保留行到可判别性

左右表可有私有列。设公共列由 $i:Z\hookrightarrow A$、$j:Z\hookrightarrow B$ 指定，且两侧每一对公共列标同一公式。布尔半环用或求和、与求积。对任何在全形状上满足 P1–P4 和逐项多项式性的半连接，`retain_iff` 证明它保留一行，恰好表示有一个满足左前提的点和一个满足右前提的点，左点产生这行，两个点的公共列读值相同。证明先用 `PolynomialOp.standard_eq` 确定布尔算子的形式，再将投影的非零和解释成存在见证。`retained_collision` 消去私有列。改变允许的形状或所用半环时应先看 [Keyed](Keyed.md)。

两个点可以不同。保留行只给出在公共列上无法区分的一对解释。要断定两套前提共同可满足，仍须对 $L\cup R$ 作一次统一检查。`Tests.no_common` 和 `Tests.insufficient` 给出一对经过机检的例子。$L=\{Jp\}$、$R=\{\neg Ep\}$，其中 $J$ 表示联合行动，$E$ 表示唯一主体的行动。在修订系统中两者不能合在同一个点。只观察恒真式，仍会留下行。把 $Ep$ 加入观察后，两边不再重合。在原系统辅助类中观察 $Ep$ 仍可重合，见 `Tests.distinguishes`。这使规则变化对结论的影响可以逐项追踪。

## 3　生成公式与检验观察项

`summaryF r L q` 枚举全部 $2^{|q|}$ 种读值，取所有左表实有行，构造

$$
S_q(L)=\bigvee_{x\text{ 可由 }L\text{ 实现}} D_q(x).
$$

空析取取矛盾式。`summary_iff` 证明它在点 $v$ 成立，当且仅当有满足 $L$ 的点 $u$ 与 $v$ 的所有观察相同。称一个结论“可由观察判断”，是指任意两点在这些观察上相同时，它在两点也同真同假。`strongest` 证明对任一这样的结论 $b$，$L\models b$ 当且仅当 $\{S_q(L)\}\models b$。它可在指定范围内作为原前提的摘要。新增观察、改变框架或允许新问题后要重新检验。

`synthesis` 将半连接没有保留行、存在可由公共列判断的区分公式这两件事证明为等价。`separates` 给出具体的 $S_q(L)$。若左右任一方本身不可满足，分离也可能因空集成立。实际解释前要先确认左右各有可实现行。这里允许观察完整的模态子式，未要求各观察的原始字母都在两边出现，故这一定理不蕴含 DTDS 具有通常的 Craig 插值性质。

`minimal` 还说明怎样检查按包含关系极小的观察集。先确认没有重合的行，再为每项 $q_i$ 分别找左、右两个可实现点。它们在 $q_i$ 的值不同，在其余项目的值都相同。删掉它就无法分辨这对点。如果有一项找不到这样的证书，可以删去该项后重检。极小不保证基数最小。

## 4　可复查的例子

左边要求 $p$ 与 $q$ 同真同假，右边要求二者真值不同。两边对每个原子都允许真和假，但对同一对真值没有共同许可。`Tests.correlation` 给出一般模型下的证明。下列运行依次检查每个单列、两个列、左表的四种读值、生成公式在两种赋值下的表现，以及矛盾前提的空表。

```lean
import Knowledge
open Foundations.Singleton Foundations.Knowledge Foundations.Knowledge.Tests
def overlap (q : one.val → F) := clashes true [agree] [.neg agree] (A:=one) q
#eval (overlap (viewOne (.atom 0)),overlap (viewOne (.atom 1)))
#eval clashes true [agree] [.neg agree] (A:=pair) viewPair
#eval (patterns pair).map (fun x => (x false,x true,table true [agree] (A:=pair) viewPair x))
#eval let a := summaryF true [agree] (A:=pair) viewPair
      (look (fun _ => false) a,look (fun n => n == 1) a)
#eval (patterns one).map (fun x => table true [F.atom 0, .neg (.atom 0)]
  (A:=one) (viewOne (.atom 1)) x)
```

## 5　与已有理论的关系

可观察范围决定哪些结论须相同，是本体工程中查询不可分辨、概念不可分辨和保守扩张研究的共同出发点，见 [Botoeva 等综述](https://arxiv.org/abs/1804.07805)。按可实现赋值写析取是有限布尔投影的标准办法。以属性分辨对象、通过删除检查约简的思路也见[粗糙集研究](https://cdn.aaai.org/KDD/1995/KDD95-034.pdf)。本模块贡献在于从两个具体单主体证明系统生成表，把行的共同见证、半连接、最强可观察后果、无法区分的点对及极小性证书放入同一条可执行、可证明的推导。原始观测的选取和真实性是这套程序的输入。
