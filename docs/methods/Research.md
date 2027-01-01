# 研究依据、可移用的方法与限制

[方法总览](README.md) · [逻辑工具](Toolkit.md) · [有限检验](Checks.md)

这是针对形式化过程中几种具体失误的选读。按下列位置核查了预印本的相关章节或图表、软件说明与标准条文。预印本的结论以所引版本为限。外部工具只做文献与接口考察，未作本地复现。此处的判断不主张方法首创。

## 从原文取得语义约束

- [TEI 的校勘单元](https://github.com/TEIC/TEI/blob/d654ddac39a52c80d3afbe38f2182949631d44a4/P5/Source/Specs/app.xml#L12-L16)、[读法](https://github.com/TEIC/TEI/blob/d654ddac39a52c80d3afbe38f2182949631d44a4/P5/Source/Specs/rdg.xml#L10-L14)与 [W3C 文本引句选择器](https://www.w3.org/TR/annotation-model/#text-quote-selector)提供互补的定位方式。保留见本、准确引文与前后文，另记电子版本。多个见本在一处取字不同与不同解释者对同一句的阐释分开记录。
- Grice，[Logic and Conversation，原页 45–47](https://www.sfu.ca/~jeffpell/Cogs300/GriceLogicConvers75.pdf) 对谈话目的和进展的说明可帮助确定言外推论的背景。Parrish 等的 [NOPE，§§3–4](https://arxiv.org/pdf/2109.06987#page=3) 提供以语境核查预设投射的实验思路。现代英语的诱发项和判断不能直接规定其他语言或文体的读法。
- Schlechtweg 等，[SemEval 2020 Task 1，§4](https://aclanthology.org/2020.semeval-1.1.pdf#page=4)，以及 [Perrone 等对希腊语与拉丁语文类的研究](https://arxiv.org/pdf/2101.09069#page=4)，提示跨期读同一词时应核对义项、用例与文类构成。术语检索可借用 [SKOS 的映射关系](https://www.w3.org/TR/skos-reference/#mapping)。检索上的精确匹配并不赋予任意语境下的同指替换权。
- Turaev，[The Scope Grammar of Natural-Language Rules，§§4–6、8](https://arxiv.org/pdf/2611.01825v2#page=4)，在原子和连接词次序给定的片段内枚举括号结构。可据此比较已有句法依据的读法。省略、指代与非真值函数性的内容仍需另行分析。

## 选择对象逻辑并核查整体联系

- Benzmüller、Kirchner 与 Pasetto，[Many Logics, One Methodology，§2.1 图 1](https://arxiv.org/pdf/2605.27246v1#page=3)，将元逻辑、嵌入的对象逻辑、领域理论和具体应用分层。采用这种分工时须独立验证所选语义的嵌入。换一套逻辑，重新判定旧推论的依赖。
- [Halpern 与 Moses，§6](https://arxiv.org/pdf/cs/0006009#page=14) 区分人人知道与共同知识。用后者需要为任意有限阶的迭代知识提供根据。[Lerouvillois 与 Straßburger，§2](https://arxiv.org/pdf/2611.21157#page=3) 的单主体公开宣告片段有自身的认知与真宣告条件，不足以单独刻画双向沟通。
- [Modgil 与 Prakken，ASPIC+ 教程，定义 3.10、3.12](https://webspace.science.uu.nl/~prakk101/pubs/ASPICtutorial.pdf#page=8) 区分对普通前提、可撤销结论及规则适用性的攻击。新证据有时只削弱一条理由，不推出原结论为假。采用完整的可接受性语义还需给出攻击、偏好与扩展的选择。
- [Barrett 与 Halvorson，Morita Equivalence，§4](https://arxiv.org/pdf/1506.04675#page=11) 讨论扩充类型的模型延展和保守性。引入新对象类型时先明确构造和旧语言可观察的后果。历史上的概念延续无法从两套理论存在数学翻译直接得出。

## 检验翻译的力度

**表达式逐项配对。** Feng 等，[Aligning Faithfulness for Theory-Scale Autoformalization，§3.1–3.2、图 3](https://arxiv.org/pdf/2610.18498v1#page=4)，把对应到两边的片段、缺少对应的一边及上下文放在同一分析里。采用其局部定位思路，分别处理省略了实质条件、额外加入实质条件和无害的实现细节。跨段再验同一词义能否同时满足各处要求。

**逻辑强弱。** Acar 与 Goldweber，[Safe Autoformalization，§§5–6，定理 23、24、29](https://arxiv.org/pdf/2611.31571v1#page=11)，用上下两个方向界定候选的强度。正确性受判别依据约束，精确恢复另需候选覆盖。本库 [Reading](Checks.md) 的问题另有一层。证据约束的是一整族允许的联合状态表，检验的还包括前件的可实例化与撤回后反例能否共存。两套结果的输入条件不同。

**声明之间的等价。** Li 等，[SemantEq，§2.2 图 2](https://arxiv.org/pdf/2610.32919v1#page=5) 及[实现说明](https://github.com/hlxr89/SemantEq/tree/3194756489eb3fd9986dd51ec86620e54424a00b)，限制重写和双向证明中的额外资源。可用于已有独立参考声明的情况。先查证明有没有实际使用另一侧，再看使用的变换。双方都独立可证时，普通双向蕴涵的证据力度很弱。该实现注明 Lean 4.30.0-rc1 和固定 Mathlib，未加入本库 4.8.0 构建。

**空真与反例。** Mei 与 Douglas，[Beyond LLM Judge，§3.3](https://arxiv.org/pdf/2610.20573v2#page=4)，将目标换成不透明结论以检测不依赖目标的证明。这里另检模型非空和前件实例。两类检查揭示的失误不同。Benzmüller 的[计算形而上学基准，§2](https://arxiv.org/pdf/2612.42654v2#page=2) 同时收录定理与非定理，演示跨系统保留正、负检验的价值。该基准考察已经表述好的形式任务，不能据其性能估计翻译原著的准确率。

## 证明工程的取舍

- [OpenAI 的数学手稿目录](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) 明示条目具有不同的核验状态。[PrimeGaps186](https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330) 单列三个作为输入的公理。在研究说明中同样列出对外部定理、形式假设和文本解释的依赖。用函数参数传入的前提不会全部出现在 `#print axioms` 中。
- [Ten Proofs 的独立检查配置](https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges) 把待证任务与解答分开。[Comparator 说明](https://github.com/leanprover/comparator/tree/865edc14486c3388e9225daa971da8e157488c3e) 指出较新的 Lean 工具链已有相应命令。本库使用 4.8.0，当前做法是独立记录声明、检查导入、构建和核查公理依赖。若迁移，先在单独环境重建旧基线，再比较声明与依赖。
- [ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified/tree/57c4e00534b242138713909050dcaf2162e34c4b) 保留审核修订与不同版本的快照。样本应保留错译、改译、判别依据和旧工具链，以便日后做回归测试。

## 后续可检验的研究

[现有判据](Checks.md) 允许在上下界间自由选行。当证据要求“这一组中至少实现一行”时，按组给出约束可能比拆成许多张表更经济。一个明确的下一步是为这些约束建立非空后承和撤回试验的判据，给出退化到单行要求时与现有定理相符的证明，再用小表穷举独立核对。在完成证明前，这类输入按允许的表分案处理。
