# 三项研究的证据、既有结果与原创性判断

核对日期为 2026 年 12 月 30 日。以定理的语言、模型类、量词及结论为对读单位。表中的“候选”指本库有可逐步复核的论证，且本次检索没有定位到同范围的先行结论。它不代表已经获得外部审稿或已确认首证。

| 对读单位 | 本次判断 | 本库可检查的部分 |
|---|---|---|
| DTDS 解释系统的确定性双指数时间上界 | **优先送审的候选**。论文只在相同语义下给出空间上界。邻近逻辑已有时间完全性 | [完整判定](Tableau.md)、[两条下界路线](Synthesis.md)。语义等价与规模界已机检，成本分析和源问题困难性另列 |
| 单主体双原始算子的不可证性、修订及双主体片段 | **限定语法下的勘误与扩展候选**。原反例已有，本轮补齐独立完备性、语法消去和可证性判定 | [反例](Singleton.md)、[典范证明](Repair.md)、[联合算子保留](Fine.md) |
| 逐项多项式半连接的全部解与数据域扩大 | **优先送审的代数候选**。已有多项式求值、格判据和环分裂先例。新意须落在从四律强制分量、解的参数化和单输入判据上 | [双向翻译](Guarded.md)、[分类](Split.md)、[零扩张](Domain.md) |
| 历史细分与命名正确性的等价 | **补充候选**。对子式命名与用全局约束降深已有先例 | [精确的框架条件](Flatten.md)、[保留赋值的扩张](Definitions.md) |
| 非零象限分类、有限链支撑语言、加权时间覆盖 | **新的联动推导，优先权更不确定**。多值模型检验、阈值分解和分配格表示均已有先例 | [非零象限](Support.md)、[有限链](Chains.md)、[覆盖与可达性](Coverage.md) |

## 1　DTDS 的原问题和单主体修订

[Rong 与 Ding，*A discrete-time temporal deontic STIT logic based on interpreted systems*，v3](https://arxiv.org/abs/2510.22175v3) 的 [定义 1](https://arxiv.org/pdf/2510.22175v3#page=5) 允许任意非空有限主体集，并列出个人与全体两种语法。定义 3 的 D3 取关系交，定义 5 的 A3 只给一个方向。主体只有一位且两个符号有别时，关系相等，原式系却允许联合关系严格细于个人关系。本库的两历史反模型定位了这个缺口。若把联合算子直接定义成唯一的个人算子，就不出现这个缺口。讨论范围局限于这一具体读法。

[Schwarzentruber 2012](https://doi.org/10.1007/s11225-012-9445-4) 以及 [Ciuni 与 Lorini](https://iris.uniroma3.it/bitstream/11590/402165/1/Comparing%20semantics%20for%20temporal%20STIT%20logic.pdf) 已研究相交与包含语义。按主体子集给算子编址时，单元素全集与个人集合本来就是同一个指标。[Balbiani、Herzig 与 Troquard，附录 A.5](https://arxiv.org/pdf/0704.3238#page=16) 已用附加主体的平凡行动处理保守扩张。这些结果都限制了可以主张的新意。

本轮 `Canonical.original_complete` 证明原系统恰好刻画放松 D3、同时保留联合关系等价性的框架。`Canonical.repaired_complete` 独立证明修订系统恰好刻画原 D3 语义。`Repair.elimination` 给出可证性消去。`Fine.visible_complete` 允许任意嵌套联合算子，但不允许第二人的个人行动和义务算子。这是一个双主体语法片段，不能代替任意多主体完备性证明。`Fine.fast_eq` 证明先试小反例与通用判定的结果一致。

## 2　判定复杂度与降深

原文 [§4.4 末页](https://arxiv.org/pdf/2510.22175v3#page=19) 证明 2-EXPSPACE 上界，提出 2-EXPTIME 完全性的预期。[Boudou 与 Lorini 2018，定理 9.5](https://www.ifaamas.org/Proceedings/aamas2018/pdfs/p381.pdf#page=8) 已在另一种分支时间设定得到双指数时间结果。需逐一比较是否要求所有分支成为历史、全体行动能否直接进入公式、是否有义务算子。本库处理解释系统及其 D0–D8。原文关于完整离散分支时间模型的其他问题仍独立存在。

行动复制、可接受路径和回填在原文第 3 节已有。本库要额外说明，按实际时刻压缩后，每个目标行可以在**指定的那个**时刻选择代表。某两个时刻压成同一张表，不保证任意代表都在同一时刻。这是相邻时刻之间同时保留最大相容边的证明要点。再用整表删除代替枚举候选边集，才得到时间分析。`Tableau.decideDTDS_iff`、`initial_iff`、`Bound.double` 已核查。复杂度类的完整机检尚缺机器模型、具体实现模拟和源困难性证明，见 [Tableau §5](Tableau.md) 与 [Synthesis](Synthesis.md)。

[Halpern 与 Vardi 1989，第 226–228 页](https://www.cs.rice.edu/~vardi/papers/stoc86rj.pdf#page=33) 的交替机编码已有两层知识算子。[Halpern、van der Meyden 与 Vardi，表 1](https://arxiv.org/pdf/cs/0208033#page=7) 给出相关复杂度分类。[De Giacomo 与 Vardi 2015，定理 6](https://www.cs.rice.edu/~vardi/papers/ijcai15b.pdf#page=5) 是有限迹综合困难性的外援。[2024 年的先手约定](https://ijcai.org/proceedings/2024/0358.pdf#page=2) 明确了两种策略可读取的前缀。开集游戏确定性、有限分支树上有界等待的论证已有一般理论，见 [Determinacy](Determinacy.md)。这些结果不能列作原创。

[Goranko 与 Vester 2014，命题 3.2](https://philarchive.org/archive/GORODP#page=8) 用全局约束命名子式。[Flatten](Flatten.md) 的具体加强是给出 $p\land\Box G\Gamma$ 的精确语法、节点与字母界，以及逐时细分恰为该变换在给定等价框架上处处保可满足性的条件。只测 $X\neg\Box\top$ 的扁平式就能检测合流。[Definitions](Definitions.md) 另保留旧字母赋值并涵盖完整行动和义务语言。[Shift](Shift.md) 的算子串检验属于已知的多模态路径包含对应方法，可与[文法逻辑的关系语义](https://www.lsv.fr/Publis/PAPERS/PDF/ddn-gf-issue.pdf#page=9)对读。

## 3　注记、半连接与域独立性

[Kolaitis，*Semijoin Functions on Annotated Relations*，v2](https://arxiv.org/abs/2603.00448v2) 的定义 1 给出四律，命题 2 已刻画**通常乘积半连接**满足定义的条件，第 17 页第 3 问讨论保护片段对应能否推广。[Leinders、Tyszkiewicz 与 Van den Bussche](https://arxiv.org/abs/cs/0407007) 的经典对应、[Green、Karvounarakis 与 Tannen，定理 4.3](https://web.cs.ucdavis.edu/~green/courses/ecs289f-w10/pods07.pdf#page=4) 的多项式求值、[Dannert 与 Grädel，定义 4.2](https://www.logic.rwth-aachen.de/pub/DannertGraedel.pdf#page=12) 的保护求值都是直接先例。[Preservation Theorems in Semiring Semantics，定理 4.15](https://arxiv.org/pdf/2605.10829) 研究格半环上由同态保持导出正存在表达，所比较的运算和约束与四律不同。

[Guarded](Guarded.md) 固定有限非空共用数据域、关系原子保护输出、正存在语法，表达力要求逐元组同值且一次翻译适用所有数据库。通常乘积半连接在任意交换含幺半环上都能和这套语言互译。加上 P1–P4 后，连“任一代数查询都能译成保护查询”这一方向也迫使算子为通常半连接且半环为有界分配格。经典版的差、否定、按取值集合保护的约定以及无限域上的有限支撑表，不能径直纳入这里的结论。

[Bandelt 与 Petrich 1982](https://doi.org/10.1017/S0013091500016643) 研究环与格的次直积。[Il’in 2012，命题 2.9，俄文刊页 284](https://www.mathnet.ru/links/b0df6abd437f25b663f87234fcdd6a31/smj2305.pdf#page=8) 给出更直接的分裂先例，见[英译本 DOI](https://doi.org/10.1134/S003744661202005X)。以可加逆元理想取商，若商中每个元素 $x$ 都有某个 $z$ 使 $x+z=z$，则原半环分裂为环与该商的直和。由正交幂等元构造积同构也有 [Mathlib 的实现](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Idempotents.html)。因此分解方法本身不宜列为首创。

[Split](Split.md) 用四律和逐项多项式性，从一个标量值 $p(0,1)$ 强制分量，并给出所有算子的参数化、投影总量、置换条件和有限情形。去掉加法正性的研究超出原问题的正幺半群前提。[Domain](Domain.md) 证明，向任意较大数据域作单射零扩张时保持结果，仅结合 P4 就强制加法正性。再有四律与多项式性时，域相容等价于一次单点输入测试，也等价于统一查询可表达性。这里允许零列关系和任意域单射。已有的域独立性、支撑与关系演算研究见 [Badia、Kolaitis 与 Noguera](https://arxiv.org/abs/2501.16543)。

## 4　联动结果的优先权边界

[Support](Support.md) 的非零象限分类假设典范序反对称，允许外加任意系数，固定的是原始输入支撑。[Chains](Chains.md) 给出有限 Łukasiewicz 链上各项语言的精确界。取支撑是“非零给顶”，与只检测是否等于顶的算子不同。若允许否定、剩余蕴涵等更强运算，许多格运算在通常多值逻辑中已有定义。这里的限制属于指定运算签名的可表达性结果。

[有限分配格的多值表示](https://www.cs.utoronto.ca/~sme/papers/2001/CONCUR01.pdf#page=3)、[模糊转移系统的关系提升](https://basics.sjtu.edu.cn/~yuxin/publications/fuzzy1.pdf#page=3) 均有先例。把多值运算按阈值分开也很常见。[Coverage](Coverage.md) 的候选新意在于同一个单行检验刻画半连接与最大时间覆盖的可表达性，再把覆盖接到整表删除、公平历史和可满足性。任意非零阈值对全部实例准确当且仅当它是素阈值。所有非零汇总都可达到的条件恰为全序，两点族已足以证明必要性。这里的权重加在候选时间边上。对整套多值模态语义、概率或任意模糊逻辑没有提出同等结论。

## 5　检索范围与复核

- [查询与返回数](results/literature.json) 和 [题名索引](results/titles.csv) 保存了 OpenAlex、Crossref 的元数据快照。12 组主题各向两库取前 25 条。另按 6 个预印本的 OpenAlex 记录各取最多 100 个引文结果。共 750 条返回，题名按 NFKC、小写和非单词字符归一后有 586 项。这是题名去重数，可能合并同名论文，也可能保留改题版本。每行列出命中渠道，不表示逐篇读过。运行 `python literature.py` 将新检索存入临时目录，另执行 `python literature.py --export` 才替换快照。
- DTDS 与半连接两篇的预印本记录此次都返回零条前向引用。其余四项各得 8、33、100、9 条。单条记录可能没有合并期刊与会议版本，100 条是截断上限。零条记录不足以支持任何优先权结论。
- 另检索 arXiv 全文、公开学术网页、作者主页及 GitHub。交叉使用作者、同题版本、勘误、singleton、super-additive、hidden agent、perfect recall、satisfiability、nesting、guarded fragment、semijoin functions、support、zero-sum free、direct product、V-semirings、relation lifting、join-irreducible 及俄文关键词。上面标出实际对读的关键定理，其他命中仅为线索。
- GitHub 的六次仓库检索使用 `"STIT" logic language:Lean`、`semijoin semiring`、`guarded fragment logic language:Lean`、`STIT temporal logic`、`semiring provenance` 和 `DTDS logic`。另核 [provenance-lean](https://github.com/PierreSenellart/provenance-lean) 与 [AnonymousProvenance/lean](https://github.com/AnonymousProvenance/lean) 的项目说明，已有带注记关系代数的 Lean 工作。未覆盖所有仓库的代码正文，不主张首个 Lean 库。
- Elicit 的接口没有开放此次 API 权限。Semantic Scholar 返回限流，DBLP 自动访问受限。未在需要订阅的索引中完成穷尽检索。文献比对不能排除别名、未索引论文、尚未公开的证明，尤其应继续核对非英语代数文献和不同运算签名下的等价结果。
