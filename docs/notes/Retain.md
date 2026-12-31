# 从解释系统到单带判定与归约

[完全性](../../src/DTDSComplete.lean) · [原文语义](../../src/RetainSemantics.lean) · [首次停机时间](../../src/RetainHalt.lean) · [归约机的输出](../../src/RetainOutput.lean) · [点表生成](../../src/FrontComplete.lean) · [逐点删除](../../src/RetainGraph.lean) · [原包成本反例](Machine.md)

## 1　语言与时间界

设 $x$ 为任意布尔串，$n=|x|$。记 `Single.language x` 即 `(Pipeline.decideBits x).1` 为 $D(x)$。[Interpreted.language_iff](../../src/RetainSemantics.lean) 给出

$$
D(x)=1\ \longleftrightarrow\
\exists m>0\ \exists f:\mathrm{Formula}(\mathrm{Fin}\ m),\quad
x=\mathrm{packet}(f)\ \land\ \mathrm{Sat}(f).
$$

这里 $\mathrm{Sat}$ 在历史与自然数的笛卡尔积上解释。包头用一元码列出主体数，原子名和模态编号按 [BitSyntax](../../src/BitSyntax.lean) 的规范二进制字段写入。一个主体已满足非空条件。零主体、缺失子式、冗余后缀和非规范数字都被拒绝。

| 运行模型 | 统一时间上界 | 证据 |
|---|---|---|
| 固定带数、双向无限纸带、字母为空白和两个位值 | $2^{2^{6n+21}}$ | [Front.decision](../../src/FrontComplete.lean) |
| 一条向右无限纸带，原点左移停在原点，固定有限字母表 | $2^{2^{6n+22}}$ | [Single.decides](../../src/RetainUpper.lean) 和 [Single.solver_standard](../../src/RetainHalt.lean) |

两台机器从同一串出发。多带机读答案带头下的一格。单带机以状态的可选布尔值给出答案。上界覆盖两种答案和所有坏串。计时单位是各自模型的一次转移。

[DTDS.complete](../../src/DTDSComplete.lean) 证明 $D$ 对 `Single.Standard` 在多项式时间多对一归约下完全。这里的类由固定的确定型单带机、有限状态和字母表、全输入首停以及某个自然系数多项式 $p$ 给出的上界 $2^{2^{p(n)}}$ 定义。对类中每个 $L$，[DTDS.exact_lower](../../src/DTDSComplete.lean) 选出一份有限生成器 $G$，并给出一台固定单带机，在任何输入 $x$ 上用多项式时间写出 $s=(G.\mathrm{generate}(x))_1$，使 $D(s)=L(x)$。下标 1 取有序对的第一项。由 [ReductionAt](../../src/AlternationResult.lean) 还能读出这一份串对应单主体、一个命题字母、三处历史算子、模态深度二的公式。

以下区分三项计量。$q=G.\mathrm{limit}$ 是 [Alternation](Alternation.md) 给出的输出位长和生成访问计数的多项式界。归约机另有多项式步数界，见第 7 节。将 $s$ 放在判定机的初始带上，从该时刻算，第一次停机至多用 $2^{2^{6q(n)+22}}$ 步。[Single.upper_and_lower](../../src/RetainReduction.lean) 保留前一种计数与判定机的组合，后续证明另外给出归约机的实际转移界。

### 1.1　原文定义与时间切片

按 [Rong 与 Ding v3 第 5 页定义 1](https://arxiv.org/pdf/2510.22175v3#page=5)，主体集有限非空。把主体 $1,\dots,m$ 改用 $0,\dots,m-1$ 编号，可数个命题字母用自然数编号。[第 6–8 页定义 3、4](https://arxiv.org/pdf/2510.22175v3#page=6) 的四种关系都定义在 $H\times\mathbb N$ 上。[RetainSemantics](../../src/RetainSemantics.lean) 的 `Interpreted.System` 保留这四种关系和 $H$ 非空的证明。可满足性量化某个系统、某条历史和某个自然数时刻。

| 原文条件 | 从全关系到 [Recall.Expansion](../../src/Recall.lean) |
|---|---|
| D0、D1、D3、D5 | `System.sync` 先由 D0 得历史关系等时。个人行动和义务经 D1、D5 得等时。联合行动用 D3 取一个实际存在的主体，再用 D1。 |
| D2 | `Joint` 量化一个历史等价类和每个主体在其中选出的行动等价类，要求交集非空。`representatives` 将其改写为每人选一个点再找共同点。 |
| D3、D4 | `System.sliced` 以每个个人行动关系的交作为联合行动。下一时刻历史等价蕴含当前时刻每个主体行动相同。 |
| D5–D8 | 义务关系包含于当时的历史等价关系，逐点有后继，向右可接本人的行动关系，向左可接历史关系。 |

D2 从类族改写到代表点时，用 D1 验证每个所选行动类都在指定的历史类内。由交集非空得到共同点后，取一个主体便知该点属于指定的历史类。反向从每个选出的类中取代表，应用逐点条件，所得点属于所有选出的类。这里的选择用于语义证明。机器检查的是有限表上的行动码条件。

`System.sliced_rel` 证明全关系恰等于同时刻且对应切片关系成立。`assemble` 从 [Tableau.Model](../../src/Tableau.lean) 和给定历史反向构造全关系系统。`holds_iff` 对公式归纳，模态步据等时性缩小量化范围，时间步留在同一条历史。第 5 页文字把“直到”的第二项写作目标，第 8 页定义 4 第 9 项及同页 UFix 把第一项写作目标。两层 Lean 定义都采用后者，即允许目标在当前时刻已经达到，第二项只约束到达之前的时刻。`sat_iff` 证明两种可满足性对任一非空主体集等价。

## 2　为何每次保留测试都要重建点表

[Sweep.Tests](../../src/MachineSweep.lean) 允许调用者给出任意时钟、未处理后缀、已读历史和待输出前缀。仅由这几条带不能恢复完整候选点表。调用者保证了原包、查询点、旧存活表和清空的工作区。旧存活表只受编码长度约束。测试必须对任意这样的列表给出正确值，包括空表、乱序、重复项和以前某一轮从未产生过的列表。

[RetainService](../../src/RetainService.lean) 用同一个 `Generates` 程序做两件事。前端确认输入是合法包后，用它生成源点表。后端每次测试一个点，又从原包重建相同的完整点表。后一份放在独立工作带，退出时清空。[RetainLink](../../src/RetainLink.lean) 的 `testWire` 只接入原包、旧存活表、查询点、答案和本次分配的工作带，调用者的其他带保持原样。

[Retain.list_eq](../../src/RetainList.lean) 证明逐表生成的结果逐位等于 `DTDS.list`。对每张枚举表 $T$，若 $\mathrm{Good}(T)$，按完整行枚举顺序取 $T(x)=1$ 的行，逐项写出行码和表向量的拼接，再加字段边界。未通过的表贡献空串。证明把子类型选择和笛卡尔积的次序逐项展开，不去掉重复表或重复行。[Front.generates](../../src/FrontComplete.lean) 以此接入生成契约。

[MachinePrefix](../../src/MachinePrefix.lean) 中 $a=p_{2^k}$ 的两例仍适用。$a\land\neg a$ 与 $a\land Xa$ 可以给出相同点码和相同单元素存活表，前者在该表中可自环，后者不可自环。新程序扫描完整原包后得到不同的子式键，能检查后一式的下一步约束。原包位长进入预算，旧反例针对的仅按结构界计费的前提在这里没有采用。

## 3　单点判断怎样读出原定义

令 $X$ 是完整点表，$V$ 是旧存活表。点由行码接表向量组成。行码的顺序为全部子式位、全部主体许可位、两个持有者的联合模态掩码。只从包的句法生成三项辅助数据。

- [Front.columns_run](../../src/FrontColumns.lean) 按原树的先序写出各子式的完整前缀编码，保留全部重复出现。
- [SourceCols.rowMarks_run](../../src/SourceCols.lean) 写出长度为行宽的一元字。
- [SourceCols.stitBits_run](../../src/SourceCols.lean) 为每列写出其最外层是否为某个主体的行动算子。

[RetainZip](../../src/RetainZip.lean) 将子式字段与行首各公式位依次配对，重排为 [Fetch](../../src/MachineFetch.lean) 所需的键值链。查询首个匹配，未命中时取假。[Retain.read_bit](../../src/RetainBits.lean) 用子式枚举的投影等式证明查询结果恰等于 `readBit`。同一子式出现多次时，由于行码来自同一函数，各副本的位值相同。一般键值链上的查找仍照首个匹配处理。

[RetainMask](../../src/RetainMask.lean) 同步读两个等长点码，按给定的选择位决定是否比较，选择字耗尽后比较剩余全部位。行宽字全为一，取零位时跳过整行，比较完整表向量，得到同表关系。取行动标签的真位时只略过与个体行动无关的公式列，后面的许可位、两个持有者掩码和表向量全部比较。[selected_joint](../../src/RetainJoint.lean) 证明这一条件等价于同表且对每个主体 $i$ 都有 $\mathrm{Act}_i$。必要性用 $i=d.l$ 和 $i=d.r$ 分别取回两个掩码。两名持有者重合时，两个等式仍然都要成立。

[RetainShape](../../src/RetainShape.lean) 逐位比较父式键与构造子标记、一个或两个子式键拼接的结果，长度不符也会报告不等。[RetainTemporal](../../src/RetainTemporal.lean) 对子式列表中的候选子式做有界全称扫描。若命中 $z=Xp$，则检查 $x(z)\leftrightarrow y(p)$。若命中 $z=U(p,q)$，则检查

$$
x(z)\leftrightarrow x(p)\lor(x(q)\land y(z)).
$$

这里 $p$ 是先达到的目标，$q$ 是达到前维持的条件。通过测试为 $\neg x(z)\lor x(p)$。其他列不增加相应约束。前缀编码唯一性排除误匹配，子式封闭性保证真正的一个或两个参数都在扫描范围内。

[RetainEdge](../../src/RetainEdge.lean) 以 $C$ 表示所有列都满足上面的相容性条件，以 $S,J$ 表示同表和共同动作。时间边的测试为

$$
R(x,y)\ \longleftrightarrow\ C(x,y)\land
\forall z\in X\;(S(y,z)\to\exists w\in X\;(J(x,w)\land C(w,z))).
$$

这里两个量词都用 $X$。到 `inside` 才加上 $x\in V$ 和 $y\in V$，得到 $R_V$。[RetainFlood](../../src/RetainFlood.lean) 复用 [MachineFlood](../../src/MachineFlood.lean) 的初始化与扩张。初始集在完整点表中筛出，允许已经删除的点满足通过条件。每轮保留已有结果并沿 $R_V$ 逆向扩张一次，运行 $|X|$ 轮。最后查当前点是否属于结果。

[Has.prune](../../src/RetainGraph.lean) 把上面的检查合在一起。对同表的每个点 $y$，要求 $y$ 仍在 $V$ 中，有一条 $R_V$ 后继边，且对每个子式任务都可沿 $R_V$ 达到某个通过点。允许零步达到。即使所有任务一开始都已通过，独立的后继边检查仍然保留。`retain_iff` 由原有删除定理证明该测试的结果恰等于 `Sweep.retain` 的布尔位。

## 4　费用和有限控制

设 $T=2^{2^{6n+8}}$，$B=T^5$。点、点表、子式键、子式清单和辅助字都不超过 $B$ 位，见 [RetainContext](../../src/RetainContext.lean)。表中指数给出以 $B$ 为底的栈语言步数上界。

| 操作 | 指数 | 依据 |
|---|---:|---|
| 比较、取位、匹配子式形状 | 2 | `copy_run`、`read_run`、`testMask_run`、`shape_run` 的线性成本 |
| 以点码查存活、初始通过条件 | 4、13 | `member_run`、`Has.goal` |
| 全部相容条件、最大时间边、两端存活的边 | 21、30、32 | `Has.coherent`、`Has.arc`、`Has.inside` |
| 单轮逐点扩张、一个任务的逆向可达 | 36、79 | `Has.extend`、`Has.discharge` |
| 后继及所有任务、同表所有点 | 84、90 | `Has.works`、`Has.prune` |

[RetainQuant](../../src/RetainQuant.lean) 中存在量化把每项测试界的指数加二。全称量化通过否定反例实现，加四。[Retain.backward_run](../../src/RetainFlood.lean) 在统一单点测试因子上加四十三。测试条件只出现在证明中，机器语句由 [RetainPorts](../../src/RetainPorts.lean) 给出的栈顶操作、分支、接线及有限循环组成。

$B^{90}=T^{450}$。计入句法清单和辅助字的生成及擦除，`local_run` 的界为 $T^{451}$。设完整点表生成的费用为 $T^r$。重建点表和局部测试合在一起至多用 $T^{\max(r,451)+1}$ 步。由于每次旧测试计数 $c_x$ 满足 $c_x+1\ge1$，这也满足 `Sweep.Tests` 的乘法预算。坏串校验另由 `validation_cost` 计费。

[FrontComplete](../../src/FrontComplete.lean) 给出 $r=5308+57=5365$。于是 `Prepares` 和 `TestsAll` 的指数同为 $5366$。$5365+78=5443\le2^{13}$，由 `Link.sufficient` 得多带上界。

## 5　同一单带模型上的逐步核对

[RetainSingle](../../src/RetainSingle.lean) 把每个栈从顶向下顺序铺在一条轨道上，各轨同一深度的符号组成单带的一个字母，另加一位原点标记。空白、零和一彼此有别。带数固定，字母表随程序固定。初始输入只占源轨。原始串的首位就在原点，空串的原点为空白。每个模拟步骤都在原点开始和结束。

- 右扫开始时读整列栈顶，决定一次同步操作。压栈轨在原点写入新位，后续格写上一格的旧值。其余轨暂时保留。读到首个原来全空的列时仍写出该列，才能保存最长栈压入后的末位。
- 向左返回时，弹栈轨写入右邻的值，其他轨保留。回到有标记的原点时完成更新并擦掉标记。空栈弹出仍全空。若所有栈原先为空，两次处理都在原点进行。
- 控制到达栈程序退出位置，再用一次转移读出答案轨首格并进入有布尔答案的状态。其后按 [Alternation.Program](../../src/Alternation.lean) 对已决定状态的规则保持答案。

[RetainSingleSweep](../../src/RetainSingleSweep.lean) 分别写出读头两侧在右扫和左扫时满足的逐格等式。`column_update` 将两次局部操作合并为一次 `edit`。首个全空列与栈长度上界的等价只用于证明停机和时间，控制只检查读头下的符号。若最长栈至多有 $b$ 位，往返用时至多 $2b+2$。运行 $k$ 个栈步骤期间，任一栈长度至多 $n+k$，故 [Single.simulation](../../src/RetainSingleRun.lean) 的总界为

$$
(2(n+k)+2)k+1.
$$

[RetainUpper](../../src/RetainUpper.lean) 将 `Link.whole` 给出的栈步数上界代入上式。平方开销使双指数的最内层参数增加一。[RetainFinite](../../src/RetainFinite.lean) 还给出了控制位置的相等判定程序。对语句中的栈顶操作和守卫，可以枚举固定数量的输入观察逐项比较。这些比较用于构造控制位置的判等函数，运行时的下一状态由固定转移表给出。

## 6　首次停机与字母表

[Alternation.Program](../../src/Alternation.lean) 用 `answer q = none` 表示尚未给出答案，以 `some b` 表示已经决定。为使后续的局部演化模拟可以在原点读出答案，它在决定后保持状态与纸带，每步向左移动一次。这个约定影响观察读头的位置。因而 [RetainHalt](../../src/RetainHalt.lean) 另定义 `freeze`，第一次出现答案就把整份配置固定下来。`First M x t b` 同时要求第 $t$ 步读到 $b$，所有更早的时刻都无答案。

`before_answer` 证明两个运行在首次决定时刻及之前逐步一致。`earliest` 从一个时限内出现答案的证据中，找出同一时限内的首次决定。`first_unique` 证明决定时刻和布尔值都唯一。所以把上界落在首次停机处，无须增加回程时间。

原来的 `Program` 数据结构允许两个输入字母重合，也允许输入字母等于空白。`Separate` 排除了二者。`tagged` 给字母表增加一个三值标记，分别表示空白、输入零和输入一。每步先按原字母决定转移，重写时清除标记。`tag_run` 证明忘掉标记后，任一时刻的配置都与原先相同。`standard_iff` 由此给出 `Single.Standard L ↔ Alternation.DoubleTime L`。实际编出的程序原已区分输入字母和空白，`solver_standard` 直接给出这台判定机的首停界。

## 7　从输入到归约串

[FrontPoly](../../src/FrontPoly.lean) 的 `Can c w` 按以下顺序量化。先固定一段有限栈程序和一个多项式，再要求该程序在上下文 $c$ 的每个实例 $x$ 上，从指定输入带读数，在预算内写出 $w(x)$ 并复原其他带。最外层上下文 `input` 只有一条输入带，内容为 $x$，计费参数为 $|x|$。子循环的上下文增加一条一元索引带，计费参数仍为原输入长度。[FrontPolyLoop](../../src/FrontPolyLoop.lean) 的 `Can.asc`、`Can.desc` 与 `Can.repeat` 编译按升序、降序和重复拼接的循环，要求能用同一计费参数在多项式时间内写出循环次数的一元码。这样也约束了迭代次数。

### 7.1　把有限迹式写成位串

[RetainPrint](../../src/RetainPrint.lean) 的 `Print c f` 断言存在这样的程序，输出下式的前缀编码。此时尚未加主体数包头。

$$
\mathrm{embed}_{\mathrm{Fin}\,1}\!\left(
  \mathrm{enc}\left(\mathrm{rename}\left(\mathrm{code}\left(\mathrm{lift}(f)\right)\right)\right)
\right).
$$

`lift` 把原环境答复移到编号 1，留出编号 0 作挑战标记。`code` 把一步有限迹的选择排到时间块内，`rename` 调整命题字母的位置，`enc` 用一个字母和长为十二的时钟块表达这些位置。最后用 `embed` 放进单主体语言。

- `key_neg`、`key_conj` 证明否定和合取的输出分别为相应标签后接一个或两个完整子串。右支紧跟左支。[PrintFold](../../src/PrintFold.lean) 据此先写出重复合取所需的全部标签，再写基式和依次增加的各项。
- [RetainPrintCode](../../src/RetainPrintCode.lean) 中 `coded_adv` 把 $j$ 次移步化为 $j$ 份各含十二个下一步标签的前缀。`Print.play` 使用选择下标加一，`Print.reply` 使用控制位总数。有限迹的下一步还必须在目标块检查未停止。有限迹的 `untilF f g` 以 $f$ 为维持条件、$g$ 为目标。译到解释系统时，`Emit.untilF` 把 $g$ 的目标检查放在前面，把 $f$ 的维持检查放在后面。
- [RetainPrintBits](../../src/RetainPrintBits.lean) 的 `test_emit` 加入无挑战与首次挑战的两个分支。`coded_all` 按降序拼接时钟排除项，恰与 `Blocks.allFin` 从末项开始的结构一致。`Emit.main`、`Emit.full` 依次加入时钟、停止条件、复制和分叉条件及历史模态。`output_bits` 写入一元的单主体包头，输出逐位等于 `Three.bits`。

[PrintArena](../../src/PrintArena.lean) 生成格内、相邻、更新和目标条件，[SourceInitial](../../src/SourceInitial.lean) 据输入生成初始条件，[PrintSyntax](../../src/PrintSyntax.lean) 与 [PrintAddress](../../src/PrintAddress.lean) 生成计数与地址条件。[PrintResult](../../src/PrintResult.lean) 用这些程序得到 `PrintLower.printable G`。由 `Generator.emitted`，输出是先前 [finite_lower](../../src/AlternationGeneration.lean) 证明中使用的同一串。这里选择核验原机的否定答案，行制胜等价于 $L(x)=0$，又等价于目标公式不可满足。因此输入的正例恰好映到可满足公式。

### 7.2　首次停机就能读取完整输出

设上述栈程序的时间界是 $p(n)$。[FrontPolyMachine](../../src/FrontPolyMachine.lean) 把输出逆序存入工作栈，清空原输入，再将工作栈逐位弹回原输入栈。两次反转保留位序。整个栈程序至多运行 $K=5p(n)+2n+6$ 步。由第 5 节的模拟定理，单带机的时间界为

$$
(2(n+K)+2)K+1.
$$

[RetainOutput](../../src/RetainOutput.lean) 的 `printed_time` 检查最后两份配置。倒数第二份配置已经完成全部写入，头在原点，答案仍为空。下一步写回相同的原点字母并进入有答案的状态。由于先前的答案不可能自行消失，这一步正是首停。`print_origin` 得到 `AtOrigin`，要求整条纸带等于新串的初始纸带，包括末尾全部空白，且头在原点。空输出也必须满足这一条件。`printed_unique` 由初始带编码的单射性得到输出串唯一。

若只要求首次停机时整带正确，读头可停在别处，便是 `Transduces`。由 `stable_tape`，已决定状态的回程不会改变输出，由 `Program.head_bound`，回程步数不超过此前的运行时间。因此 `transduces_iff` 证明它与允许答后回扫的 `Poly.Computes` 等价。[DTDS.end_to_end](../../src/DTDSComplete.lean) 的归约采用较强的 `AtOrigin` 条件。

## 8　复核

以上 31 个 `Retain` 模块共 269 条具名定理，在 Lean 4.8.0 以警告即错误编译。逐项检查内核依赖后，15 项无公理依赖，14 项仅用 `propext`，14 项仅用 `Quot.sound`，22 项使用这两项，其余 204 项涉及 `Classical.choice`。有限控制的判等函数 `Single.stateEq` 可从程序构造。选择用于从等价类取代表等数学推理。实际机器步进只依赖状态和当前格，证明中的存在量化不充当转移指令。

下列 13 个样例独立运行。前九项依次读是否退出、输出首格和第一输入带首格。退出位均为真，输出依次为假、真、假、真、假、真、假、真、假。前两次查询检验首个重键和空键，第三次检验键长不匹配。接下来两次检验选择掩码耗尽后仍比较后缀，再后两次检验构造子和两个子式的精确拼接，最后两次检查非空表与空表中的成员。后四项在实际单带转移上同时测试压入、弹出和原点回扫，缺少第二位时取假，答案依次为假、假、真、假。这些例子覆盖单个部件，整机的任意输入结论由前述定理给出。

```lean
import RetainReduction
import MachineEval
open Foundations Foundations.Machine
def sample (p : Retain.Test (Fin 3)) (x y z : Word) (n : Nat) :=
  letI := p.dec
  letI := p.enum
  let d : Data (Fin 3) := fun i => if i=0 then x else if i=1 then y else z
  let s := evaluate p.code.stack n (p.code.entry,Retain.bank d Retain.zero [])
  (p.code.machine.halt s.1,s.2 .out 0,s.2 (.arg 0) 0)

def cols := Sweep.pack id [[true],[],[true],[false]]
#eval sample (Retain.read 0 1 2) cols [false,true,true,true] [true] 500
#eval sample (Retain.read 0 1 2) cols [false,true,true,true] [] 500
#eval sample (Retain.read 0 1 2) cols [false,true,true,true] [true,false] 500
#eval sample (Retain.masked 0 1 2) [false,true] [true,true,false] [false,true,false] 65
#eval sample (Retain.masked 0 1 2) [false,true] [true,true,false] [false,true,true] 65
#eval sample (Retain.shape [true,false] 0 1 (some 2)) [true,false,true,false] [true] [false] 65
#eval sample (Retain.shape [true,false] 0 1 (some 2)) [true,false,true] [true] [false] 65
#eval sample (Retain.member 0 1) (Sweep.pack id [[true],[false],[true]]) [true] [] 250
#eval sample (Retain.member 0 1) [] [true] [] 45

def secondBit : Cmd Bool := .seq
  (.act fun _ i => if i then .push true else .pop)
  (.act fun v i => if i then .push ((v false).getD false) else .pop)

def probe (xs : Word) (n : Nat) :=
  let P := Single.compile secondBit.stack secondBit.entry false true
  P.answer (P.run xs n).state
#eval probe [] 40
#eval probe [false] 40
#eval probe [false,true] 40
#eval probe [true,false,true] 40
```

