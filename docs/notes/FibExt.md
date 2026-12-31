# 把历史认作互异路径后，分叉门槛如何改变

[框架对应](../../src/FibExtFrame.lean) · [精确界](../../src/FibExt.lean) · [两处分情况](../../src/FibExtThin.lean) · [标签与时间表](../../src/FibExtDense.lean) · [宽度与保真](../../src/FibExtWidth.lean) · [原语义的三处界](FibSplit.md)

固定主历史 $h$，记 $C_t(g)$ 为 $g$ 在时刻 $t$ 的类，$W(t)$ 为 $C_0(h)$ 在时刻 $t$ 分成的类数。保留记忆条件 $C_{t+1}(g)\subseteq C_t(g)$，原子的值仍可依赖历史。这里另考察一条假设

$$
\text{Distinct}\qquad (\forall t\ C_t(g)=C_t(w))\ \Longrightarrow\ g=w.
$$

它把每条历史认作各层类组成的互异路径。一般 DTDS 允许两条历史永远同类。外延性既不要求每条可能的无穷路径都在模型中，也不要求当前原子只由节点决定。以下 Lean 声明均在 `Foundations.FibExt`。

## 一条两处的公式

$$
\Psi=G\Box\big(\neg p\land FG\neg p\land G\neg\Box\neg Xp\big).
$$

在本库语法中共 42 个结点，单字母，深度二，箱子两处。`laws` 把它还原为三条要求。

1. 每时刻主类全假。
2. 每条初始历史从某时起永远为假，截止时刻可以逐历史不同。
3. 初始类中每条历史在每个时刻都还有同类见证，见证下一刻为真。

第三条用于主历史时，见证在下一时刻必须离开主类。若某个后继类只有有限条历史，取它们共同的截止时刻，此后该类内再也找不到第三条的见证。由记忆，后来可见的历史只会更少。因此主类每步严格缩小，初始类的每个后继类都无限。`Strict` 与 `Many` 分别表达这两个条件，后者要求能避开任意给定的有限表。

反过来，在初始类内的每时刻每个类选一条历史，下一刻只给被选者赋真。在主类中选下一刻会离开者。在其余类中避开本类沿祖先链的全部旧见证。当前只有有限个祖先，故总能选到。已选者下一步已在主类外，后来不能再次被选。这就保证每条历史至多一次为真。`record`、`same_pick` 保证同类中从任何代表出发都选到同一条历史，`once`、`assign` 验证赋值。由 `correspondence` 得逐框架等价

$$
(\exists V\ (s,V,h)\models\Psi)\quad\Longleftrightarrow\quad
\mathrm{Strict}(s,h)\land \mathrm{Many}(s,h).
$$

加上外延性后，任取同类中另一条历史，两者终将分开。反过来，若类中每条历史总能在更晚时刻与某条同类历史分开，就能避开任意有限表。逐项处理，在当前类里遇到表中成员时，沿一次分开转到不含该成员的后继类。记忆保证排除的历史不会回来。`many_iff` 和 `ext_frame` 因而把上式后项精确换为 `Sharp.Splits`。

## 每一层的最佳界与同一个模型的界不同

普通 DTDS 中，在 [Linear 的模型](Linear.md) 里把每条历史复制可数无穷次，同一条历史的所有副本永远同类。主类每步失去一组，任何类都无限，故可以赋值满足 $\Psi$。任一已离开的类不再分开。`repeated_model`、`repeated_leaf`、`repeated_width` 证明同一模型在所有时刻都有 $W(t)=1+t$。

外延历史下，令 $b:\mathbb N\to\mathbb N$。`envelope` 给出

$$
\begin{aligned}
&\exists\text{外延满足模型，所有 }t\text{ 都有 }W(t)\le1+t+b(t)\\
&\hspace{4em}\Longleftrightarrow\quad b(t)\longrightarrow+\infty .
\end{aligned}
$$

这里 $b$ 可任意慢地趋于无穷，也允许局部下降。固定任意有限时段，可令 $b$ 在这段恒为零，故该段上 $1+t$ 仍能全部取到。没有任何一个外延模型能把超出 $1+t$ 的部分永远限制在常数内。

**必要性。** 第一步离开的一个类，此后其中每条历史都持续分开。有限次选取分叉，它便能在某层供给任意多的互异代表，且以后这些代表一直互异。第 1 层的主类在时刻 $u\ge1$ 至少另有 $u$ 个互异代表，两组不会合并。`offshoot`、`disjoint`、`excess` 证明 $W(u)-u$ 趋于无穷。精确表述用 `AtMost` 的否定，允许有的层无限。

**充分性。** `slow` 证明更一般的结论。对任意至多两处且在普通语义可满足的公式，只要 $b(t)\to+\infty$，就能找到符合上述逐层上界的外延模型。

- 若内层箱子是正出现且有嵌套，只有一处最外箱子。每时刻为可能失败的外层全称选一个反例，其余正要求可随关系缩小而保持。见证下一刻成为单独一类。只含一处时也适用。`thin_model` 给出固定的 [fan](../../src/LinearSplit.lean) 模型，宽度 $1+t$。
- 若内层箱子均为负出现，涵盖没有嵌套的情形，先用 `Sample.small` 取得可数模型。保留唯一的主历史，在每个时刻 $d$ 另复制当时整个主类，复制品在 $d+1$ 一起离开。离开后对内层可能性只需保留每个原有见证。因记忆，后来所需的见证总在出发时的主类中。
- 为使复制品最终互异，给每条原历史编自然数号。复制品附带标签，第 $i$ 位在 $0,\ldots,i$ 中任取，最终恒等于原历史号。任何有限前缀都可以补成任意指定号码。因此即使分开了有限段标签，在每个新类内仍可找到每条所需原历史的复制品。`lift_all` 与 `wide_transfer` 验证保真。
- 进度为 $k$ 时只让前 $k$ 组离开者显示前 $k$ 位标签。每组至多 $k!$ 类，总附加费用至多 $k\cdot k!$。`stage` 只有在以后预算都够时才前进一步。`affordable` 和 `reaches` 保证不超支且进度趋于无穷。`bundle_dist` 由所有标签位相同推出原历史相同，`width` 给出所有类的有限编号。这是模型存在证明，不要求预算可计算。

## 一条公式刻画全部两处式的统一框架

[`FibUniversal.lean`](../../src/FibUniversal.lean) 中的 `Universal s h` 表示，**固定框架和主历史，对于每个在某个记忆模型上可满足的至多两处式，这里总有赋值使它成立**。允许不同公式选择不同赋值。`universal_iff` 与 `correspondence` 合起来给出

$$
\mathrm{Universal}(s,h)
\quad\Longleftrightarrow\quad \exists V\ (s,V,h)\models\Psi
\quad\Longleftrightarrow\quad
\mathrm{Strict}(s,h)\land\mathrm{Many}(s,h).
$$

必要性只需取 $\Psi$，它已在上面的重复历史模型中满足。充分性可以沿用证明 `assign` 时选出的历史。

1. **给历史编号。** 在时刻 $\operatorname{pair}(i,j)=(i+j)^2+i$，把各类选出的见证着为颜色 $i$。没有按此选出的历史着为零。一条历史至多入选一次，配对函数又是单射，故着色相容。任取时刻 $t$ 的类和颜色 $i$，沿其中一条历史走到 $\operatorname{pair}(i,t)\ge t$。该时刻的选择就在原类内。`color_full` 证明每个类里都能找到每种颜色。
2. **内层全负或没有嵌套。** 对给定公式先取可数的旧满足模型。把一直在主类的历史投到旧模型的主历史。其余历史依最后仍在主类的时刻 $d$ 和颜色，投到旧模型第 $d$ 层主类的相应编号。号码无对应时取旧主历史。现在考察新模型的第 $t$ 层。若仍在主类，该类中每条历史投到旧主类，且可取下一步离开的一支，在这支中用颜色找到任一所需旧见证。若已离开，该类的全部成员共享同一个 $d<t$，颜色仍齐全，也就保留了旧模型后来可能需要的全部见证。`maps_up` 和 `wide_transfer` 使满足性传回指定框架。
3. **只需一条反例的情形。** `thin_model` 先在 fan 上满足。再把每条历史投到自身最后仍在主类的时刻，始终未离开的投到主历史。`fan_down`、`fan_up` 证明这个投影保持同类关系，并能从同类中提起任意备选历史。`morph` 按公式归纳给出同值。两种构造均只用根的初始类。`universal` 将所得赋值扩回整个框架。

由 `ordinary`、`ordinary_width` 得到普通语义下的一个固定可数框架，可承载所有至多两处式，每一层的宽度同时最小，为 $1+t$。原有可数取样对更广的同极性片段给出 $1+t2^m$，这里的改进覆盖所有两处式，也覆盖严格内层全负的任意多处式。见 [universality](../../src/FibUniversal.lean) 与 [Negative.same_frames](../../src/FrameNegative.lean)。`fixed_ext` 则把 `envelope` 的存在量词提前到公式之前。给定预算 $b$，存在同一个满足 $W(t)\le 1+t+b(t)$ 的外延统一框架，当且仅当 $b(t)\to+\infty$。

`binary_iff` 还允许直接固定满二叉树的**所有**无限路径，并预先指定任一条作主历史。只要原子的值可以依赖整条路径，至多两处的可满足性就与普通 DTDS 一致。这里选定一条主路径作为求值点。[`BinaryTree.Sat`](../../src/BinaryTree.lean) 另外要求赋值由节点决定，且从根的每条路径求值都真。两种问题须分开。

固定框架到单带复杂度类的桥梁、检验式的最小性及[三叉树反例](../../src/FibThird.lean)见[固定框架](FixedFrame.md)。

## 出现次数

| 强制的性质 | 普通 DTDS | 外延历史 |
|---|---:|---:|
| 初始类中每条历史持续分开 | 3 | 2 |
| $W(t)-t\to+\infty$ | 3 | 2 |
| 对每个 $C$ 都有某层 $W(t)>1+Ct$ | 3 | 3 |

外延列见 `threshold`。一处总可在离开后即单独成类的 fan 上满足，两处总可取 $b(t)=t$，三处由 [斐波那契模型](FibSplit.md) 取到。普通列的持续分开、超过所有线性界见 [Sharp](../../src/Sharp.lean) 和 [SampleThreshold](../../src/SampleThreshold.lean)。表中没有把外延性、对所有路径补全、节点局部赋值三种不同要求合并。在 [非局部历史束的文献比较](PriorArtAudit.md) 中，前一项正是改用互异路径时改变的条件。

普通列三项合见 `ordinary_all`。其中第二项的下界由 `ordinary` 和 `repeated_width` 给出，上界由 `fib_extra` 给出。斐波那契数列超过任意预定的 $t+k$ 后，每一步至少增加一，因而一直超过该界。

Lean 4.8.0 已核验 `slow`、`correspondence`、`ext_frame`、`envelope`、`threshold`、`universal_iff`、`ordinary`、`ordinary_width`、`fixed_ext`、`binary_iff`、`ordinary_all`。`#print axioms` 仅列 `propext`、`Classical.choice`、`Quot.sound`。`repeated_width` 不依赖公理。
