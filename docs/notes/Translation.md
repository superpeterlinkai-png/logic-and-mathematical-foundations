# 带前提的否定翻译

[Translation.lean](../../src/Translation.lean) · `Foundations.Translation`

这里把可证性本身写成一个可归纳的数学对象。公式由命题变元、假、合取、蕴涵生成。上下文 $Γ$ 是有限公式表。两个系统共用假设、蕴涵引入与消去、合取引入与消去、由假推出任意命题的规则。`Der true` 另允许由双重否定推出原命题，`Der false` 中该规则的使用者必须给出 $\mathtt{false}=\mathtt{true}$，因此不可用。

对原子 $p$ 取 $p^N=¬¬p$，假保持不变，合取和蕴涵按子式递归翻译。$Γ^N$ 对每个假设逐项翻译。`exactTranslation` 证明

$$
Γ\vdash_\mathrm{C} A \quad\Longleftrightarrow\quad Γ^N\vdash_\mathrm{I} A^N.
$$

## 证明的关键

1. `weaken` 先允许把推导移到包含原有假设的表。蕴涵引入中需在两边同时加入新的临时前提。`lift` 是只多加一项的情形。
2. 对每个公式 $A$，`stable` 在直觉主义演算内把 $¬¬A^N$ 化为 $A^N$。原子情形从四重否定回到双重否定。合取情形利用两个投影分别取得双重否定。蕴涵情形先临时假定 $A^N$，此时对 $A^N→B^N$ 的双重否定足以推出 $¬¬B^N$，对后件使用归纳假设，再解除临时假定。`mapDN` 正是这里所用的推理。
3. `translate` 沿原推导树递归。遇到双重否定消去时，目标已经被翻译过，因而第 2 步足够。
4. 逆向先用 `includeInt` 允许在经典系统中重用直觉主义树，再用 `roundtrip` 在经典系统中沿公式结构双向转换。蕴涵前件要反向转换。`substContext` 用提供的推导逐项替换假设，故能从 $Γ$ 取得 $Γ^N$ 中的每个假设。`cut` 只替换一项，是切规则可容许性的证明。

若想在原上下文、原目标下取得直觉主义推导，`restore` 给出一组充分条件。每个翻译后的前提须在原上下文内可得，且该上下文须能推出 $A^N→A$。对原子目标，后一条件就是局部双重否定消去。只把经典证明的步骤翻译完，所得结论仍然带着翻译。

## 依据与范围

Gödel–Gentzen 否定翻译的一个命题片段。[FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation/blob/master/README.md) 列有一阶否定翻译、序列演算的消切和算术理论。这里只核对了项目目录和说明，所有证明在独立定义的自然演绎中完成。没有处理析取、量词、归纳模式或算术公理，亦未给出任意证明的无切范式算法。
