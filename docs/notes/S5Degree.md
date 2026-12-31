# S5 的模型大小與析取的作用域

[Lean 證明](../../src/S5Degree.lean) · [文獻核查](HistoryPriorArt.md) · [歷史框架的負極性界](UniversalBoundaries.md)

## 印本中的命題

Caridroit、Lagniez、Le Berre、de Lima 與 Montmirail 的 [AAAI-17 論文](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=2) *A SAT-Based Approach for Solving the Modal Logic S5-Satisfiability Problem*，頁 3865 定義 2、頁 3866 引理 2 和定理 2，與[作者稿](https://www.cril.univ-artois.fr/~lagniez/papers/CaridroitLBLM17.pdf#page=2)對讀。本文針對其印出的否定正規形（NNF）遞推與定長布爾翻譯。未測試作者的 S52SAT 及其預處理。[獨立複核](S5Review.md)另記第三方 KhSAT 的實測、表規則的版本差異與引用追查。以下 S5 取指定世界所在的等價類，可達關係在該類上是全關係。

令 $dd$ 在文字及常量上為零，合取相加，析取取最大，經 $\Box$ 不變，經 $\Diamond$ 加一。定理 2 用 $dd(\varphi)+1$ 個世界展開 $\varphi$ 並聲稱保持可滿足性。以下例子直接落在 NNF 中。

## 兩字母的反例

取 $L_0=\neg p$，$L_1=p\land\neg q$，$L_2=p\land q$。令

$$
 A_2=L_0\land\Box\big(L_2\lor(L_0\land\Diamond L_1)\lor(L_1\land\Diamond L_2)\big).
$$

指定點滿足 $L_0$。在這一點，箱內只能選第二支，必須有 $L_1$ 世界。到達那個世界，同一個箱內析取只能選第三支，又必須有 $L_2$ 世界。三個標籤互斥，三個世界也確實足夠。印出的遞推卻只給 $dd(A_2)=1$。引理 2 的析取步從某個表項只選一支跳到整張表只需按較大一支付費。同一個析取經由外層箱子分發到不同表項後，各處可以被迫選不同支。按同作者法文版第 7 條的見證讀法，配合條件 2–6 可推出至少三個不同表項。英文印本第 7 條末尾印成 $s$，漏了撇號。照字面讀會使引理 1 失效，補回撇號後引理 2 的上界仍失效。詳見[兩種讀法的機檢](S5Review.md)。

## 誤差無界

對 $n\ge1$，取 $n$ 個字母，令 $L_i$ 表示前 $i$ 個字母全真且下一個為假，$L_n$ 則只要求全真。定義

$$
 A_n=L_0\land\Box\left(L_n\lor\bigvee_{i<n}(L_i\land\Diamond L_{i+1})\right).
$$

每個 $A_n$ 的深度都是二，$dd$ 恆為一。每個滿足模型必須依次實現全部 $n+1$ 個標籤。在第 $i$ 個世界恰使前 $i$ 個字母為真即可取到下界。Lean 同時證明下列結果。

| 聲明 | 結論 |
|---|---|
| `many`、`exact_size` | 任意滿足模型中有 $n+1$ 個不同世界。存在恰有 $k$ 個世界的模型當且僅當 $k>n$ |
| `tr_iff`、`tr_size`、`translation_fails` | 對 $k>0$，實際布爾展開可滿足當且僅當 $k>n$。當 $n\ge2$，原公式可滿足而指定大小的翻譯不可滿足 |
| `unbounded`、`chain_stats` | 固定 $dd=1$ 和深度二仍無統一的有限世界數上界 |

## 兩種作用域與修正

用 $c_b$ 表示需要預留的見證數，$b=0$ 表示只需照顧一個指定位置，$b=1$ 表示同一子式可能需要在多個位置滿足。文字與常量取零，合取照舊相加。其餘三條規則為

$$
\begin{aligned}
c_0(A\lor B)&=\max(c_0(A),c_0(B)),\\
c_1(A\lor B)&=c_1(A)+c_1(B),\\
c_b(\Box A)&=c_1(A),\qquad c_b(\Diamond A)=1+c_0(A).
\end{aligned}
$$

在全關係下，一個菱形只需挑一個見證，供所有需要它的位置共用。遇到箱子則要保留整個類中各位置可能用到的見證。按公式歸納，選出的有限支持集連同指定點，在任意保留它們的子模型中仍足以維持所需的真值。這給出

$$
\operatorname{Sat}(A)\quad\Longleftrightarrow\quad
\operatorname{SAT}(\operatorname{tr}(A,c_0(A)+1)).
$$

`support`、`corrected`、`cost_bounds`、`tight` 分別給出見證保留、翻譯等價、$dd\le c_0\le \#\Diamond$ 及在 $A_n$ 上恰取到最小世界數。這是一般上界，未主張對每個輸入都求出最小模型。

## 原界仍然成立的精確範圍

若在最近的模態祖先為 $\Box$ 的每個析取處至少一支的 $dd$ 為零，原界仍成立（`safe_degree`）。這是逐式充分條件。另有一個對整批公式的充要條件。對字母表寬度、模態深度、菱形出現數分別給定上限 $p,d,q$，則

$$
\big[\text{此範圍內所有 NNF 公式都可用 }dd+1\text{ 展開}\big]
\quad\Longleftrightarrow\quad p\le1\lor d\le1\lor q\le1 .
$$

`budget_iff` 的必要性由 $A_2$ 一次給出。充分性分別用按賦值合併世界、深度一時的作用域限制、菱形總數界。字母編號從零起算，任意有限字母表可先連續重編號。

## 可重跑的檢查

首項依次輸出字母表寬度、深度、原度數、修正度數、菱形數。後兩項比較同一析取放在根處及箱內的修正度數。

```lean
import S5Degree
open Foundations.S5Degree
#eval [1,2,3,5,10].map fun n =>
  (width (chain n), depth (chain n), dd (chain n), cost false (chain n), diamonds (chain n))
#eval cost false (.either (.dia (.pos 0)) (.dia (.pos 1)))
#eval cost false (.box (.either (.dia (.pos 0)) (.dia (.pos 1))))
```
