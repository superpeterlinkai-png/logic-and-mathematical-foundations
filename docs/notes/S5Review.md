# S5 的菱形度數與最小模型　AAAI-17 定理 2 的獨立複核

[兩字母反例與布爾展開](../../src/S5Review.lean) · [表規則的兩種讀法](../../src/S5ReviewTableau.lean) · [離線枚舉](../../src/s5_check.py) · [一般反例族與修正上界](S5Degree.md)

Caridroit、Lagniez、Le Berre、de Lima 與 Montmirail 在 [*A SAT-Based Approach for Solving the Modal Logic S5-Satisfiability Problem*](https://doi.org/10.1609/aaai.v31i1.11128)（AAAI-17，頁 3864–3870）的定理 2 中聲稱，公式 $\varphi$ 在 S5 中可滿足，當且僅當 $\operatorname{tr}(\varphi,dd(\varphi)+1)$ 在命題邏輯中可滿足。**這個上界對一般否定正規形公式不成立。** 以下公式只含兩個字母，度數為一，最小模型有三個世界。直接寫出論文指定的兩世界展開即可導出矛盾。證明中的表規則另有一處版本差異，兩種讀法都無法支持這個上界。

## 一　沿原式檢查翻譯

[英文印本，頁 3864–3865](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=2) 要求命題字母表有限且非空。模型有非空的世界集，真值在指定世界判定，$\Box$ 和 $\Diamond$ 分別量化所有世界和至少一個世界。下文取字母表 $\{p,q\}$，指定世界編作 1。公式已在否定正規形（NNF）中，無常量、蘊涵或複合否定。依定義 2，文字的 $dd'$ 為零，合取相加，析取取最大值，經 $\Box$ 不變，經 $\Diamond$ 加一。下文對 NNF 直接寫 $dd$，沿用頁 3866 開頭的約定。

令 $L_0=\neg p$、$L_1=p\land\neg q$、$L_2=p\land q$，並令 $F=L_0\land\Diamond L_1$、$G=L_1\land\Diamond L_2$。保留二元析取的括號，取

$$
A_2=L_0\land\Box\big((L_2\lor F)\lor G\big).
$$

兩個含菱形的分支各有度數一，故 $dd(A_2)=\max(\max(0,1),1)=1$。三個標籤互斥且窮盡所有賦值。指定世界滿足 $L_0$，只能選 $F$，所以某個世界滿足 $L_1$。同一個 $\Box$ 也約束這個世界，它只能選 $G$，所以還要有一個滿足 $L_2$ 的世界。在三個世界依次賦予 $(p,q)$ 真值 $(0,0),(1,0),(1,1)$ 即得模型。

頁 3865 的翻譯從世界 1 開始，將 $\Box$ 展成合取、$\Diamond$ 展成析取。對兩個世界，令

$$
\begin{aligned}
D_1&=(p_1\land\neg q_1)\lor(p_2\land\neg q_2),\\
D_2&=(p_1\land q_1)\lor(p_2\land q_2),\\
C_i&=\big((p_i\land q_i)\lor(\neg p_i\land D_1)\big)
      \lor\big((p_i\land\neg q_i)\land D_2\big).
\end{aligned}
$$

展開式為 $\neg p_1\land(C_1\land C_2)$。由 $\neg p_1$ 和 $C_1$ 得 $D_1$，故 $p_2\land\neg q_2$。於是 $C_2$ 要求 $D_2$，但 $D_2$ 的兩支分別與 $\neg p_1$、$\neg q_2$ 矛盾。這裡只有四個獨立布爾變數，$D_1,D_2$ 都是縮寫。即使重用相同模態子式的翻譯，矛盾仍在。所以定理 2 從原式可滿足推出指定大小的展開可滿足的方向失敗。反向對任意正整數 $k$ 都成立，直接將 $k$ 行布爾值讀成模型即可。

## 二　表規則少了一個撇號

[英文印本，頁 3866](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=3) 以 $T$ 表示一組表項。每個表項是原公式的子公式集的一個子集，起始表項含原公式。第 6 條把箱內公式放進每個 $s'$。第 7 條的量詞為 $\exists s'\in T$，結尾卻印作 $\psi_1\in s$。[Lagniez 所存英文稿](https://www.cril.univ-artois.fr/~lagniez/papers/CaridroitLBLM17.pdf#page=3)、[Caridroit 所存英文稿](https://www.cril.univ-artois.fr/~caridroit/downloads/S5SATP_aaai_2017.pdf#page=3)及 [HAL 稿，PDF 頁 4](https://univ-cotedazur.hal.science/hal-02271408/file/AAAI.pdf#page=4) 同。

**依英文印本逐字讀。** 由 $\Diamond B\in s$ 就得到 $B\in s$。結尾沒有出現被量化的 $s'$，而 $T$ 已非空，故這個存在量詞不增加任何條件。這樣的表存在，恰好等價於公式有單世界模型。從表到模型，只保留起始表項，以該項是否含 $p$ 決定 $p$ 的真值。第 6 條涵蓋起始表項，第 7 條也把見證留在該項，按公式歸納即可證明項中各式都真。反過來，取單世界模型中所有為真的子公式作為唯一表項，即滿足全部條件。對 $A_2$ 而言，根處的 $\Diamond L_1$ 會迫使同一項含 $p$ 和 $\neg p$，故有模型卻無此種表。這時失效的是引理 1 從模型到表的方向。

**依作者的構表步驟讀。** 英文引理 2 證明第 4 步允許在別項見證，必要時新建表項。同作者[法文 JFPC 2017 版，頁 69–70](https://www.afpc-asso.org/assets/actes/actes-JFPC-2017.pdf#page=70)明寫 $\psi_1\in s'$，仍保留同一度數、引理 2 及定理 2。按這個版本，第 4、6 條要求每一項都有 $(L_2\lor F)\lor G$。第 2、3 條排除互相矛盾的文字，結合第 4、5 條，迫使起始項選左支中的 $F$，第 7 條給出的 $L_1$ 項選右支 $G$。再用第 7 條取得 $L_2$ 項。三項因各自含有互斥的文字而不同。取前述三世界模型中各世界為真的子公式集，便有恰含三項的表。

英文證明把 $g(\psi)$ 解作因 $\psi$ 而增設的表項數。在析取步，即使將該步寫成的 $g(\varphi)$ 按上下文讀成 $g(\psi)$，推理仍少了一步。單個表項只選一支，推不出整張表只需給其中一支安排見證。若 $g$ 只計一項的展開，箱子步又必須說明各項的需求怎樣合併。這裡兩個不同表項強制走不同支，且兩支的菱形沒有共同見證。即使讓構表程序任意重用已有項，最小的成功表仍超出 $dd+1$。

## 三　正規化會改變度數

把兩項存在要求直接寫進指定世界須滿足的合取式，得到

$$
B_2=L_0\land(\Diamond L_1\land\Diamond L_2).
$$

$A_2$ 蘊涵 $B_2$ 的理由見第一節。反過來，若指定世界滿足 $B_2$，它就滿足 $L_0$，而且兩個菱形已分別有見證。這時每個 $L_0$ 世界都滿足 $F$，每個 $L_1$ 世界都滿足 $G$，每個 $L_2$ 世界可選第一支。故兩式在每個指定世界等價。兩者都已是 NNF，卻有 $dd(B_2)=2$。將 $A_2$ 先改寫成深度一的 $B_2$ 再計算度數，會給出三個世界。這種改寫足以改變這個例子的結果。

頁 3865 對 $\operatorname{nnf}$ 說明了輸出須等價、否定只可出現在命題字母前，沒有唯一指定算法。這裡沿用對已是 NNF 的輸入保留原式的讀法。依據是頁 3866 直接假定輸入已是 NNF，以定義 2 的遞推計算度數，且引理 2 對任意 NNF 公式作結構歸納，沒有先消去模態嵌套的條件。若某個實作另行改寫再計度數，應以它實際交給翻譯器的公式檢驗。

[一般構造](../../src/S5Degree.lean)以 $n+1$ 個互斥標籤和 $n$ 個轉移分支延長同一論證。`chain_stats`、`exact_size`、`tr_size` 給出固定深度二、固定度數一而最小模型有 $n+1$ 個世界的族（$n\ge1$）。故在原度數上加任一固定常數仍不足。`corrected` 在可能分發到多個世界的析取處相加，在只需照顧一處時取最大值。`shallow_degree` 則保證模態深度至多一時原界有效。這也是判別後續文獻是否受影響的依據。

## 四　先例與後續用法

### 已有的 K 反例

Achilleos、Lampis 與 Mitsou 的 [*Parameterized Modal Satisfiability*，arXiv 版，§3，定義 2，PDF 頁 8–9](https://arxiv.org/pdf/0912.4941#page=8) 已對 K 使用同一組遞推，稱為 *diamond dimension*。另見[期刊作者稿，§4，定義 3、引理 3，頁 11–13](https://www.lamsade.dauphine.fr/~mlampis/papers/modal_journal.pdf#page=11)。其造模容許某點沒有後繼。例如 $A_2$ 在 K 中只需一個 $p$ 為假且沒有後繼的世界。此時 $\Box((L_2\lor F)\lor G)$ 因沒有後繼而空真。所以上述 S5 反例與該文的 K 造模可以並存。

更直接的先例是 Lagniez 等人的 [IJCAI-17，頁 677，Counter-Example 1](https://www.ijcai.org/proceedings/2017/0094.pdf#page=4)，又見 [de Lima，2019，例 7.1，印頁 129，HAL 版 PDF 頁 140](https://theses.hal.science/tel-04287565/file/deLima-2019-HDR.pdf#page=140)。作者已明確指出 $dd+1$ 用於 **K** 會太小，舉出度數三、至少需五個世界的公式。該例兩個菱形各要求一個帶箱子限制的世界，其中一個箱子要求所有後繼滿足 $p_1$，另一個要求所有後繼滿足 $\neg p_1$。若改成單一 S5 類，兩個箱子的量化域相同且非空，原例便不可滿足。本文 $A_2$ 的兩個見證在同一類中可以並存，發生衝突的是將不同世界的選支合算成一次。

### 作者後續文本

| 已核位置 | 與此處結論的關係 |
|---|---|
| [Lagniez 等，PoCR 2017，*A SAT-Based Approach for Solving the Minimal S5-Satisfiability Problem*，投影片 9–11](https://www.pragmaticsofsat.org/2017/session2_slides3.pdf#page=9) | 列出同樣的析取最大值與 $dd+1$ 翻譯。 |
| Lagniez 等，[IJCAR 2018，HAL 作者稿，§3，PDF 頁 6–8](https://univ-cotedazur.hal.science/hal-02271403v1/file/Article-17.pdf#page=6)及[法文 JFPC 2018，頁 85–86](https://www.afpc-asso.org/assets/actes/actes-JFPC-2018.pdf#page=85) | 定義 10 沿用原度數。最小模型的遞增搜索到 $dd+1$ 就停止。若直接套用於 $A_2$，會在最小可行大小三之前停下。 |
| Montmirail，[博士論文，2018，第二部 §1.1.1，印頁 76–77，PDF 頁 86–87](https://theses.fr/2018ARTO0407.pdf#page=86) | 定義 42、定理 8 的 S5 部分及引理 1 仍用原界。此處特別要求最小表。第 7 條仍漏撇號，證明第 4 步仍允許另建一項。最小表也避不開第二節的三項。 |
| Lagniez，[2019 年研究資格論文，HAL v3，印頁 182–183、189–190，PDF 頁 195–196、202–203](https://hal.science/tel-02488400v3/document#page=195) | 定義 77 的析取仍取最大值。圖 6.2 及相鄰討論指出估值常高於實際最小值。這個觀察沒有觸及度數低估最小值的情形。 |
| de Lima，[2019 年研究資格論文，§7.2，印頁 124–126，HAL 版 PDF 頁 135–137](https://theses.hal.science/tel-04287565/file/deLima-2019-HDR.pdf#page=135) | 單主體 KT5 即此處的 S5。定義 7.1 從 1 展開到 $n$，定義 7.2 沿用原度數，定理 7.4 卻只寫 $dd$。`no_extra_root_fails` 單獨檢查了這個一世界版本。 |

### 採用不同輸入形式的工作

Delmas、Garion 與 Giet 的 [MOLOSS，JIAF 2018，§4](https://home.mis.u-picardie.fr/~evenement/JIAF2018/articles/JIAF_2018_papier_12.pdf#page=4) 引 AAAI 論文時說，所需世界數隨菱形算子數線性增長。按 NNF 中菱形出現總數計，這項較弱的敘述有 `occurrence_bound` 支持。在 $A_n$ 上，菱形總數是 $n$，而 $dd$ 只有一。

Huang 等的 [IJCAI-19，§3.2、§4 末與 §5](https://ijcai.org/proceedings/2019/0153.pdf#page=2) 把公式先轉成 S5-NF。每一子句中，所有菱形文字合計對度數最多貢獻一，各子句再相加。子句在根處求值，菱形內也只剩命題文字的合取。該文把這個計數與原界聯繫起來，適用範圍可由深度一結果直接說明。Alviano 等的 [2021 年 ASP 方案，§§2.2–3](https://arxiv.org/pdf/2108.04194#page=5) 也採用 S5-NF。[2022 年惰性建立世界的作者稿，PDF 頁 2、10–11](https://pure.hud.ac.uk/ws/files/50443152/2022_LPNMR_CR_.pdf#page=10) 改按菱形文字分配世界。其例 7 的同一個 $\Diamond q$ 出現在兩個子句中，見證可以重用。$A_2$ 中兩個菱形的內容互斥，不能如此重用。

Su 等的 [*Satisfiability Threshold of Random Propositional S5 Theories*，2024，§2.2 及頁 4、8](https://doi.org/10.3390/axioms13040241) 重述一般 $dd+1$ 界。頁 8 實際套用到的 reduced 3-1-S5 公式深度至多一。因此，本反例指出其一般敘述的範圍問題，沒有推翻該處對特定輸入的展開。

### 先例檢索的範圍

截至 2026 年 12 月 30 日，在上述已核段落及下列檢索中，找到針對 K 的明確反例、英文表規則在法文版中的異文，以及沿用原界或限制輸入的工作。**未找到直接指出一般 S5 的 $dd+1$ 界失效的公開更正或反例。** 這項檢索不確立首發權。

- 依 AAAI 論文 DOI 反查引用。[OpenAlex](https://api.openalex.org/works?filter=cites:W2604674395&per_page=100) 返回 32 條，[Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1609/aaai.v31i1.11128?fields=title,citations.title) 返回 20 條，[OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1609/aaai.v31i1.11128) 返回 9 條。這些是各庫原始記錄，含重複版本和合集，也可能混入誤匹配，不能相加作為已讀篇數。另在 OpenAlex 追查 IJCAR 2018、IJCAI 2019、ASP 2021、SAT 2021、LPNMR 2022 各文及 Montmirail、de Lima 兩份長篇研究的後續引用。[原有書目記錄](../../results/history-citations.tsv)保留第一批 OpenAlex 結果。
- 公開網頁與 arXiv 全文索引以作者名、論文題名、`diamond degree`、`diamond dimension`、`S52SAT`、`S5CHEETAH` 交叉查找 `counterexample`、`erratum`、`correction`、`unsound`、`disjunction`、`upper bound` 等詞，另查法文和中文對應詞。沿 HAL、theses.fr、作者頁、會議論文集及出版商資料核對上述段落。在 GitHub 的公開倉庫和議題中追查求解器名稱、論文題名及實作線索。
- [Huang 等，SAT 2021，頁 225–241](https://link.springer.com/chapter/10.1007/978-3-030-80223-3_16) 只取得出版商摘要及書目。Semantic Scholar 的引用上下文接口限流。其餘未列入正文的檢索命中也有只核書目、摘要或關鍵詞位置者。未逐篇通讀引用集合，私人通信、未公開材料、未被索引或以不同術語發表的結果仍可能改變先例判斷。

## 五　重跑檢查

### Lean 聲明

[`S5Review.lean`](../../src/S5Review.lean) 與 [`S5ReviewTableau.lean`](../../src/S5ReviewTableau.lean) 的命名空間為 `Foundations.S5Review`。用 Lean 4.8.0 開啟 `-DwarningAsError=true` 編譯，依 [`verify.py`](../../verify.py) 的逐檔檢查對 12 與 13 條具名定理分別執行 `#print axioms`。這 25 條均無公理依賴，也沒有佔位證明。

| 聲明 | 證明依賴與結論 |
|---|---|
| `example_stats`、`model`、`chain_iff` | 直接在原有語法及語義上檢查無常量的 $A_2$、三世界賦值，以及 $A_2$ 與 `chain 2` 在每個世界等價。原生成器的空合取寫成 $\top$。 |
| `contradiction`、`expansion_iff`、`three_expansion`、`theorem2_fails` | 先對四個任意命題證矛盾，再核對世界從 0 編號的 `tr`，另給出三世界展開的滿足賦值。這條證明不調用表引理或一般反例族的最小模型定理。 |
| `flat_stats`、`flat_of_nested`、`flat_iff` | 由 $A_2$ 推出 $B_2$ 時無須假定字母的真值可判定。反向須辨別字母真假，故在任意世界集上對所有布爾賦值證明雙向等價。 |
| `printed_impossible`、`printed_lemma1_fails`、`printed_iff_one` | 逐字讀第 7 條，直接推出根處的文字衝突，另證全部 NNF 輸入的單世界判準。 |
| `first_forced`、`second_forced`、`witness_trace`、`witness_min`、`witness_lemma2_fails` | 依見證讀法從表的成員條件推出三項下界，再用 `threeRows` 提供實例。 |

### 離線枚舉

在倉庫根目錄執行 `python -I -B -S src/s5_check.py` 即可，僅用 Python 標準庫。程式按語法樹求值，逐一比較 $A_2$ 和 $B_2$，在兩世界時另對讀四變數展開。固定第一個世界為指定點，其餘仍有編號。表內數字按賦值計，沒有按同構合併。

| 世界數 $k$ | 全部賦值 $4^k$ | 滿足賦值 |
|---:|---:|---:|
| 1 | 4 | 0 |
| 2 | 16 | 0 |
| 3 | 64 | 4 |
| 4 | 256 | 36 |

根處的 $q$ 可真可假，其餘 $k-1$ 個世界中 $(1,0)$ 和 $(1,1)$ 都須出現。容斥計數給出 $2(4^{k-1}-2\cdot 3^{k-1}+2^{k-1})$，與枚舉逐項相符。

### 第三方 KhSAT 的實測

[KhSAT 的說明](https://github.com/pablofcastro/KhSAT/blob/a7f31681cd97d20c12ab6f91f5d4dc1872f49cf0/README.md)明示其 S5 程序取法於 AAAI-17。實測固定於提交 `a7f31681cd97d20c12ab6f91f5d4dc1872f49cf0`，使用 Python 3.14.7、Lark 1.3.1、z3-solver 5.5.0.0。核對所用八個 Python 檔案與該提交的 Git 物件一致。在該版本的專案根目錄執行

```sh
python -B s5_solver.py -v -i "~p & A (((p & q) | (~p & E (p & ~q))) | ((p & ~q) & E (p & q)))"
python -B s5_solver.py -i "~p & (E (p & ~q) & E (p & q))"
```

輸入中的 `A` 表示 $\Box$，`E` 表示 $\Diamond$。第一式即 $A_2$。解析後的語法樹與轉成 NNF 後相同。[`DiamondVisitor.py`，行 22–36](https://github.com/pablofcastro/KhSAT/blob/a7f31681cd97d20c12ab6f91f5d4dc1872f49cf0/S5/DiamondVisitor.py#L22-L36) 取析取最大值，返回 1。[`s5_solver.py`，行 45–66](https://github.com/pablofcastro/KhSAT/blob/a7f31681cd97d20c12ab6f91f5d4dc1872f49cf0/s5_solver.py#L45-L66) 將 1 加一後交給翻譯器，故畫面顯示 `Diamond Depth: 2`。程序對 $A_2$ 回報 `the formula is unsat`，對第二式 $B_2$ 回報可滿足。

保持第一式與[原翻譯器](https://github.com/pablofcastro/KhSAT/blob/a7f31681cd97d20c12ab6f91f5d4dc1872f49cf0/S5/toSAT.py#L39-L56)不變，直接指定世界數，便可檢查差別出在哪一步。

```python
from s5_solver import s5parser, tonnf, diamond_counter, tosat, Solver
formula = "~p & A (((p & q) | (~p & E (p & ~q))) | ((p & ~q) & E (p & q)))"
tree = s5parser.parse(formula)
nnf = tree.accept(tonnf.ToNNF())
print(tree == nnf, nnf.accept(diamond_counter.DiamondVisitor()))
for k in range(1, 5):
    s = Solver()
    s.add(nnf.accept(tosat.ToSAT(k), 1))
    print(k, s.check())
```

首行輸出 `True 1`。四次直接查詢依次返回 `unsat`、`unsat`、`sat`、`sat`。三世界時，原翻譯器已能給出滿足賦值。這次誤判發生在選定展開大小時。以上結果限於所測的第三方版本。[AAAI-17，頁 3867](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=4) 列出 S52SAT 的 `nm`、`nm+`、`dd`、`dd+` 四種配置。前兩種按模態連接詞總數計算，這個反例只涉及後兩種所用的度數估計。論文列出的 [S52SAT 下載頁](http://www.cril.univ-artois.fr/~montmirail/s52SAT) 本次未能連線，未實測作者的求解器。
