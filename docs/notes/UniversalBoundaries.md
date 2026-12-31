# 固定歷史框架的普適性與有限檢驗

[全域分類](HistorySpectrum.md) 已證明全部失效點為 $2^p+p$（$p\ge1$）。[負箱檢驗的最小成本](../../src/LogFrontier.lean) 也把下文的線性編碼改進到 $j+\lfloor\log_2j\rfloor+2$（$j\ge1$）。本頁保留首次失效與原構造的證明。

[精確門檻](../../src/FirstFailure.lean) · [自適應檢驗的下界](../../src/ThreeProbe.lean) · [單字母檢驗](../../src/OneLetterBasis.lean) · [保守擴張](Conservation.md) · [文獻定位](HistoryPriorArt.md)

**研究結論。** 按歷史必然在整棵語法樹上的出現次數計，允許不同歷史永久同類時，三處是逐式普適性第一次無法用有限個公式辨認的門檻。即使只要求承載恰三處、深度二、單字母的全部可滿足公式，結論仍成立。若改按負極性出現次數計，任何固定上限都可用一條公式辨認。對任意理論的共同可滿足性，則有一個可數、可枚舉、每式只用一字母且至多兩處的檢驗族。

## 先固定量詞

$F=(H,(R_t)_{t\in\mathbb N},h)$ 指定一條主歷史，$R_t$ 是等價關係，$R_{t+1}\subseteq R_t$。評價點是 $(0,h)$。原子可依賴時間與整條歷史。同類的兩條歷史即使後來一直同類，原子值也可以不同。$X$ 沿當前歷史前進，$\Box$ 在原時刻量化同類歷史，$\Diamond=\neg\Box\neg$。允許布爾算子和強直到。見 [Recall.dst](../../src/Recall.lean)。不使用行動或義務算子。

* $U_k(F)$ 指任一在某個記憶框架上可滿足、整式至多出現 $k$ 處 $\Box$ 的公式 $\varphi$，在 $F$ 上也有某個賦值使它成立。不同公式可分別取值。
* $U_\infty(F)$ 取消次數上限。這等價於能承載所有可共同滿足的**有限**理論，因為有限合取仍屬本語言。合取通常增加箱子數，對固定 $k$ 不可照搬此推論。
* $U_{\rm th}(F)$ 對每個本來可共同滿足的任意公式集 $\Gamma$，都要求存在一份賦值使全體成員同時成立。每一套 $\Gamma$ 可以有自己的賦值。

「檢驗」以根處公式為觀察手段。對任意有限表 $P$，允許取得所有能以共同賦值實現的真值向量

$$
V_F(P)=\{(\mathbf{1}_{F,v\models\varphi})_{\varphi\in P}: v\text{ 為一份賦值}\}.
$$

表中公式的長度、字母、深度和箱子數均無上限。從這個集合可以讀出任意子表能否共同滿足、任意一對是否在該點相互蘊涵、各項是否有效。若能直接檢查整個框架結構，手上的資訊會更多。下界只涉及這裡的觀察方式。

## 一、三處首次失去有限可檢驗性

| 普適片段 | 檢驗 | 機檢 |
|---|---|---|
| 0 處 | 所有非空有指定點的框架均符合 | [finite_zero](../../src/FirstFailure.lean) |
| 1 處 | $G\neg p\land G\Diamond(p\land XG\neg p)$ | [fresh_sat、necessary、available、finite_one](../../src/FirstFailure.lean) |
| 2 處 | $G\Box(\neg p\land FG\neg p\land G\Diamond Xp)$ | [原有框架定理](FixedFrame.md) |
| 3 處 | 對每個有限表 $P$ 都有通用和不通用的二叉框架，兩者的 $V(P)$ 完全相同 | [indistinguishable、no_adaptive](../../src/ThreeProbe.lean) |

一處的測試要求每個時刻 $t$ 都有一條仍與主歷史同類的歷史，在 $t$ 為真，以後恆假。主歷史一直為假，這些見證必然彼此不同。反過來，若唯一的箱子出現在負極性，每個時刻只需安排一個反例，正好能分給這些不同的歷史。若所有箱子都是正極性，把整個框架都映到原來的指定歷史就足夠。

### 一個字母如何迫使同一分支有很多條歷史

在二叉框架上，每個類細分時至多有兩個孩子。令 $S=p\land Xp$，把連續兩次的真值作為信號。令

$$
B=p\land XG\neg p\land G(\Box\neg S\land\Diamond XS).
$$

$C_0=S$，$C_{j+1}=\neg S\land XC_j$，使首次信號出現在第 $j+1$ 步。用通常中綴強直到寫

$$
D_n=C_{n+1}\land((\Diamond B)\,\mathsf U\,S).
$$

$D_n$ 要求主歷史在時刻 $0,\ldots,n$ 每次都有一條歷史從該時刻起滿足 $B$。它們各自只在起始位置給出一次脈衝，因而至少有 $n+1$ 條。每條見證所在的類必須無信號，並保留一個下一步有信號的孩子。二叉限制只留下一個可以無信號地繼續的孩子。主歷史在信號首次出現前也必須走這個孩子。當它在 $n+1$ 發出信號時，全部見證一起離開，此後也不能彼此分開。

[one_ray](../../src/ThreeProbeDemand.lean) 給的是 $n+1$ 個不同歷史名在**同一條**離開主幹的分支上，而非整個第 $n+1$ 層的寬度。時刻 $n$ 是末次同類的時刻。$D_n$ 本身可滿足，且只有一字母、深度二、三處箱子，其中兩處為負。若額外要求不同歷史最終分離，任何二叉框架在 $n=1$ 已經失敗。下文的通用二叉框架因此不能照搬到那個語義。

**單個 $D_n$ 的界可以精確取到。** [DemandSharp.exact_bound 與 all_exits](../../src/ThreeProbeDemandSharp.lean) 證明，存在能實現 $D_n$ 且每條離開主幹的分支最多容許 $k$ 個永遠同類歷史名的二叉框架，當且僅當 $k\ge n+1$。只在第 $n$ 個出口施加此上限，答案也一樣。取一條延續的軸，每一步分出一條從此一直有信號的支線。每條路徑有 $n+1$ 個副本，在軸上讓第 $i$ 個副本只在 $i$ 時刻取真。讓指定歷史取第 $n$ 步結束後分出的支線即可。這一構造可依 $n$ 換框架。下一節改為固定同一框架接納整個三處片段。

### 通用的對照框架如何構造

[ThreeStore](../../src/ThreeStore.lean) 用最終全零的二進制序列表示分支，按前 $t$ 位分同類。全零分支可以有任意自然數編號。首次在位置 $n$ 取 1 的分支至多保留 $2n+3$ 個編號。每條歷史由分支和編號共同給出。這個線性上界與任何通用二叉框架的 $n+1$ 下界同階，見 [sharp_order](../../src/ThreeThreshold.lean)。[精確重數構造](TightExact.md) 已用另一個固定框架把上界同時降到 $n+1$。

普適性的證明有三個步驟。

1. [ThreePolarity.classify](../../src/ThreePolarity.lean) 按語法分類。已有的同極性等情形沿用原證。至多一個負箱時，用 [ThreeSingle.criterion](../../src/ThreeSingle.lean) 在每個節點安排可單獨調取、取完後不再切換的反例。餘下的情形只有一個正的內層箱子，主歷史有至多兩類外層反例請求，任一節點有至多一類內層反例請求。
2. [ThreeStore.suits](../../src/ThreeUniversal.lean) 對那一個正箱記錄各時刻真值。請求可以在到目前為止整段真值相同的歷史中挑選反例。只從一個代表的原始等價類挑選，可能漏掉其他歷史上的反例。反向傳遞負箱只需要其參數確實為假，無須把每一個原始同類關係都恢復。
3. [ThreeDivide](../../src/ThreeDivide.lean) 在主幹每步增加兩個位置供外層反例使用，再加入一個內層請求。各節點依下一步正箱真值把候選分到兩個孩子。若兩色皆有，缺位可給新請求，若現有歷史同色，另一個孩子可單獨安排新請求。位置零留在左側，舊候選若走右側，其編號嚴格下降。[ThreeTrack.follow](../../src/ThreeTrack.lean) 由此證明每個候選都能在某條最終全零的歷史上實現。任意未穩定的編號則回到已穩定的位置零。最終聲明為 [ThreeStore.universal](../../src/ThreeUniversal.lean)。

### 為何任何有限表都會漏掉某個 $D_n$

先給定 $P$。對每個可實現向量選一份代表賦值，列出公式的全部子式及其賦值。表是有限的，即使公式含有 $G$ 或強直到，檢驗並未截斷時間。

* [cut](../../src/ThreeProbeChoice.lean) 在主幹逐步登記需要保留的反例。每步新增的請求數有固定上界，故任意晚都有一步離開的登記數不超過這個界。離開處的子式真值組合也只有有限多種。可找到較早的 $k$ 和足夠晚的 $n$，二者離開處的類型集相同。
* [graft](../../src/ThreeProbeFrame.lean) 把 $k$ 處的支線複製到 $n$ 處，副本足以保留選中的主幹反例，但讓每條新分支的歷史名總數小於 $n+1$。[assign](../../src/ThreeProbeJoin.lean) 匹配舊前綴和新後綴，[prefix_truth](../../src/ThreeProbeSplice.lean) 在接點保留直到式本身的真值，再向前逐步回推。
* [pullback](../../src/ThreeProbeCover.lean) 從原框架映滿改造後的框架，在每時刻保留並反映同類關係。任何新賦值都能拉回，因而沒有多出新的向量。改造後卻無法滿足 $D_n$。

量詞是 $\exists U\,\forall P_{\rm fin}\,\exists F_P$。每次可以依 $P$ 更換反例。若固定一對框架，直接詢問區分它們的 $D_n$ 即可。對自適應查詢，若一個策略能在 $U$ 上經有限步確認通用性，把這一次用過的表合併，就能在某個 $F_P$ 上重現全部回答。[no_adaptive_one_letter](../../src/ThreeProbe.lean) 甚至無須策略在反例上停機。此證不推出「所有 $k\ge 4$」的結論。

## 二、限制負極性後，任意固定上限都有單公式檢驗

展開縮寫後，奇數層否定之下的 $\Box$ 記為負。記 $N_k$ 為允許至多 $k$ 個負箱、對正箱數不設限的片段。令 $L_i$ 表示 $p_0,p_{i+1}$ 為真且 $p_1,\ldots,p_i$ 為假。各 $L_i$ 互不相容。定義

$$
Q_k=G\neg p_0\ \land\ \Box\left(FG\neg p_0\land
G\bigwedge_{i<k}\left[(L_i\to\Box L_i)\land
\Diamond X(L_i\land XG\neg p_0)\right]\right).
$$

[NegativeBudget.criterion](../../src/NegativeBudget.lean) 證明 $F$ 對 $N_k$ 普適，當且僅當 $Q_k$ 在 $F$ 可滿足。$Q_k$ 有 $k$ 個負箱、總共 $2k+1$ 個箱子，深度至多二。這是構造用量。每個負箱參數分到一個編號。正箱靠同類保持，負箱在需要時沿自己的標記取反例。所有歷史最終不再切換，故可沿途選定一條原模型中的實際歷史。

這解釋了何以限制總數三處會失去有限檢驗，而放寬到只限三個負箱又有單式標準。放寬後的普適性要求更強，$Q_3$ 本身也落在受測片段內。[strict](../../src/UniversalBoundaries.lean) 展示了具體差別，通用二叉框架連只用兩個負箱、共四處的三分叉要求都無法滿足。

## 三、單字母與整套理論

[UniversalityCheck](../../src/UniversalityCheck.lean) 構造固定框架 $T$。歷史是最終只剩空白的公式代碼序列，等價關係取相同長度的前綴。[TreeRank](../../src/TreeRank.lean) 給出到自然數的單射。$U_{\rm th}(F)$ 等價於有一個指定點保持的映射，由 $F$ 的初始分量映到 $T$，每個相關等價類的像恰好等於對應等價類。也等價於在該點保留和反映任意前提集的語義後承。這是同一形式語言內的結果。

[OneLetterBasis](../../src/OneLetterBasis.lean) 把可數個原子壓入一字母 $p$。原來時刻 $t$ 的標記用 $5t,5t+1$ 兩個相鄰真值記錄。原來編號 $i+1$ 的字母用時刻 $5((t+i)^2+t)+3$ 的孤立位置記錄。資料位不會形成新的相鄰真值。先在原來的 $t$ 選取等價類，再用 $X$ 沿已選歷史讀取未來位置。把選擇歷史的箱子也挪到資料位，會改變它所能看到的歷史。

檢驗需要整套公式共用一份賦值。令 $E_n$ 為可執行枚舉 test 的第 $n$ 項，有

$$
 U_{\rm th}(F)\iff \exists v\,\forall n\quad F,v\models E_n.
$$

每項只用一個字母，至多兩處，深度至多二。任意多條深度一的公式都不足以刻畫它，因為在主類外立刻把歷史分開，不會改變這些公式在根的真值，卻破壞整套理論的普適性。字母下界使用本語法沒有獨立真值常量的事實。這是可數檢驗族，未將任意無窮理論翻成一條有限公式。

[order_matters](../../src/UniversalBoundaries.lean) 在同一框架 $D$ 上驗證三件事。每個 $Q_k$ 都能分別滿足，每個有限的 $E_n$ 子集都能共同滿足，完整的 $E_n$ 族卻不能共同滿足。$D$ 的歷史可為零，也可取正整數，但最終避開任意指定的有限正整數集。它能處理有限種切換；若每個節點要求無窮多個帶標記孩子，就可逐層挑選編號越來越大的孩子。這條歷史仍在 $D$ 中，違反標記最終消失的條件。

### 重跑語法計數

前三項輸出依次給字母編號上界、箱子總數、深度、負箱數。最後兩項檢查可數枚舉的前四十項及五個時間地址。一般性結論使用上述全稱證明。

```lean
import UniversalBoundaries
open Foundations Foundations.BinaryTree
def stats (a : Recall.BForm) :=
  (BitSyntax.extent a,(scopes a).length,Encoding.depth a,ThreeSingle.negCount true a)
#eval [0,1,2,3,5,10].map fun n => stats (ThreeProbe.demand n)
#eval [0,1,2,3,4].map fun n => stats (NegativeBudget.check n)
#eval [ThreeProbe.fresh,FibExt.formula,ThreeSingle.probe,ArityFamily.test 2].map stats
#eval (List.range 40).all fun i =>
  let f := OneLetterBasis.test i
  BitSyntax.extent f == 1 && (scopes f).length ≤ 2 && Encoding.depth f ≤ 2
#eval [0,1,2,3,4].map fun t => OneLetterBasis.data t 0
```
