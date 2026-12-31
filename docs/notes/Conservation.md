# 新增定義、保守擴張與區分式

[研究主頁](UniversalBoundaries.md) · [投影證明](../../src/ConservativeHistoryProjection.lean) · [檢查程式](../../src/ConservativeHistoryAudit.lean) · [固定模型檢查](../../src/ConservativeHistorySynthesis.lean) · [顯式定義](../../src/ConservativeHistoryDefinition.lean)

令 $A$ 是舊命題字母集，$P$ 是只用 $A$ 的前提，$Q$ 可以引入新字母。沿用原子允許依歷史取值的純歷史語言。兩項檢查分別有明確的量詞。

1. **後承保守。** 每個只用 $A$ 的公式 $\varphi$ 都滿足 $P\cup Q\models\varphi$ 當且僅當 $P\models\varphi$。因為保留了全部舊前提，實際需檢驗的是有沒有多出舊語言可說的結論。
2. **模型保守。** 對每個滿足 $P$ 的指定點模型，保留歷史、逐時關係、指定點和全部舊字母在所有歷史及時間的讀值，只補新字母的值，就能使 $P\cup Q$ 成立。

第二項成立時第一項也成立。反向可能失敗。兩者都預設已經選好哪些字母在轉換前後應被認作同一概念。檢查無法替代該選擇的文本根據。

## 一個會改變舊語言結論的箱子

以 $p$ 為舊字母，$q$ 為新字母。先比較以下兩個擴張。

$$
F=(p\leftrightarrow q)\land\neg\Box q,\qquad
F'=\Box(p\leftrightarrow q)\land\neg\Box q.
$$

| 舊前提 | 新條件 | 後承保守 | 模型保守 |
|---|---|---|---|
| $\top$ | $F$ | 是 | 否 |
| $\top$ | $F'$ | 否 | 否 |
| $\neg\Box p$ | $F'$ | 是 | 是 |
| $\top$ | $\Box(Xp\leftrightarrow q)$ | 是 | 是 |

第一行只在當前歷史要求同值。若只有一條歷史且 $p$ 為真，當前的 $q$ 必須為真，無法再找到讓 $q$ 為假的同類歷史。若容許複製原歷史，保留舊字母的所有值並在副本給 $q$ 假值，就能保留舊語言的全部觀察。這說明為何模型保守性和後承保守性可以分開。

第二行多出一個箱子。所有同類歷史都要求 $p,q$ 同值，而其中至少一條歷史使 $q$ 為假，故原本不能由空前提推出的 $\neg\Box p$ 現在成立。第三行將這個條件列回舊前提，便能直接讓 $q$ 讀取 $p$。第四行允許當前的 $q$ 按同一條歷史下一步的 $p$ 定義。這是語義存在性，沒有額外要求即時取得未來資訊。

## 可執行判準及邊界

**新舊字母混用。** [Window.within](../../src/ConservativeHistoryCheck.lean) 允許否定、合取、有限次下一步與時間零的任意嵌套歷史必然。可以寫 $\Box Xp$，不接收 $X\Box p$，也不接收直到。檢查看的是展開後的語法。

* [eliminate](../../src/ConservativeHistoryProjection.lean) 把片段內的新條件 $f$ 投影成舊式。取 $f$ 所讀的舊字母與時間位置，記錄指定歷史的值列及初始類內所有可能值列的集合。排除無法與 $f$ 共存的圖景。若兩模型的這些舊值列匹配，就以匹配的歷史對組成新模型。舊側的逐時關係可以保留，因為新式只在時間零選取同類。投影後對任意舊前提集、任意舊語言結論都保持後承，包括用直到或 $X\Box$ 的舊結論。
* [audit](../../src/ConservativeHistoryAudit.lean) 對一條舊前提和一條片段內的新條件列出區分式。舊前提可用一般純歷史語言。檢查要求一個已知的舊字母作恆真式錨點。返回 some [] 表示保守，非空清單中的每一項都能由擴張推出而不能由原前提推出。清單沒有最短公式的保證。
* [analyze](../../src/ConservativeHistorySynthesis.lean) 接收同屬片段的舊前提和新條件，輸出兩個布爾值。模型檢查要求每個舊圖景都能找到給每個舊值列一份一致新值的函數表。必要性可用每種舊列只有一條歷史的模型檢驗，充分性由將新值拉回各條有相同舊列的歷史得到。[analyze_iff](../../src/ConservativeHistorySynthesis.lean) 和 [model_iff](../../src/ConservativeHistoryModel.lean) 證明算法與語義等價。表的枚舉適合小詞表，舊列及列集合的數量隨輸入快速增長。
* 兩個入口的 none 都表示超出相應的輸入條件。不得把它記成檢查失敗或不保守。若只需判斷單式可滿足性，[sat_iff](../../src/ConservativeHistoryCheck.lean) 另有一般表法作為片段外的後備程式。

**反模型大小。** 對模型保守性檢查中的每個失敗圖景，[Tables.obstruction](../../src/ConservativeHistoryCountermodel.lean) 構造一個不可擴張的舊模型。讓每個舊值列只出現一次，所有歷史在每一時刻都同類。若保留了 $N$ 個舊字母與時間的配對，至多需要 $2^N$ 條歷史。任何具有同一圖景的模型，其初始類都容得下此反模型的全部歷史，並可一一對應到相同舊列，保留指定點。最小性只相對於所選圖景。

**一個可證的越界誤判。** 取舊前提 $Xp$，擴張為 $\Box X(p\leftrightarrow q)\land X\Box q$。在記憶條件下，擴張推出 $X\Box p$，舊前提推不出。若只看初始類的值列，把所有歷史在下一步分開也不會改變圖景，但這會讓擴張易於實現。[Examples.boundary](../../src/ConservativeHistoryBoundary.lean) 證明，直接套用無範圍檢查的投影會誤報保守，正式入口則給出 none。這也指出一般化時必須記錄哪些歷史在下一步仍然同類。

**顯式定義。** 若每個新原子 $q_i$ 都有全局規則 $\Box G(q_i\leftrightarrow D_i)$，且所有 $D_i$ 只用舊詞彙，則定義及附加條件可含一般的時間和歷史算子。兩種保守性都等價於舊前提能推出逐項代換後的所有附加條件。[Definition.criterion](../../src/ConservativeHistoryDefinition.lean) 允許無窮前提與附加條件；有限輸入的 failed 列出失敗公式。此處要求明確定義的作用域，根處單獨一次 $q_i\leftrightarrow D_i$ 無法保證它在未來或別的歷史可代換。

**完全分離的詞彙。** [disjoint_iff](../../src/ConservativeHistory.lean) 證明，在舊前提可滿足、至少有一個舊字母時，純新詞彙理論對舊理論後承保守當且僅當它本身可滿足。直積兩個模型可保留兩側的舊有判斷。[frame_iff](../../src/ConservativeHistory.lean) 要求模型保守時，則每個原本能承載舊理論的框架也要承載新條件。若舊理論有單歷史模型，檢查可約到單歷史語義。

## 回歸樣例

第 5 項故意越界。第 6 項為前三行的區分式數。第 7 項依次檢查指定值與初始類取值集為 $(0,\{0\})$、$(0,\{0,1\})$、$(1,\{1\})$、$(1,\{0,1\})$ 的情形。只有第三個圖景不能為 $F$ 找到一致新值。末項讀出第三行所允許的一份 $q=p$ 表。

```lean
import ConservativeHistorySynthesis
open Foundations Foundations.Recall.BForm Foundations.Blocks Foundations.ConservativeHistory
def p := atom 0
def q := atom 1
def sameValue (a b : Recall.BForm) := conj (implies a b) (implies b a)
def here := conj (sameValue p q) (neg (box q))
def throughout := conj (box (sameValue p q)) (neg (box q))
#eval analyze 0 old truth here
#eval analyze 0 old truth throughout
#eval analyze 0 old (neg (box p)) throughout
#eval analyze 0 old truth (box (sameValue (next p) q))
#eval analyze 0 old truth (next (box q))
#eval [(audit 0 old truth here).map List.length, (audit 0 old truth throughout).map List.length,
       (audit 0 old (neg (box p)) throughout).map List.length]
#eval (Tables.examples 0 old truth here).map fun row => row.2.2.isSome
#eval ((Tables.examples 0 old (neg (box p)) throughout).get? 1).bind fun row => row.2.2
```
