# 固定框架、單字母與保守擴張的文獻核查

檢索日為 2026 年 12 月 30 日。對照 [本次定理](UniversalBoundaries.md)、[保守擴張](Conservation.md) 和 [S5 的遞推反例](S5Degree.md)。完整 DTDS 的計算複雜度另見[前次核查](PriorArtAudit.md)。本次優先核對的是同一個帶指定點的框架能承載哪些公式或理論。新結果中的三處指歷史必然出現次數，並未重新指定完整 DTDS 的複雜度。

補充核查見[一般門檻定理](HistorySpectrum.md)與[AAAI-17 的表規則、定理及先例](S5Review.md)。下列引用數與資料庫統計保留本頁原檢索批次的口徑。

## 如何比對

比較時依次核對時間與歷史語義、是否預先固定框架、量化哪種賦值、是否要求多條公式共享同一賦值，以及計數的是字母、出現次數、極性還是嵌套深度。以下「未查到」均限於列明的檢索及讀到的材料。

| 候選貢獻 | 最需要排除的已有結果 | 此次判斷 |
|---|---|---|
| 0–2 處可有限檢驗，3 處首次失效，連自適應的聯合真值檢驗也失效 | 框架可定義性、單框架完全性、分叉層級 | 優先作為獨立主定理。未查到相同觀察模型下的分界 |
| 單字母三處族的精確支線重數 $n+1$，通用二叉模型的重數線性上下界 | 樹模型分支度、嵌套深度層級 | 這裡在同一條永不分離的路徑上數不同歷史名。[精確構造](TightExact.md) 已證通用二叉模型可在所有出口同時達到下界 |
| 負極性上限 $k$ 的單式判準 | 存在子式數給出的樹模型界 | 固定框架上的充要性值得單列。$2k+1$ 是原構造用量，[尖銳門檻](../../src/LogFrontier.lean) 已降至 $k+\lfloor\log_2 k\rfloor+2$（$k\ge1$） |
| 任意理論的單字母可枚舉共同檢驗，每式兩處、深度二，同時達下界 | 已知時間編碼、單變元歸約、通用樹 | 單變元編碼本身先例充分。候選貢獻在於保留原框架和選取時刻，並證出出現數與深度下界 |
| 舊語言投影與逐模型擴張的聯合檢查 | S5 一致插值、保守擴張及命題遺忘 | 應視為已有方法在具體歷史語義上的延伸。可檢驗的部分包括任意舊查詢、反模型最小性及越界誤判 |
| S5 費用上界 | 原論文、後續引用、其他模型縮減方法 | 原文命題有可獨立重演的反例。未查到相同反例族、修正遞推及三參數充要界的更早報告 |

## 語義與固定框架

* Rong 與 Ding，[A discrete-time temporal deontic STIT logic based on interpreted systems](https://arxiv.org/pdf/2510.22175v3)，定義 1、3–4 與 §4.4。核對離散時間、歷史關係及可判定性工作。本次取純歷史語言，不用行動與義務。Ciuni 與 Lorini，[Comparing semantics for temporal STIT logic](https://doi.org/10.2143/lea.243.0.3285131) 也說明比較時需要先固定語義。特別要說明本庫允許兩個永遠同類的歷史有不同原子值。
* [Halpern、van der Meyden 與 Vardi](https://www.cs.cornell.edu/home/halpern/papers/hmv.pdf) 及 [Ajspur 與 Goranko](https://doi.org/10.1007/978-3-642-36039-8_8) 提供同步、完美記憶及表方法的近鄰工作。[McCabe-Dansted 與 Reynolds](https://doi.org/10.1016/j.jal.2016.12.003) 的 bundled CTL* 工作關係到哪些路徑列入模型。這些是建模與方法的先例。
* [Zolin，Local Goldblatt–Thomason Theorem](https://www.cs.man.ac.uk/~ezolin/pub/zolin_2015_IGPL.pdf) 研究指定點的可定義性。[Zeng，Goldblatt–Thomason Theorems for Finite-Variable Modal Languages](https://arxiv.org/abs/2612.35917) 的預印本摘要明確區分單式與理論、限制變元數，並觸及分叉與簇的大小。此處只核到摘要。傳統有效性要求對所有賦值為真。本次下界容許讀取任意有限式表的整個可實現真值向量集合，包含多個公式共用賦值的資訊。[Existential definability of modal frame classes](https://ceur-ws.org/Vol-954/paper11.pdf) 中對點取存在量詞的用法也應另辨。
* [Balbiani 與 Fernández-Duque](https://www.aiml.net/volumes/volume11/Balbiani-FernandezDuque.pdf#page=7) §5 的通用覆蓋、[Bezhanishvili、Gabelaia 與 Lucero-Bryan](https://doi.org/10.1017/jsl.2014.59) 的 S4 通用前綴樹，以及 [Goldblatt 與 Hodkinson](https://www.doc.ic.ac.uk/~imh/papers/RGIH_spatial.pdf#page=69) §9 的固定空間強完全性，都是重要先例。本庫要求一個保持指定點的映射，逐時把整個同類映滿，並有單字母共同檢驗的資源限制。普適結構、有界態射與有限及無窮滿足的區別各自已有歷史。
* [樹模型分支界](https://www.cs.rice.edu/~vardi/papers/smolka06.pdf#page=11) 用存在子式計算充分的分支數。[Branching-Depth Hierarchies](https://www.brics.dk/NS/00/2/BRICS-NS-00-2.pdf#page=28) 研究嵌套層級。這兩類結果都啟發本次的極性計數，但總出現三處與最大嵌套二在這裡可以同時發生。固定某一出口後，要保留多少條始終同類的歷史，還須另行計算。

## 單變元與共同可滿足性

* Demri 與 Schnoebelen，[The Complexity of Propositional Linear Temporal Logics in Simple Cases](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DS-ICOMP2001.pdf#page=9)，命題 3.4，給出單變元時間編碼先例。Rybakov 與 Shkatov 的 [CTL* 單變元歸約](https://arxiv.org/pdf/1810.09142#page=9)，引理 3.4、定理 3.5，以附加標記子模型編碼，另見[期刊版本](https://www.sciencedirect.com/science/article/pii/S0304397522002845)。
* 本庫只需壓縮一套特定的可數檢驗理論，每條測試的取值地址都可從編號算出。先在舊時刻作歷史量化，選好歷史才向前讀資料。舊時刻同類的歷史到資料位時可能已經分開。若連量化點也移動，原有判斷可能失真。這項結果沒有給出把任意輸入壓成一個單式的歸約。
* 時間邏輯的[非緊緻性例子](https://arxiv.org/pdf/2105.12498#page=6) 提醒我們檢查共同賦值。本庫的反例框架可以逐式承載所有可滿足公式，還能共同承載檢驗族的每個有限部分，卻不能共同承載全族。

## 保守擴張及 S5

* [Conservative extensions in modal logic](https://www.dcs.bbk.ac.uk/~michael/cons-full.pdf) 對局部後承、一致插值與保守性已有系統研究。另對照 [Uniform Interpolation in Distributed Knowledge Modal Logics](https://arxiv.org/pdf/2603.28036)、[Feng 等，IJCAI-26](https://ijcai.org/proceedings/2026/427) 的 CTL 片段及 [Olkhovikov](https://arxiv.org/abs/1804.08306) 的 STIT 限制插值。本庫的投影只需把有限多個字母與時間欄位視為 S5 觀察。真正要驗證的是該投影能搭配片段外的舊前提與查詢，哪些圖景有逐模型擴張，以及下一步歷史量化為何會破壞單看初始類的算法。
* [Achilleos、Lampis 與 Mitsou](https://www.csc.kth.se/~mlampis/papers/modal.pdf#page=7) §3 以 diamond dimension 研究 K。[Caridroit 等，AAAI-17](https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=2) 的 S5 遞推及指定大小的 SAT 翻譯是本次反例直接針對的命題。對照[作者稿](https://www.cril.univ-artois.fr/~lagniez/papers/CaridroitLBLM17.pdf#page=2)相同位置。核看 [IJCAI-19 的圖著色方法](https://ijcai.org/proceedings/2019/0153.pdf)、[2021 年 ASP 方案](https://arxiv.org/pdf/2108.04194)，並查閱[後續惰性建立世界的書目與摘要](https://pure.hud.ac.uk/en/publications/modal-logic-s5-in-answer-set-programming-with-lazy-creation-of-wo/)。正規化可改變度數，這些方法須依各自的輸入限制判斷。另以作者名搭配 diamond degree、upper bound、counterexample、erratum、disjunction 等詞追查，沒有找到直接勘誤。這個判斷不能排除未索引的勘誤、學位論文或不同名稱的等價結果。

## 可復核範圍

[查詢與每批命中數](../../results/history-search.tsv) 保存 20 組查詢。在 OpenAlex 用 search，在 Crossref 用 query.title，各取前 30 條，合計 1,199 條原始記錄。將標題轉小寫，只保留 a–z 及數字，略去空鍵，共 902 個不同標題鍵。這是篩查規模，可能合併同名文獻或保留版本重複。另從 OpenAlex 沿四篇文獻查到 [39 條引用記錄](../../results/history-citations.tsv)（保留元資料中的重複標題及合集），分別為 Caridroit 等 32、Ajspur 與 Goranko 3、Zolin 2、McCabe-Dansted 與 Reynolds 2。DTDS 預印本的 DOI 在相同查法下未取得引用列。

另查 arXiv、出版商、作者稿、公開網頁及 GitHub 倉庫。GitHub 的 Lean、modal logic、temporal logic、epistemic logic、branching time、STIT 等語詞組合屬倉庫層檢索。閱讀了 [Counting-CTL* 的相鄰項目](https://github.com/zianyan233/tocl-graded-path-threshold-spectrum) 的說明，該項目研究測試樹上的公式大小。私有庫、未被索引的程式碼與未公開稿件無法據此排除。Elicit 受方案限制，Semantic Scholar 接口限流，DBLP 接口出現人機檢查，未作為完整命中集計入。未使用需登入的訂閱庫。重點原文按所列定義、定理或段落核對，其餘使用摘要或書目篩查，未逐篇閱讀全部命中。
