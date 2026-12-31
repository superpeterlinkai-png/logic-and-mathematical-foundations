# 四處、五處、六處與相鄰冪次之間的普適性

[框架與量詞](UniversalBoundaries.md) · [四處](../../src/HigherWide.lean) · [五處](../../src/HigherFive.lean) · [六處](../../src/SixFailure.lean) · [區間判準](../../src/HigherDouble.lean) · [內層正箱](../../src/HigherInner.lean)

在三處第一次失去的有限檢驗，到四處恢復，五處仍然成立，六處再度失去。七至十處都可以用兩個片段內的公式檢驗。理解這個次序，要區分**沿指定歷史必須分出多少個孩子**和**進入一個孩子以後還能實現哪些要求**。

沿用 [`Recall.dst`](../../src/Recall.lean) 的語義。$R_t$ 是歷史上的等價關係，$R_{t+1}\subseteq R_t$。$h$ 是指定歷史。初始分量為 $[h]_0$，主幹是各時刻的 $[h]_t$。即使兩條歷史始終同類，原子仍可在它們上面取不同值。$U_k$ 要求每個在某個這類框架上可滿足、至多有 $k$ 處歷史必然的公式，都能在指定點 $(0,h)$ 取真。每式可以另取賦值。$\Diamond=\neg\Box\neg$，每一處也算一次，$X,F,G$ 和強直至不計。

* $N_j$ 只限制負極性的 $\Box$ 至多 $j$ 處，正箱數不限。極性按展開後處在奇數還是偶數層否定下計。
* $I_p$ 只限制**嚴格位於另一個箱子內的正箱**至多 $p$ 處。外層正箱和全部負箱都不限。這裡的內層按語法位置判定，經過時間算子不會使箱子變成內層。
* $E_j$ 要求對每個 $t$，在 $[h]_t$ 中有 $j$ 條歷史，到 $t+1$ 分屬兩兩不同且都不含 $h$ 的等價類。這 $j$ 個類稱為出口。主幹的孩子另計，所以這裡共需至少 $j+1$ 個孩子。不同時刻的見證可以不同。見 [`Exits`](../../src/SevenExits.lean)。

| 總數上限 | 判準或障礙 | Lean 聲明 |
|---|---|---|
| $4$ | $I_1$，也等價於下述儲備公式可滿足且 $E_2$ | [`wide_iff`](../../src/HigherWide.lean)、[`criterion`](../../src/HigherFour.lean) |
| $5$ | $N_2\land E_3$ | [`five_criterion`](../../src/HigherFive.lean) |
| $6$ | 在至多四叉的框架上，仍無法從有限表全部可實現的真值向量辨認 | [`indistinguishable`、`no_adaptive`](../../src/SixFailure.lean) |
| $7$ | $I_2$ | [`inner_iff`](../../src/HigherInner.lean) |
| $8,9,10$ | 依次為 $N_4\land E_5$、$N_5\land E_6$、$N_6\land E_7$ | [`interval_criterion`](../../src/HigherCriterion.lean)、[`local_iff`](../../src/HigherDouble.lean) |

## 一、四處如何補足兩種要求

[`reserve` 與 `exits`](../../src/HigherMarks.lean) 分別為

$$
\begin{aligned}
R={}&G(\neg p\land\neg q)\ \land\\
 &\Box\bigl(FG\neg p\ \land\
 G[(p\to\Box p)\land\Diamond X(p\land XG\neg p)
 \land\Diamond(q\land XG(\neg p\land\neg q))]\bigr),\\
S={}&G[\Box\neg a\land\Diamond X(a\land\Box b)
                 \land\Diamond X(a\land\neg b)].
\end{aligned}
$$

$S$ 要求的兩條歷史到下一刻都有 $a$，因而離開主幹。其中一條所在的整個類都有 $b$，另一條沒有 $b$，故兩條歷史也必須分開。$R$ 則作用於整個初始分量。$p$ 在每個同類中同步，各條歷史最終不再有 $p$。每次都可以選一條下一刻有 $p$、再往後恆無 $p$ 的歷史，也可以在當下選一條有 $q$、以後兩字母皆假的歷史。$q$ 的用途是識別歷史本身，無須同類同步。

[`Higher.transfer`](../../src/HigherSyntax.lean) 從可數的[通用樹 $T$](../../src/UniversalityCheck.lean) 取一份滿足原式的賦值 $w$，構造由待測框架到 $T$ 的映射 $\pi$，再把原子拉回。若一個正箱 $\Box f$ 在 $\pi(x)$ 上為真，只要對每個與 $x$ 同類的 $y$，$\Box f$ 在 $\pi(y)$ 上也為真，就能由自反性和歸納假設傳遞 $f$。若負箱的 $\Box g$ 在 $\pi(x)$ 上為假，只需在 $x$ 的類內找到一條 $y$ 使 $g$ 在 $\pi(y)$ 上為假。這兩種傳遞條件允許把原先不同的類放在一起。

具體而言，從主幹在 $n$ 處離開時，保留 $T$ 中長度為 $n$ 的前綴，並在往後各時刻記錄那一個內層正箱的真值。這樣分組後，每次至多細分成兩類。$E_2$ 提供兩個出口，各自接收下一刻的一種真值。離開前保留的前綴使任意多個外層正箱都能在主幹上傳遞。離開後，原來同類的候選仍在同一組裡，因而每個負箱所需的反例都還在。見 [`grouped`](../../src/HigherBranches.lean) 和 [`both_colours`](../../src/HigherWide.lean)。

還須證明，同組中每一條需要的歷史確實有原像。用自然數給 $T$ 的歷史單射編號，在當前組內先選編號最小者。要實現指定歷史 $b$，只在現有選擇將與 $b$ 分開時，選帶 $p$ 標記的另一個孩子。每換一次，最小編號嚴格上升而且不超過 $b$ 的編號，故只換有限次。此後即使 $b$ 與別的歷史在每一刻都同組，仍可先取得不再有 $p$ 的延續，再在足夠晚的時刻安排末次 $q$。該時刻由 $b$ 的編號與當前時刻配對而成，能唯一指明 $b$。見 [`Lift.name`、`Lift.realize`、`Lift.exists_map`](../../src/HigherLift.lean)。

兩個測試各有四處，深度二，都只有一個內層正箱。於是 $I_1$ 足以給出兩個測試，而上面的構造由它們推出 $I_1$。另由[四處的極性分類](../../src/HigherFour.lean)，至多四處中超出 $I_1$ 的公式也全部可以轉移，故 $U_4\leftrightarrow I_1$。用分離的字母表合取 $R,S$，得到八處、深度二、四字母的單式檢驗。第五節把它減至四處。

## 二、五處多出的一個出口能承擔什麼

第一個測試取 [`NegativeBudget.check 2`](../../src/NegativeBudget.lean)。它刻畫 $N_2$，在每個主幹節點提供兩個不同的帶標記出口。各出口都有一條承接指定反例、此後不再帶標記的歷史。第二個測試 [`third`](../../src/HigherPorts.lean) 是

$$
C=G\bigl[
 \Diamond(G\Box p\land X\neg r)\ \land\
 \Diamond(G\Box r\land X\neg p)\ \land\
 \Diamond X(\neg p\land\neg r)\bigr].
$$

前兩個見證在當前時刻使主幹類內處處有 $p,r$。下一刻主幹仍是 $11$，三個見證則分別取 $10,01,00$。只憑原子值不同不能斷定已經分開。關鍵在前兩個見證各自要求所在的整個類有 $p$ 或有 $r$，這才排除了不同見證同類的可能。因此 $C$ 迫使 $E_3$。

第三個出口只有分離保證。若把任意反例分給它，仍可能要在它下面繼續回答兩個內層負箱。證明因此選定一個參數中不再有負箱的負出現。讓第三個出口只接收這個請求。要核對的還包括正箱量化到這個出口時，其參數傳下來的要求。

[`terminal`、`inherit`](../../src/HigherResidual.lean) 證明可作這樣的選取。從外向內檢查正箱。若它沒有正箱祖先，且其內還有負箱，可以把它本身從第三出口的正箱清單中刪去，保留下層正箱。它不會出現在所選請求的參數內，也不在任何別的正箱的參數內。若原有兩個正箱，刪掉一個後只需處理一種內層正箱。若一個也刪不掉，就沒有任何正箱再包含負箱，所選請求自身也不含下一層負箱。兩種情形都能在第三出口內完成轉移。見 [`selective_follow`](../../src/HigherSigned.lean)、[`assemble`](../../src/HigherTrio.lean) 和 [`three_requests`](../../src/HigherFive.lean)。

當負箱至多兩個，直接用 $N_2$。當負箱至少四個，內層正箱至多一個，$N_2$ 也保證四處所用的 $R$，再取兩個出口即可。這就覆蓋了五處的全部情形。兩個測試各有五處，深度二。改名字母後合取為十處、五字母，第五節另給出只用六處的單式。直接合取見 [`combine_five`](../../src/HigherFive.lean)。

## 三、六處為何再次無法有限辨認

在 $C$ 外加一個負箱，就可以把三個出口的要求放到一批不同的歷史上。令

$$
L_0=\neg p,\qquad L_{i+1}=p\land XL_i,\qquad
B=q\land XG\neg q\land C,\qquad
D_n=L_{n+1}\land((\Diamond B)\,\mathsf U\,\neg p).
$$

此處採通常中綴的強直至寫法。$D_n$ 有六處，四負兩正，深度三，用三個字母。它要求主歷史在 $0,\ldots,n$ 時刻都有 $p$，到 $n+1$ 沒有 $p$。此前每個時刻 $i$ 都須選一條仍與主歷史同類的見證，在 $i$ 有 $q$，此後不再有 $q$，並從 $i$ 起滿足 $C$。這些歷史必須彼此不同。

在每類至多分成四個孩子的框架上，$C$ 的三個出口只留下一個可以全類為 $11$ 的孩子。靠下一刻仍須有新見證，已選見證直到 $n$ 都不能離開主幹。在 $n+1$，主歷史失去 $p$，它們便一同離開，此後也始終同類。[`one_ray`](../../src/SixDemand.lean) 得到同一條分支上至少 $n+1$ 個不同歷史名。[`exact_bound`](../../src/SixModel.lean) 證明單個 $D_n$ 的這個界可以取到。

要由這個下界排除有限檢驗，還要有**一個固定的**四叉框架承接所有六處公式，同時每個離開日期的重數都有有限上界。[`QuadStore`](../../src/HigherStore.lean) 採用最終全零的四進制序列，按前 $t$ 位分同類。每條序列可有不同編號。從主幹在 $n$ 處離開的分支至多有 $1+4(n+1)$ 個編號。這給出普適框架的線性上界，沒有把單式下界當作整個片段的精確係數。

[`QuadStore.universal`](../../src/HigherUniversal.lean) 把至多三個負箱的情形交給 $N_3$，至多一個內層正箱的情形交給 $I_1$。餘下只有四負兩正，兩個正箱都在內層。至少有一個外層負箱，故每個節點至多要回答三個內層負請求。主幹每步增加四個位置容納外層請求。兩個正箱在下一刻至多有四種真值組合。

[`pack`、`divide`](../../src/HigherAllocation.lean) 的分配引理可用於任意 $k+1$ 色。每個孩子有 $N$ 個位置，總共要安置 $N$ 個舊候選和 $k$ 個新請求。同一孩子只能放同色候選。還沒有孩子滿位時，按顏色分配即可。若有一個已滿，而仍有候選待分配，必有整個孩子空着，否則已使用至少 $N+k$ 個位置。安排時還保證舊候選若不沿零邊保持原編號，就必須轉到嚴格更小的編號。這使每個候選都能落在一條最終全零的分支上，見 [`follow`](../../src/HigherTrack.lean)。

最後固定任意有限測試表 $P$。對照框架的每個可實現真值向量各取一份賦值。用[三處證明中的有限登記與切接](UniversalBoundaries.md)找出一早一晚兩個出口日期，把較早的支線移到較晚的 $n$ 處，保留所選賦值下的子式真值，卻使每條新支線的重數小於 $n+1$。反向的[覆蓋映射](../../src/SixCover.lean)確保不增加原來沒有的真值向量。所得框架無法實現 $D_n$。此處是先選 $P$，再依 $P$ 改造框架，並未截斷公式可以觀察的時間。即使策略按前次答案挑選下一張表，只要它能在普適框架上經有限步確認普適，把這次查詢合併便會遇到同一反例。詳見 [`comparison`、`profile_gap`、`no_adaptive`](../../src/SixFailure.lean)。

## 四、區間內的統一構造

取 $p\ge1$，$D=2^p$，$D\le j<2D$，$k=j+p+1$。[`interval_criterion`](../../src/HigherCriterion.lean) 和 [`local_iff`](../../src/HigherDouble.lean) 給出

$$
U_k\quad\Longleftrightarrow\quad
E_j\ \land\
\begin{cases}
A_p & j=D,\\
N_{j-1} & D<j<2D .
\end{cases}
$$

$A_p$ 要求能承接每個可滿足的 $a\land\Box b$，其中 $a,b$ 內正箱總數至多 $p$，展示出來的這一個 $\Box$ 不計入。$a,b$ 的負箱總數不限。見 [`Power.Anchored`](../../src/PowerTest.lean)。

### 第一項檢驗如何支撐後續要求

用 $p$ 個字母表示二進制標籤 $T_0,\ldots,T_{D-1}$，並令 $B_p=\bigwedge_{i<p}(a_i\to\Box a_i)$。用額外一個字母 $c$ 記錄脈衝。[`Power.check p`](../../src/PowerReserve.lean) 把四處中的 $p$ 標記推廣為 $D-1$ 個非零標籤，要求每類同步標籤、每條歷史終將維持零標籤、每個非零標籤都能在下一刻取得且隨即永歸零，並保留一次性的脈衝見證。其總數為 $D+p+1$。去掉脈衝要求便足以實現 $N_{D-1}$ 的檢驗。反過來，該式只有 $D$ 個負箱，所以 $j>D$ 時 $N_{j-1}$ 已經包含它。此時改用 [`LogCheck.probe (j-1) (p+1)`](../../src/LogCheck.lean)，以 $p+1$ 位編碼 $j-1$ 個非零標籤，總數恰為 $j+p+1$。

### 第二項檢驗如何迫使足夠多的出口

令 $r=j-D$。取同一套 $p$ 位標籤的記號，$c$ 在這一項中用來區分出口。定義

$$
\begin{aligned}
H_0&=\Box(\neg c\land G B_p),\\
H_{i+1}&=\Diamond(XT_{i+1}\land G H_i),\\
J_{p,r}&=G\left(T_0\land H_r\land
 \bigwedge_{i<D}\Diamond X(c\land T_i)\right).
\end{aligned}
$$

[`guard_of_chain`、`chain_asks`、`extra_exits`](../../src/SevenLower.lean) 的關鍵是 $G$ 包括當下。由 $H_{i+1}$ 的見證，在當下同一類中還能要求 $H_i$，在下一刻該見證所在的類中也仍能要求 $H_i$。逐層走到 $H_0$，就知主幹類內沒有 $c$，且從現在起各後裔類中所有標籤位都同步。末項給出 $D$ 個有 $c$ 的不同孩子。嵌套的 $r$ 次請求再給出 $r$ 個整類無 $c$、標籤分別為 $1,\ldots,r$ 的孩子，主幹則保持零標籤。$r<D$ 保證這些標籤彼此不同且都非零。總共 $D+r$ 個負箱，$p+1$ 個正箱，正好 $k$ 處。

### 兩個條件為何足夠

[`sufficient`](../../src/HigherInterval.lean) 先按負箱數和內層正箱數分情形。

1. 至多 $j-1$ 個負箱時直接用 $N_{j-1}$。
2. 至多 $p$ 個內層正箱時，下一刻至多有 $D$ 種真值組合。取 $D$ 個不同出口，將四處的兩種真值分組推廣到 $D$ 種。引理 [`many`](../../src/HigherMany.lean) 此時完全不限制負箱數。
3. 餘下至少 $j$ 負、至少 $p+1$ 內正，總數上限迫使恰好 $j$ 負和 $p+1$ 正，且沒有外層正箱。於是內層負箱至多 $j-1$ 個。由 $N_{j-1}$ 取得的 [帶標記出口](../../src/HigherSlots.lean) 都能承接它們。另取一個出口，只接收選定的末端負請求。[`trim_budget`](../../src/HigherInterval.lean) 把五處的刪減論證推廣到此處。該出口要保留的正箱至多 $p$ 個，或已沒有後續負請求。前者使用真值分組，後者沿指定候選保留正箱即可。

在 $j=D$ 時，兩個測試本身各有至多 $p$ 個內層正箱。因此第二步已給出一個獨立的等價式。連同 $p=0$ 的[兩處結果](../../src/FibUniversal.lean)，對所有 $p\ge0$ 成立

$$
I_p \quad\Longleftrightarrow\quad U_{2^p+p+1}.
$$

[`inner_iff`、`inner_frontier`、`inner_ceiling`](../../src/HigherInner.lean) 配合[總數階層嚴格性](../../src/StrictHierarchy.lean) 證出兩個方向各自的精確門檻。就全部記憶框架而言，$U_k$ 蘊涵 $I_p$ 恰在 $k\ge2^p+p+1$，$I_p$ 蘊涵 $U_k$ 恰在 $k\le2^p+p+1$。

## 五、只用一個檢驗公式的精確開銷

[`two_cost`、`two_pass`](../../src/HigherDouble.lean) 證明區間內可用兩個各恰有 $k$ 處、至多 $p+1$ 字母的可滿足公式。兩式分別賦值。要把任意有限表合成一條公式，可以把各項改用互不重疊的字母表再取合取。[`single_iff`](../../src/HigherCombine.lean) 證明這樣保留了原表逐式可滿足的語義。上述兩項直接合取有 $2k$ 處。重新安排標籤的用途，可以取得下列精確值。

| 區間位置 | 一條檢驗公式至少需要的箱子數 | 達到下界的公式 |
|---|---|---|
| $j=D$ | $k$ | [`pulseTest`](../../src/HigherCompact.lean) |
| $D<j<2D$ | $k+1$ | [`labelTest`](../../src/HigherCompactRest.lean) |

兩式都只需深度二，至多 $p+1$ 個字母。以四、五處為例，單式的最低開銷分別為四、六處。若每項開銷限定在原片段內，五處必須至少用兩項。

**區間起點。** 記 $W_{n,m}$ 為 [`LogCheck.asks n m`](../../src/LogCheck.lean)，即對每個 $i=1,\ldots,m$ 要求 $\Diamond X(T_i\land XG T_0)$。取 $n=p$ 位標籤，再用字母 $c$。單式為

$$
G\left(T_0\land\Box\left[
 \neg c\land FG T_0\land
 G\left(B_p\land W_{p,D-1}\land
 \Diamond X(T_0\land c\land XG(T_0\land\neg c))\right)
\right]\right).
$$

它在通用樹上可滿足，且恰有 $D+p+1$ 處，所以 $U_k$ 蘊涵它在待測框架可滿足。反過來，$D-1$ 個非零標籤給出不同出口。零標籤見證在下一刻有 $c$，主幹類則無 $c$，所以這又是一個出口。對 $A_p$ 所用的檢驗，保留低 $p$ 位，把脈衝賦值改為 $c'(t,x)=c(t+1,x)$。剛才的零標籤見證就有當下的脈衝，以及從下一刻起標籤為零、再無脈衝的延續。見 [`shift`、`pulse_iff`](../../src/HigherCompact.lean)。

**越過起點。** 現在用 $n=p+1$ 位標籤。$j<2^n$，所以可以寫出

$$
\left(G T_0\land\Box\left[FG T_0\land G(B_n\land W_{n,j-1})\right]\right)
 \land G\Diamond X T_j.
$$

前半式就是 $N_{j-1}$ 的檢驗。新增的要求與前面的標籤合起來給出 $E_j$。反方向須從 $N_{j-1}$ 的賦值出發，對主幹每個日期先各選一條前 $j-1$ 種請求的見證。$E_j$ 保證還有一個不同的出口，只在該出口剛分出的一刻把整類改標為 $j$。每條歷史至多改一次。先前選中的見證已從另一個出口離開，以後不會進入新的改標類。早已離開主幹的類所用的見證也不受影響。這正是 [`protected_mark`、`paint_spare`、`label_iff`](../../src/HigherCompactRest.lean) 所做的檢查。

**同一公式要同時通過兩個下界。** 若單式 $a$ 能辨認 $U_k$，它在通用樹上必須可滿足。考慮以下兩個框架。

1. [`PyramidStore`](../../src/PyramidColors.lean) 取每類至多 $j$ 個孩子，能承接所有負箱至多 $j-1$ 處的可滿足公式，但主幹不能有 $j$ 個出口。因此 $a$ 至少有 $j$ 個負箱。
2. [`LogCheck.F (j-1)`](../../src/LogDefect.lean) 在通用樹旁加一個分支，在其中連續兩次限制為 $j-1$ 叉。它[不能承接 $N_{j-1}$](../../src/LogFrontier.lean)。令 $d$ 是 $a$ 中嚴格位於另一個**正箱**下的正箱數。若 $2^d\le j-1$，按這 $d$ 個真值分組足以在這兩層上轉移 $a$，見 [`few_positive`、`on_left`](../../src/LogMenus.lean)。所以 $2^d\ge j$。由 $j\ge2$ 得 $d\ge1$，還須加上至少一個沒有正箱祖先的正箱。總正箱數在 $j=D$ 時至少 $p+1$，在 $j>D$ 時至少 $p+2$。

兩個下界相加，恰好等於上表所列的用量。由 $d\ge1$ 也知道單式深度至少為二。這裡 $d$ 和 $I_p$ 用的計數不同，後者允許包含它的箱子為負。見 [`negative`、`positive`、`lower`、`optimal`](../../src/HigherOptimal.lean)。

## 六、適用範圍

區間為 $2^p+p+1\le k\le2^{p+1}+p$。在上端再加一處，第四節的舊標籤不足以把新增出口與主幹分開，換用 $p+1$ 位時又少一處才有下一級的脈衝檢驗。單靠這項計數不能推出有限檢驗不可能。三處與六處的否定結果分別要用二叉與四叉框架的重數論證。一般邊界 $2^p+p$（$p\ge1$）的下界與全域分類見[總表](HistorySpectrum.md)及[`Spectrum.classification`](../../src/HistorySpectrum.lean)。

以上結論限於根處逐式可滿足性，允許不同歷史永久同類。改為要求任意理論共用一份賦值，或要求不同歷史終將分離，必須另行處理相應量詞和框架假設。
