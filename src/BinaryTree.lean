import OneLetter

/-! The one-letter challenge on the fixed full binary tree. -/
set_option autoImplicit false
namespace Foundations.BinaryTree
open Recall Recall.BForm TraceGame Blocks Encoding OneLetter TurnOrder.Challenge
variable {k m r : Nat} {I : Type}

/-- Every infinite binary sequence is a path. A node at level n is its first n bits. -/
abbrev Path := Nat → Bool
abbrev Node (n : Nat) := Fin n → Bool
abbrev Label := (n : Nat) → Node n → Prop

def node (n : Nat) (h : Path) : Node n := fun i => h i.val
def through : Slice Path := fun n h g => ∀ i, i < n → h i = g i
def value (l : Label) : Val Path := fun _ n h => l n (node n h)
def Sat (f : BForm) := ∃ l : Label, ∀ h : Path, dst through (value l) f 0 h

theorem same_node (n : Nat) (h g : Path) : through n h g ↔ node n h = node n g :=
  ⟨fun a => funext fun i => a i.val i.isLt, fun a i b => congrFun a ⟨i,b⟩⟩

theorem prefix_mem : Memory through :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun e i b => (e i b).symm,
    fun e u i b => (e i b).trans (u i b)⟩,
    fun _ _ _ e i b => e i (Nat.lt_succ_of_lt b)⟩

def pad {n : Nat} (x : Node n) : Path := fun i => if b : i < n then x ⟨i,b⟩ else false

theorem extend_node {n : Nat} (x : Node n) : node n (pad x) = x := by
  funext i
  exact dif_pos i.isLt

def chooseAt (h : Path) (n : Nat) (b : Bool) : Path := fun i => if i=n then b else h i

theorem choose_path (h : Path) (n : Nat) (b : Bool) :
    through n h (chooseAt h n b) ∧ chooseAt h n b n=b :=
  ⟨fun _ lt => (if_neg (Nat.ne_of_lt lt)).symm, if_pos rfl⟩

/-- Every next node occurs and is determined exactly by the next Boolean choice. -/
theorem children (n : Nat) (h : Path) :
    (∀ b : Bool, ∃ g, through n h g ∧ g n=b) ∧
    ∀ g u, through n h g → through n h u → (node (n+1) g=node (n+1) u ↔ g n=u n) := by
  refine ⟨fun b => ⟨_,choose_path h n b⟩,?_⟩
  intro g u a c
  rw [←same_node]
  refine ⟨fun e => e n (Nat.lt_succ_self _),?_⟩
  intro e i lt
  by_cases z : i=n
  · exact z ▸ e
  · exact (a i (by omega)).symm.trans (c i (by omega))

theorem to_dtds [DecidableEq I] [Tableau.Enum I] (i : I) {f : BForm} (a : Sat f) :
    Tableau.Sat (embed I f) := by
  obtain ⟨l,e⟩ := a
  rw [Tableau.initial_iff i]
  let M : Tableau.Model I Path := ⟨through,extend I prefix_mem,value l⟩
  exact ⟨Path,M,fun _ => false,(embed_iff ..).mpr (e _)⟩

/-- BitHistory.bit ignores time zero. The edge entering level 12t carries bit t for t>0. -/
def sample (h : Path) : BitHistory.Bits := fun t => h (12*t-1) = true
def source (σ : Stream k → Stream m) : Val Path :=
  fun i t h => BitHistory.value σ i t (sample h)

def Causal (σ : Stream k → Stream m) :=
  ∀ y z i, Agree y z i → ∀ j, σ y i j ↔ σ z i j

theorem same_sample {n t : Nat} {h g : Path} (e : through n h g) (le : 12*t ≤ n) :
    BitHistory.rel t (sample h) (sample g) := by
  intro u b
  unfold BitHistory.bit sample
  by_cases p : 0 < u
  · rw [e (12*u-1) (by omega)]
  · simp only [p,false_and]

theorem source_local {σ : Stream k → Stream m} (c : Causal σ)
    {t : Nat} {h g : Path} (e : BitHistory.rel t (sample h) (sample g)) (i : Nat) :
    source σ i t h ↔ source σ i t g := by
  match i with
  | 0 => exact e t (Nat.le_refl _)
  | 1 => exact Iff.rfl
  | i+2 => exact BitHistory.same_reply σ c e i

theorem spread_local {σ : Stream k → Stream m} (c : Causal σ) {n : Nat}
    {h g : Path} (e : through n h g) :
    spreadV (source σ) 0 n h ↔ spreadV (source σ) 0 n g := by
  have b := same_sample (t:=n/12) e (by omega)
  simp only [spreadV,source_local c b]

def label (σ : Stream k → Stream m) : Label :=
  fun n x => spreadV (source σ) 0 n (pad x)

theorem label_eq {σ : Stream k → Stream m} (c : Causal σ) :
    value (label σ) = spreadV (source σ) := by
  funext i n h
  exact propext (spread_local c ((same_node n (pad (node n h)) h).mpr (extend_node _)))

theorem split (σ : Stream k → Stream m) (h : Path) (t : Nat) (b : Prop) :
    ∃ g, takeR through t h g ∧ (source σ 0 (t+1) g ↔ b) := by
  letI : Decidable b := Classical.propDecidable b
  let n := 12*(t+1)-1
  have p := choose_path h n (decide b)
  refine ⟨chooseAt h n (decide b),fun i hi => p.1 i ?_,?_⟩
  · change i < t*12 at hi
    change i < 12*(t+1)-1
    omega
  · change (0 < t+1 ∧ chooseAt h n (decide b) n=true) ↔ b
    simp only [p.2,decide_eq_true_eq,Nat.zero_lt_succ,true_and]

theorem sampled_tree {f : Finite k m} {σ : Stream k → Stream m} (c : Causal σ)
    (no : ∀ y last, ¬read y (σ y) last f 0) (root : Path) :
    Tree f (takeR through) (source σ) root := by
  have localBit (t : Nat) (h g : Path) (e : takeR through t h g) (i : Nat) :
      source σ i t h ↔ source σ i t g :=
    source_local c (same_sample (n:=t*12) e (by omega)) i
  refine ⟨OneLetter.memory prefix_mem,fun _ _ a => Nat.lt_irrefl 0 a.1,fun _ _ _ => Iff.rfl,
    fun h _ t g e => localBit t h g e 0,fun h _ t g e j => localBit t h g e (j.val+2),
    fun h _ t b => split σ h t b,?_⟩
  intro g _ last _
  change ¬read (BitHistory.input k (sample g))
    (replies k m (BitHistory.value σ) (sample g)) last f 0
  rw [BitHistory.all_replies]
  exact no _ _

theorem marked (σ : Stream k → Stream m) (h : Path) :
    dst through (spreadV (source σ)) rule 0 h := by
  rw [cycle]
  intro t
  simp only [tick,dst,spreadV,start]
  constructor
  · intro e
    exact ⟨t/12,by omega⟩
  · rintro ⟨i,e⟩
    exact ⟨.inl (by omega),.inl (by omega)⟩

theorem from_strategy {f : Finite k m} (b : BitSyntax.extent (encode f) ≤ 4)
    (win : Avoid f) : Sat (closed (encode f)) := by
  obtain ⟨σ,c,no⟩ := win
  refine ⟨label σ,?_⟩
  rw [label_eq (σ:=σ) c]
  intro h
  have a : dst through (spreadV (source σ)) (box rule) 0 h := fun g _ => marked σ g
  refine ⟨a,?_⟩
  apply (decode prefix_mem a (encode f) 0 h ((prefix_mem.eqv 0).refl h)).mpr
  rw [recover _ _ _ b]
  exact (encode_iff f (OneLetter.memory prefix_mem)).mpr (sampled_tree c no h)

theorem strategy_iff (f : Finite k m) (b : BitSyntax.extent (encode f) ≤ 4) :
    Sat (closed (encode f)) ↔ Avoid f := by
  refine ⟨fun a => ?_,from_strategy b⟩
  have p := (equisat (0 : Fin 1) (encode f) b).mp (to_dtds (0 : Fin 1) a)
  exact (tree_iff f).mp ((sat_tree (0 : Fin 1) f).mp p)

theorem all_signatures [DecidableEq I] [Tableau.Enum I] (i : I) (D : Input k 1 r) :
    Sat (OneLetter.goal D) ↔ Tableau.Sat (embed I (OneLetter.goal D)) := by
  have b : BitSyntax.extent D.target ≤ 4 := BitSyntax.names D.output
  refine ⟨to_dtds i,fun a => (strategy_iff D.output b).mpr ?_⟩
  exact (tree_iff D.output).mp ((sat_tree i D.output).mp ((equisat i D.target b).mp a))

theorem challenge (D : Input k 1 r) :
    D.Wins ↔ ¬Sat (OneLetter.goal D) :=
  (restricted D).1.trans (not_congr (all_signatures (0 : Fin 1) D).symm)

/-- List, with repetitions, every boxed argument in syntax-tree order. -/
def scopes : BForm → List BForm
  | .atom _ => []
  | .neg f | .next f => scopes f
  | .box f => f :: scopes f
  | .conj f g | .untilF f g => scopes f ++ scopes g

theorem pure_scopes (f : BForm) (z : depth f = 0) : scopes f = [] := by
  induction f with
  | atom _ => rfl
  | box _ _ => exact False.elim (Nat.succ_ne_zero _ z)
  | neg _ ih | next _ ih => exact ih z
  | conj f g ih jh | untilF f g ih jh =>
    have p := Nat.max_le.mp (show max (depth f) (depth g) ≤ 0 from Nat.le_of_eq z)
    rw [scopes,ih (Nat.eq_zero_of_le_zero p.1),jh (Nat.eq_zero_of_le_zero p.2)]
    rfl

theorem clock_depth (s : Nat) : depth (clockRule s) = 0 := by
  have b := all_depth s 0 (fun j => neg (adv (j.val+1) (atom 1)))
    (by intro j; simp only [depth,adv_depth];exact Nat.le_refl _)
  simp only [clockRule,always,sometimes,implies,truth,depth,adv_depth]
  omega

def tests : List BForm :=
  [adv 3 (atom 0),neg (adv 3 (atom 0)),adv 9 (atom 0),neg (adv 9 (atom 0)),
   adv 7 (atom 0),neg (adv 7 (atom 0)),neg (adv 15 (atom 0)),adv 15 (atom 0)]

def Shape (f : BForm) : Prop :=
  ∃ a b, f = conj (box a) (box b) ∧ scopes a = [] ∧ scopes b = tests

theorem shape (f : Finite k 2) : Shape (closed (encode f)) := by
  have clockClean := pure_scopes (enc (clockRule k)) ((depth_eq _).trans (clock_depth k))
  have codeClean := pure_scopes (enc (code f)) ((depth_eq _).trans (code_depth f))
  unfold Shape closed encode
  rw [enc]
  refine ⟨_,_,rfl,rfl,?_⟩
  generalize clockRule k = clockF at clockClean ⊢
  generalize code f = codeF at codeClean ⊢
  simp only [enc,implies,scopes,always,sometimes,clockClean,codeClean]
  rfl

theorem at_node {f : BForm} (s : Shape f) (l : Label) {n : Nat} {h g : Path}
    (e : through n h g) : dst through (value l) f n h ↔ dst through (value l) f n g := by
  obtain ⟨a,b,rfl,_⟩ := s
  have same (x : BForm) : dst through (value l) (box x) n h ↔
      dst through (value l) (box x) n g :=
    ⟨fun v u p => v u ((prefix_mem.eqv n).trans e p),
     fun v u p => v u ((prefix_mem.eqv n).trans ((prefix_mem.eqv n).symm e) p)⟩
  exact and_congr (same a) (same b)

theorem root_iff {f : BForm} (s : Shape f) :
    Sat f ↔ ∃ (l : Label) (h : Path), dst through (value l) f 0 h := by
  refine ⟨fun ⟨l,u⟩ => ⟨l,fun _ => false,u _⟩,?_⟩
  rintro ⟨l,h,u⟩
  exact ⟨l,fun _ => (at_node s l (fun _ b => False.elim (Nat.not_lt_zero _ b))).mp u⟩

theorem restricted_tree (D : Input k 1 r) :
    (D.Wins ↔ ¬Sat (OneLetter.goal D)) ∧ Shape (OneLetter.goal D) ∧
    BitSyntax.extent (OneLetter.goal D)=1 ∧ depth (OneLetter.goal D)=2 ∧
    nodes (OneLetter.goal D) ≤ 13*Input.bound D.length+200 := by
  obtain ⟨_,l,d,b,_⟩ := restricted D
  exact ⟨challenge D,shape D.output,l,d,b⟩

end Foundations.BinaryTree
