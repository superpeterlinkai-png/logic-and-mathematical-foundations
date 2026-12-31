set_option autoImplicit false
namespace Foundations.Descent

variable {X : Type} {D T : X → Prop} {F R : X → X → Prop}

/-- F is the edge relation. R compares a successor with its predecessor. -/
def Step (D T : X → Prop) (F R : X → X → Prop) : Prop :=
  ∀ x, D x → T x ∨ ∃ y, F x y ∧ D y ∧ R y x

def Ranked (D T : X → Prop) (F : X → X → Prop) : Prop :=
  ∃ r : X → Nat, Step D T F (fun y x => r y < r x)

/-- Reflexive transitive closure of the directed graph F. -/
inductive Reach (F : X → X → Prop) : X → X → Prop where
  | here (x) : Reach F x x
  | next {x y z} : F x y → Reach F y z → Reach F x z

/-- Induced subgraph on vertices satisfying D. -/
def Within (D : X → Prop) (F : X → X → Prop) (x y : X) : Prop :=
  D x ∧ F x y ∧ D y

/-- A walk of length n in the induced subgraph that ends in the target set T. -/
inductive Finishes (D T : X → Prop) (F : X → X → Prop) : X → Nat → Prop where
  | stop {x} : D x → T x → Finishes D T F x 0
  | more {x y n} : D x → F x y → Finishes D T F y n → Finishes D T F x (n+1)

def CanFinish (D T : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ x, D x → ∃ n, Finishes D T F x n

theorem finishesStart {x : X} {n : Nat} (p : Finishes D T F x n) : D x := by
  cases p <;> assumption

theorem pathsIffInducedReach : CanFinish D T F ↔
    ∀ a, D a → ∃ z, Reach (Within D F) a z ∧ D z ∧ T z := by
  constructor
  · intro a x dx
    obtain ⟨n, p⟩ := a x dx
    clear dx
    induction p with
    | stop d t => exact ⟨_, .here _, d, t⟩
    | more d e q ih =>
      obtain ⟨z, r, dz, tz⟩ := ih
      exact ⟨z, .next ⟨d, e, finishesStart q⟩ r, dz, tz⟩
  · intro h a da
    obtain ⟨z, p, dz, tz⟩ := h a da
    clear da
    induction p with
    | here => exact ⟨0, .stop dz tz⟩
    | next e _ ih =>
      obtain ⟨n, r⟩ := ih dz tz
      exact ⟨n+1, .more e.1 e.2.1 r⟩

theorem forget {x : X} {n : Nat} (p : Finishes D T F x n) :
    ∃ z, Reach F x z ∧ D z ∧ T z := by
  induction p with
  | stop hd hi => exact ⟨_, .here _, hd, hi⟩
  | more _ e _ ih =>
    obtain ⟨z, q, hd, hi⟩ := ih
    exact ⟨z, .next e q, hd, hi⟩

/-- Only the chosen successor must decrease in the well-founded relation. -/
theorem canFinishWF (wf : WellFounded R) (s : Step D T F R) : CanFinish D T F := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro dx
    rcases s x dx with ix | ⟨y, e, dy, lt⟩
    · exact ⟨0, .stop dx ix⟩
    · obtain ⟨n, p⟩ := ih y lt dy
      exact ⟨n+1, .more dx e p⟩

theorem reachOfWF (wf : WellFounded R) (s : Step D T F R) (a : X) (da : D a) :
    ∃ z, Reach F a z ∧ D z ∧ T z := by
  obtain ⟨_, p⟩ := canFinishWF wf s a da
  exact forget p

theorem rankedToPaths (h : Ranked D T F) : CanFinish D T F := by
  obtain ⟨r, s⟩ := h
  exact canFinishWF (measure r).wf s

/-- For a given rank the witness length is bounded by its initial value. -/
theorem finishBound {r : X → Nat} (s : Step D T F (fun y x => r y < r x))
    (x : X) : D x → ∃ n, Finishes D T F x n ∧ n ≤ r x := by
  induction x using (measure r).wf.induction with
  | h x ih =>
    intro dx
    rcases s x dx with tx | ⟨y, e, dy, lt⟩
    · exact ⟨0, .stop dx tx, Nat.zero_le _⟩
    · obtain ⟨n, p, hn⟩ := ih y lt dy
      exact ⟨n+1, .more dx e p, Nat.lt_of_le_of_lt hn lt⟩

/-- Pointwise classical minimization. -/
theorem minima (P : X → Nat → Prop) (ex : ∀ x, ∃ n, P x n) :
    ∃ r : X → Nat, ∀ x, P x (r x) ∧ ∀ m, P x m → r x ≤ m := by
  have one (x : X) : ∃ n, P x n ∧ ∀ m, P x m → n ≤ m := by
    obtain ⟨n, hn⟩ := ex x
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      rcases Classical.em (∃ m, m < n ∧ P x m) with ⟨m, lt, hm⟩ | no
      · exact ih m lt hm
      · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => no ⟨m, lt, hm⟩)⟩
  exact ⟨fun x => Classical.choose (one x), fun x => Classical.choose_spec (one x)⟩

/-- The least rank for existential descent is the shortest target distance on D. -/
theorem leastRank (h : CanFinish D T F) :
    ∃ r : X → Nat, Step D T F (fun y x => r y < r x) ∧
      (∀ x, D x → Finishes D T F x (r x)) ∧
      ∀ q : X → Nat, Step D T F (fun y x => q y < q x) → ∀ x, r x ≤ q x := by
  have ex (x : X) : ∃ n, D x → Finishes D T F x n := by
    rcases Classical.em (D x) with dx | no
    · obtain ⟨n, p⟩ := h x dx
      exact ⟨n, fun _ => p⟩
    · exact ⟨0, fun d => False.elim (no d)⟩
  obtain ⟨r, hr⟩ := minima (fun x n => D x → Finishes D T F x n) ex
  refine ⟨r, ?_, fun x => (hr x).1, ?_⟩
  case refine_2 =>
    intro q s x
    rcases Classical.em (D x) with dx | no
    · obtain ⟨n, p, hn⟩ := finishBound s x dx
      exact Nat.le_trans ((hr x).2 n (fun _ => p)) hn
    · exact (hr x).2 (q x) (fun d => False.elim (no d))
  intro x dx
  have path := (hr x).1 dx
  generalize eq : r x = k at path
  cases path with
  | stop _ ix => exact .inl ix
  | @more _ y n _ e rest =>
    have dy : D y := finishesStart rest
    have small := (hr y).2 n (fun _ => rest)
    have lt : r y < r x := by rw [eq]; exact Nat.lt_succ_of_le small
    exact .inr ⟨y, e, dy, lt⟩

theorem pathsToRanked (h : CanFinish D T F) : Ranked D T F := by
  obtain ⟨r, s, _⟩ := leastRank h
  exact ⟨r, s⟩

theorem rankedIffPaths : Ranked D T F ↔ CanFinish D T F :=
  ⟨rankedToPaths, pathsToRanked⟩

theorem rankedIffInducedReach : Ranked D T F ↔
    ∀ a, D a → ∃ z, Reach (Within D F) a z ∧ D z ∧ T z :=
  rankedIffPaths.trans pathsIffInducedReach

theorem rankedIffWF : Ranked D T F ↔
    ∃ R : X → X → Prop, WellFounded R ∧ Step D T F R := by
  constructor
  · rintro ⟨r, s⟩
    exact ⟨_, (measure r).wf, s⟩
  · rintro ⟨_, wf, s⟩
    exact pathsToRanked (canFinishWF wf s)

/-- The stronger requirement concerns every edge, including unchosen ones. -/
def AllDrop (F : X → X → Prop) : Prop :=
  ∃ r : X → Nat, ∀ x y, F x y → r y < r x

inductive Walk (F : X → X → Prop) : X → Nat → Prop where
  | nil (x) : Walk F x 0
  | cons {x y n} : F x y → Walk F y n → Walk F x (n+1)

def Cap (F : X → X → Prop) (x : X) (n : Nat) : Prop :=
  ∀ k, Walk F x k → k ≤ n

theorem capFromRank {r : X → Nat} (lt : ∀ x y, F x y → r y < r x)
    (x : X) : Cap F x (r x) := by
  intro k p
  induction p with
  | nil => exact Nat.zero_le _
  | cons e _ ih => exact Nat.lt_of_le_of_lt ih (lt _ _ e)

/-- The least rank for universal descent is the least pointwise walk bound. -/
theorem leastHeight (h : ∀ x, ∃ n, Cap F x n) :
    ∃ r : X → Nat, (∀ x y, F x y → r y < r x) ∧
      (∀ x n, Cap F x n → r x ≤ n) ∧
      ∀ q : X → Nat, (∀ x y, F x y → q y < q x) → ∀ x, r x ≤ q x := by
    obtain ⟨r, hr⟩ := minima (Cap F) h
    refine ⟨r, ?_, fun x => (hr x).2, fun q s x => (hr x).2 (q x) (capFromRank s x)⟩
    intro x y e
    have c := (hr x).1
    cases eq : r x with
    | zero =>
      rw [eq] at c
      exact False.elim (Nat.not_succ_le_zero 0 (c 1 (.cons e (.nil y))))
    | succ m =>
      rw [eq] at c
      exact Nat.lt_succ_of_le ((hr y).2 m (fun k p =>
        Nat.le_of_succ_le_succ (c (k+1) (.cons e p))))

theorem allDropIffCaps : AllDrop F ↔ ∀ x, ∃ n, Cap F x n := by
  constructor
  · rintro ⟨r, lt⟩ x
    exact ⟨r x, capFromRank lt x⟩
  · intro h
    obtain ⟨r, lt, _⟩ := leastHeight h
    exact ⟨r, lt⟩

def Rev (F : X → X → Prop) (y x : X) := F x y

def Infinite (F : X → X → Prop) := ∃ f : Nat → X, ∀ n, F (f n) (f (n+1))

theorem wfNoInfinite (wf : WellFounded (Rev F)) : ¬ Infinite F := by
  have no (x : X) : ∀ f : Nat → X, f 0 = x → (∀ n, F (f n) (f (n+1))) → False := by
    induction x using wf.induction with
    | h x ih =>
      rintro f rfl p
      exact ih (f 1) (p 0) (fun i => f (i+1)) rfl (fun i => p (i+1))
  rintro ⟨f, hf⟩
  exact no (f 0) f rfl hf

/-- Classical choice selects a successor at each inaccessible node. -/
theorem noInfiniteWF (no : ¬ Infinite F) : WellFounded (Rev F) := by
  let Bad := {x : X // ¬ Acc (Rev F) x}
  have next (x : Bad) : ∃ y : Bad, F x.val y.val := by
    apply Classical.byContradiction
    intro none
    apply x.property
    apply Acc.intro
    intro y e
    exact Classical.byContradiction fun bad => none ⟨⟨y, bad⟩, e⟩
  constructor
  intro a
  apply Classical.byContradiction
  intro ha
  let path : Nat → Bad := Nat.rec ⟨a, ha⟩ (fun _ x => Classical.choose (next x))
  exact no ⟨fun n => (path n).val, fun n => Classical.choose_spec (next (path n))⟩

/-- Restrict to the induced subgraph and remove outgoing edges from target vertices. -/
def Continue (D T : X → Prop) (F : X → X → Prop) (x y : X) : Prop :=
  D x ∧ ¬ T x ∧ F x y ∧ D y

theorem canFinishOfNoInfinite (no : ¬ Infinite (Continue D T F))
    (further : ∀ x, D x → ¬ T x → ∃ y, F x y ∧ D y) : CanFinish D T F := by
  apply canFinishWF (noInfiniteWF no)
  intro x dx
  rcases Classical.em (T x) with ix | nx
  · exact .inl ix
  · obtain ⟨y, e, dy⟩ := further x dx nx
    exact .inr ⟨y, e, dy, dx, nx, e, dy⟩

theorem allDropWF (h : AllDrop F) : WellFounded (Rev F) := by
  obtain ⟨r, lt⟩ := h
  exact Subrelation.wf (fun {_ _} e => lt _ _ e) (measure r).wf

def FiniteOut (F : X → X → Prop) : Prop :=
  ∀ x, ∃ l : List X, ∀ y, y ∈ l ↔ F x y

theorem listCap (l : List X) (h : ∀ y, y ∈ l → ∃ n, Cap F y n) :
    ∃ n, ∀ y, y ∈ l → Cap F y n := by
  induction l with
  | nil => exact ⟨0, fun y m => False.elim (List.not_mem_nil y m)⟩
  | cons y l ih =>
    obtain ⟨a, ca⟩ := h y (.head l)
    obtain ⟨b, cb⟩ := ih (fun z m => h z (.tail y m))
    have bound : ∃ c, a ≤ c ∧ b ≤ c := by
      rcases Nat.le_total a b with ab | ba
      · exact ⟨b, ab, Nat.le_refl b⟩
      · exact ⟨a, Nat.le_refl a, ba⟩
    obtain ⟨c, ac, bc⟩ := bound
    refine ⟨c, ?_⟩
    intro z hz k p
    cases hz with
    | head => exact Nat.le_trans (ca k p) ac
    | tail _ m => exact Nat.le_trans (cb z m k p) bc

theorem finiteCaps (fin : FiniteOut F) (wf : WellFounded (Rev F)) :
    ∀ x, ∃ n, Cap F x n := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    obtain ⟨l, hl⟩ := fin x
    obtain ⟨n, c⟩ := listCap (F := F) l (fun y m => ih y ((hl y).mp m))
    refine ⟨n+1, ?_⟩
    intro k p
    cases p with
    | nil => exact Nat.zero_le _
    | @cons _ y m e q => exact Nat.succ_le_succ (c y ((hl y).mpr e) m q)

theorem finiteIff (fin : FiniteOut F) : AllDrop F ↔ ¬ Infinite F :=
  ⟨fun h => wfNoInfinite (allDropWF h),
   fun no => allDropIffCaps.mpr (finiteCaps fin (noInfiniteWF no))⟩

/-- A sink has no outgoing edges. -/
def Sink (F : X → X → Prop) (x : X) : Prop := ∀ y, ¬ F x y

theorem deterministicIff (uniq : ∀ x y z, F x y → F x z → y = z) :
    CanFinish (fun _ => True) (Sink F) F ↔ AllDrop F := by
  constructor
  · intro h
    obtain ⟨r, s⟩ := pathsToRanked h
    refine ⟨r, ?_⟩
    intro x y e
    rcases s x trivial with no | ⟨z, f, _, lt⟩
    · exact False.elim (no y e)
    · cases uniq x y z e f
      exact lt
  · rintro ⟨r, lt⟩
    apply rankedToPaths
    refine ⟨r, ?_⟩
    intro x _
    rcases Classical.em (∃ y, F x y) with ⟨y, e⟩ | no
    · exact .inr ⟨y, e, trivial, lt x y e⟩
    · exact .inl (fun y e => no ⟨y, e⟩)

namespace Fan

inductive Node where
  | root
  | arm (done left : Nat)

open Node
inductive Edge : Node → Node → Prop where
  | choose (n) : Edge root (arm 0 n)
  | down (i n) : Edge (arm i (n+1)) (arm (i+1) n)

theorem wf : WellFounded (Rev Edge) := by
  have acc (n i : Nat) : Acc (Rev Edge) (arm i n) := by
    induction n generalizing i with
    | zero => exact Acc.intro _ (fun _ e => by cases e)
    | succ n ih =>
      apply Acc.intro
      intro y e
      cases e
      exact ih (i+1)
  constructor
  intro x
  cases x with
  | root =>
    apply Acc.intro
    intro y e
    cases e with
    | choose n => exact acc n 0
  | arm i n => exact acc n i

def Target : Node → Prop
  | root => False
  | arm _ n => n = 0

def rank : Node → Nat
  | root => 1
  | arm _ n => n

theorem ranked : Ranked (fun _ => True) Target Edge := by
  refine ⟨rank, ?_⟩
  intro x _
  cases x with
  | root => exact .inr ⟨_, .choose 0, trivial, Nat.lt_succ_self 0⟩
  | arm i n =>
    cases n with
    | zero => exact .inl rfl
    | succ m => exact .inr ⟨_, .down i m, trivial, Nat.lt_succ_self m⟩

theorem unbounded (n : Nat) : Walk Edge root (n+1) := by
  have armWalk (m i : Nat) : Walk Edge (arm i m) m := by
    induction m generalizing i with
    | zero => exact .nil _
    | succ k ih => exact .cons (.down i k) (ih (i+1))
  exact .cons (.choose n) (armWalk n 0)

theorem separation : Ranked (fun _ => True) Target Edge ∧
    WellFounded (Rev Edge) ∧ ¬ Infinite Edge ∧ ¬ AllDrop Edge := by
  refine ⟨ranked, wf, wfNoInfinite wf, ?_⟩
  rintro ⟨r, lt⟩
  exact Nat.lt_irrefl (r root) (capFromRank lt root _ (unbounded (r root)))

end Fan

/-- Two vertices with a self-loop at the non-target vertex. -/
def LoopExit (x _ : Bool) := x = false

theorem loopSeparation : Ranked (fun _ => True) (fun x => x = true) LoopExit ∧
    Infinite LoopExit ∧ ¬ WellFounded (Rev LoopExit) := by
  have inf : Infinite LoopExit := ⟨fun _ => false, fun _ => rfl⟩
  refine ⟨⟨fun x => if x then 0 else 1, ?_⟩, inf, fun wf => wfNoInfinite wf inf⟩
  intro x _
  cases x with
  | true => exact .inl rfl
  | false => exact .inr ⟨true, rfl, trivial, Nat.lt_succ_self 0⟩

namespace Gap

inductive Item where
  | first
  | middle
  | last
open Item

inductive Edge : Item → Item → Prop where
  | beginPath : Edge first middle
  | endPath : Edge middle last

def Allowed (x : Item) := x ≠ middle

/-- Reachability in the ambient graph can leave the induced subgraph. -/
theorem erasedMiddle :
    (∀ a, Allowed a → ∃ z, Reach Edge a z ∧ Allowed z ∧ z = last) ∧
    ¬ Ranked Allowed (fun z => z = last) Edge := by
  constructor
  · intro a ha
    have allowed : Allowed last := by intro h; cases h
    refine ⟨last, ?_, allowed, rfl⟩
    cases a with
    | first => exact .next .beginPath (.next .endPath (.here last))
    | middle => exact False.elim (ha rfl)
    | last => exact .here last
  · rintro ⟨_, s⟩
    rcases s first (by intro h; cases h) with h | ⟨y, e, hy, _⟩
    · cases h
    · cases e
      exact hy rfl

end Gap

end Foundations.Descent
