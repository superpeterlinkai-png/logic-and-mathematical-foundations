/-!
# Finite threshold conditionals and the ObjectRank validity test
-/
set_option autoImplicit false

namespace Foundations.Defaults

/-- A strict integer threshold, with no division by a possibly empty base. -/
def Rare (k exceptions total : Nat) : Prop := k * exceptions < total

/-- Downward closure in the numerator for an arbitrary monotone size. -/
theorem sameBase {P : Type} (size : (P → Prop) → Nat)
    (mono : ∀ S T : P → Prop, (∀ p, S p → T p) → size S ≤ size T)
    {S T : P → Prop} {k n : Nat} (sub : ∀ p, S p → T p)
    (h : Rare k (size T) n) : Rare k (size S) n :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (mono S T sub)) h

/-- Two candidate conclusions B and C inside the original reference class A. -/
structure Cells where
  both : Nat
  onlyB : Nat
  onlyC : Nat
  neither : Nat

def Cells.total (t : Cells) := t.both + t.onlyB + t.onlyC + t.neither
def Cells.initial (t : Cells) (k : Nat) :=
  Rare k (t.onlyC + t.neither) t.total ∧ Rare k (t.onlyB + t.neither) t.total
def Cells.afterB (t : Cells) (k : Nat) := Rare k t.onlyB (t.both + t.onlyB)
def Failure (k n : Nat) :=
  ∃ t : Cells, t.total = n ∧ t.initial k ∧ ¬t.afterB k

theorem maxErrors (t : Cells) (k : Nat) (h : t.initial k) :
    k * max (t.onlyC + t.neither) (t.onlyB + t.neither) < t.total := by
  unfold Cells.initial Rare at h
  rw [Nat.max_def]
  split
  · exact h.2
  · exact h.1

/-- Exact range of class sizes admitting failure of cautious monotony. -/
theorem failureIff {k n : Nat} (hk : 2 ≤ k) :
    Failure k n ↔ ∃ m : Nat, k * m < n ∧ n ≤ (k+1) * m := by
  constructor
  · rintro ⟨t,rfl,h,fail⟩
    let m := max (t.onlyC + t.neither) (t.onlyB + t.neither)
    refine ⟨m,maxErrors t k h,?_⟩
    have l : t.onlyC + t.neither ≤ m := Nat.le_max_left _ _
    have r : t.onlyB + t.neither ≤ m := Nat.le_max_right _ _
    have bound := Nat.mul_le_mul_left k (show t.onlyB ≤ m by omega)
    unfold Cells.afterB Rare at fail
    rw [Nat.succ_mul]
    unfold Cells.total
    omega
  · rintro ⟨m,h,g⟩
    have room := Nat.mul_le_mul_right m hk
    rw [Nat.succ_mul] at g
    let t : Cells := ⟨n - 2*m,m,m,0⟩
    have total : t.total = n := by
      change n - 2*m + m + m + 0 = n
      omega
    refine ⟨t,total,?_,?_⟩
    · unfold Cells.initial
      rw [total]
      exact ⟨h,h⟩
    · change ¬ k*m < n - 2*m + m
      omega

/-- At multiplier k+1, restriction to B guarantees at least multiplier k. -/
theorem restricted (t : Cells) (k : Nat) (h : t.initial (k+1)) :
    t.afterB k := by
  let m := max (t.onlyC + t.neither) (t.onlyB + t.neither)
  have big : (k+1) * m < t.total := maxErrors t (k+1) h
  have l : t.onlyC + t.neither ≤ m := Nat.le_max_left _ _
  have r : t.onlyB + t.neither ≤ m := Nat.le_max_right _ _
  have bound := Nat.mul_le_mul_left k (show t.onlyB ≤ m by omega)
  rw [Nat.succ_mul] at big
  unfold Cells.total at big
  unfold Cells.afterB Rare
  omega

/-- For each multiplier k+2, post-restriction errors can be as numerous
    as m in a class of size (k+1)*m+1, for arbitrary m. -/
theorem sharp (k m : Nat) :
    ∃ t : Cells, t.initial (k+2) ∧ t.onlyB = m ∧
      t.both + t.onlyB = (k+1)*m + 1 := by
  refine ⟨⟨k*m+1,m,m,0⟩,?_,rfl,?_⟩
  · change (k+2)*m < k*m+1+m+m+0 ∧ (k+2)*m < k*m+1+m+m+0
    rw [Nat.succ_mul,Nat.succ_mul]
    omega
  · change k*m+1+m = (k+1)*m+1
    rw [Nat.succ_mul]
    omega

theorem smallestFailure {k : Nat} (hk : 2 ≤ k) :
    Failure k (k+1) ∧ ∀ n, Failure k n → k < n := by
  constructor
  · apply (failureIff hk).mpr
    exact ⟨1,by rw [Nat.mul_one]; exact Nat.lt_succ_self _,
      by rw [Nat.mul_one]; exact Nat.le_refl _⟩
  · intro n h
    obtain ⟨m,a,b⟩ := (failureIff hk).mp h
    rw [Nat.succ_mul] at b
    have pos : 1 ≤ m := by omega
    have e := Nat.mul_le_mul_left k pos
    rw [Nat.mul_one] at e
    exact Nat.lt_of_le_of_lt e a

/-- Division selects the largest candidate m. The guard excludes n = 0. -/
def failureCheck (k n : Nat) : Bool :=
  decide (0 < n ∧ n ≤ (k+1) * ((n-1)/k))

theorem failureCheck_iff {k n : Nat} (hk : 2 ≤ k) :
    failureCheck k n = true ↔ Failure k n := by
  unfold failureCheck
  rw [decide_eq_true_eq, failureIff hk]
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨(n-1)/k,?_,h⟩
    have bound := Nat.mul_div_le (n-1) k
    omega
  · rintro ⟨m,h,g⟩
    have bound : m ≤ (n-1)/k := by
      apply (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
      rw [Nat.mul_comm]
      omega
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h,
      Nat.le_trans g (Nat.mul_le_mul_left (k+1) bound)⟩

/-- Exact final gap in the spectrum. -/
theorem lastGap {k : Nat} (hk : 2 ≤ k) :
    ¬ Failure k (k*k) ∧ ∀ n, k*k < n → Failure k n := by
  have pos : 0 < k := by omega
  constructor
  · intro h
    obtain ⟨m,big,small⟩ := (failureIff hk).mp h
    have lt := (Nat.mul_lt_mul_left pos).mp big
    have bound := Nat.mul_le_mul_left k (show m+1 ≤ k from lt)
    rw [Nat.mul_succ] at bound
    rw [Nat.succ_mul] at small
    omega
  · intro n h
    apply (failureCheck_iff hk).mp
    unfold failureCheck
    rw [decide_eq_true_eq,Nat.succ_mul]
    have bound : k ≤ (n-1)/k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have eq := Nat.mod_add_div (n-1) k
    have lt := Nat.mod_lt (n-1) pos
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h,?_⟩
    omega

/-- No rational constant below 1/(k+1) bounds the restricted error ratios
    at initial threshold 1/(k+2). All comparisons use cross-products. -/
theorem sharpRational (k p q : Nat) (lt : p * (k+1) < q) :
    ∃ t : Cells, t.initial (k+2) ∧ 0 < t.both + t.onlyB ∧
      p * (t.both + t.onlyB) < q * t.onlyB := by
  obtain ⟨t,a,b,c⟩ := sharp k (p+1)
  refine ⟨t,a,by rw [c]; exact Nat.zero_lt_succ _,?_⟩
  rw [c,b,Nat.mul_add p,Nat.mul_one,← Nat.mul_assoc]
  have bound := Nat.mul_le_mul_right (p+1) (show p * (k+1) + 1 ≤ q from lt)
  rw [Nat.succ_mul] at bound
  omega

section Ranked
variable {P : Type} (r : P → Nat) (A B C : P → Prop)

def Best (x : P) := A x ∧ ∀ y, A y → r x ≤ r y
def Normally := ∀ x, Best r A x → B x

/-- The inhabitant supplies a minimum, so this proof needs no choice. -/
theorem rankedCM (w : ∃ x, Best r A x)
    (b : Normally r A B) (c : Normally r A C) :
    Normally r (fun x => A x ∧ B x) C := by
  obtain ⟨y,hy⟩ := w
  intro x hx
  exact c x ⟨hx.1.1,fun z hz =>
    Nat.le_trans (hx.2 y ⟨hy.1,b y hy⟩) (hy.2 z hz)⟩

/-- Compatibility stated positively: one minimum satisfies B. -/
theorem rankedRM (w : ∃ x, Best r A x ∧ B x) (c : Normally r A C) :
    Normally r (fun x => A x ∧ B x) C := by
  obtain ⟨y,hy,by'⟩ := w
  intro x hx
  exact c x ⟨hx.1.1,fun z hz =>
    Nat.le_trans (hx.2 y ⟨hy.1,by'⟩) (hy.2 z hz)⟩

/-- Keeping a representative of each original object preserves every query
    pulled back along the projection. Copy multiplicities are unconstrained. -/
theorem copies {Q : Type} (f : Q → P) (onto : ∀ p, ∃ q, f q = p) :
    Normally (fun q => r (f q)) (fun q => A (f q)) (fun q => B (f q)) ↔
      Normally r A B := by
  constructor
  · intro h p hp
    obtain ⟨q,rfl⟩ := onto p
    exact h q ⟨hp.1,fun j a => hp.2 (f j) a⟩
  · intro h q hq
    apply h (f q)
    refine ⟨hq.1,?_⟩
    intro p a
    obtain ⟨j,rfl⟩ := onto p
    exact hq.2 j a

end Ranked

/-- Positive weights are fixed while the two ranks are interchanged. -/
theorem fixedCounts {k : Nat} (hk : 1 ≤ k) :
    ∃ weight : Bool → Nat, (∀ x, 0 < weight x) ∧
      Rare k (weight true) (weight true + weight false) ∧
      ∃ r s : Bool → Nat,
        Normally r (fun _ => True) (fun x => x = false) ∧
        Normally s (fun _ => True) (fun x => x = true) ∧
        ¬ Normally s (fun _ => True) (fun x => x = false) := by
  refine ⟨fun x => if x then 1 else k,?_,?_,
    (fun x => if x then 1 else 0),(fun x => if x then 0 else 1),?_,?_,?_⟩
  · intro x
    cases x
    · exact hk
    · exact Nat.zero_lt_succ _
  · change k * 1 < 1 + k
    rw [Nat.mul_one, Nat.add_comm 1 k]
    exact Nat.lt_succ_self _
  · intro x hx
    cases x with
    | false => rfl
    | true => exact False.elim (Nat.not_succ_le_zero 0 (hx.2 false trivial))
  · intro x hx
    cases x with
    | true => rfl
    | false => exact False.elim (Nat.not_succ_le_zero 0 (hx.2 true trivial))
  · intro bad
    exact Bool.false_ne_true (bad true ⟨trivial,fun _ _ => Nat.zero_le _⟩).symm

namespace ObjectRank
variable {P : Type}

structure Rule (P : Type) where
  pre : P → Bool
  post : P → Bool

def agrees (ds : List (Rule P)) (x : P) : Bool :=
  ds.all (fun d => !d.pre x || d.post x)

def nextRows (xs : List P) (ds : List (Rule P)) := xs.filter (fun x => !agrees ds x)

def nextRules (xs : List P) (ds : List (Rule P)) :=
  let ready := xs.filter (agrees ds)
  ds.filter (fun d => !(ready.any d.pre))

def Within {α : Type} (ys xs : List α) := ∀ y, y ∈ ys → y ∈ xs

/-- Carr et al., Def. 8, with a finite list presentation of nonempty subsets. -/
def Valid (xs : List P) (ds : List (Rule P)) :=
  ∀ es, Within es ds → es ≠ [] →
    ∃ d, d ∈ es ∧ ∃ x, x ∈ xs ∧ agrees es x = true ∧ d.pre x = true

def residual : Nat → List P → List (Rule P) → List (Rule P)
  | 0, _, ds => ds
  | _+1, _, [] => []
  | n+1, xs, d::ds => residual n (nextRows xs (d::ds)) (nextRules xs (d::ds))

theorem avoid {xs : List P} {ds : List (Rule P)} {d : Rule P}
    (h : d ∈ nextRules xs ds) {x : P} (mem : x ∈ xs) (p : d.pre x = true) :
    ¬ agrees ds x = true := by
  intro a
  have survived := (List.mem_filter.mp h).2
  have found : (xs.filter (agrees ds)).any d.pre = true :=
    List.any_eq_true.mpr ⟨x,List.mem_filter.mpr ⟨mem,a⟩,p⟩
  rw [found] at survived
  contradiction

theorem remains {xs : List P} {ds : List (Rule P)}
    (v : Valid xs ds) : Valid (nextRows xs ds) (nextRules xs ds) := by
  intro es sub ne
  obtain ⟨d,hd,x,mem,a,p⟩ :=
    v es (fun e he => (List.mem_filter.mp (sub e he)).1) ne
  have no := avoid (sub d hd) mem p
  refine ⟨d,hd,x,List.mem_filter.mpr ⟨mem,?_⟩,a,p⟩
  rw [Bool.not_eq_true] at no
  simp only [no,Bool.not_false]

private theorem filtered {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length ≤ xs.length ∧
    ∀ a, a ∈ xs → ¬ a ∈ xs.filter f → (xs.filter f).length < xs.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,fun a h => False.elim (List.not_mem_nil a h)⟩
  | cons x xs ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · rw [List.length_cons]
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro a h no
      rcases List.mem_cons.mp h with rfl | h
      · exact False.elim (no (List.mem_cons_self _ _))
      · exact Nat.succ_lt_succ (ih.2 a h (fun m => no (List.mem_cons.mpr (.inr m))))
    · exact ⟨Nat.le_succ_of_le ih.1,fun _ _ _ => Nat.lt_succ_of_le ih.1⟩

theorem decreases {xs : List P} {ds : List (Rule P)}
    (v : Valid xs ds) (ne : ds ≠ []) : (nextRules xs ds).length < ds.length := by
  obtain ⟨d,hd,x,mem,a,p⟩ := v ds (fun _ h => h) ne
  exact (filtered ds (fun e => !((xs.filter (agrees ds)).any e.pre))).2 d hd
    (fun h => avoid h mem p a)

theorem rowsDecrease {xs : List P} {ds : List (Rule P)}
    (v : Valid xs ds) (ne : ds ≠ []) : (nextRows xs ds).length < xs.length := by
  obtain ⟨_,_,x,mem,a,_⟩ := v ds (fun _ h => h) ne
  apply (filtered xs (fun y => !agrees ds y)).2 x mem
  intro h
  have bad := (List.mem_filter.mp h).2
  rw [a] at bad
  contradiction

theorem exhaust {n : Nat} {xs : List P} {ds : List (Rule P)}
    (v : Valid xs ds) (h : ds.length ≤ n) : residual n xs ds = [] := by
  induction n generalizing xs ds with
  | zero => exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      exact ih (remains v) (Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le (decreases v (by intro e; contradiction)) h))

/-- Conversely, the first discharge of a member of any given nonempty
    subfamily supplies its validity witness. -/
theorem validOfExhaust {n : Nat} {xs : List P} {ds : List (Rule P)}
    (h : residual n xs ds = []) : Valid xs ds := by
  have empty (ys : List P) : Valid ys [] := by
    intro es sub ne
    cases es with
    | nil => exact False.elim (ne rfl)
    | cons d ds => exact False.elim (List.not_mem_nil d (sub d (List.mem_cons_self _ _)))
  induction n generalizing xs ds with
  | zero =>
    change ds = [] at h
    subst ds
    exact empty xs
  | succ n ih =>
    cases ds with
    | nil => exact empty xs
    | cons d ds =>
      have later : Valid (nextRows xs (d::ds)) (nextRules xs (d::ds)) := ih h
      intro es sub ne
      let found := fun e : Rule P => (xs.filter (agrees (d::ds))).any e.pre
      cases check : es.any found with
      | false =>
        have s : Within es (nextRules xs (d::ds)) := by
          intro e he
          refine List.mem_filter.mpr ⟨sub e he,?_⟩
          change (!found e) = true
          cases v : found e with
          | false => rfl
          | true =>
            have bad := List.any_eq_true.mpr (show ∃ t, t ∈ es ∧ found t = true from ⟨e,he,v⟩)
            rw [check] at bad
            contradiction
        obtain ⟨e,he,x,hx,a,p⟩ := later es s ne
        exact ⟨e,he,x,(List.mem_filter.mp hx).1,a,p⟩
      | true =>
        obtain ⟨e,he,g⟩ := List.any_eq_true.mp check
        obtain ⟨x,m,p⟩ := List.any_eq_true.mp g
        obtain ⟨mem,a⟩ := List.mem_filter.mp m
        exact ⟨e,he,x,mem,List.all_eq_true.mpr
          (fun t ht => List.all_eq_true.mp a t (sub t ht)),p⟩

theorem validityTest (xs : List P) (ds : List (Rule P)) :
    Valid xs ds ↔ residual ds.length xs ds = [] :=
  ⟨fun h => exhaust h (Nat.le_refl _),validOfExhaust⟩

theorem exhaustRows {n : Nat} {xs : List P} {ds : List (Rule P)}
    (v : Valid xs ds) (h : xs.length ≤ n) : residual n xs ds = [] := by
  induction n generalizing xs ds with
  | zero =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      have bad := Nat.lt_of_lt_of_le (rowsDecrease v (by intro e; contradiction)) h
      exact False.elim (Nat.not_lt_zero _ bad)
  | succ n ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      exact ih (remains v) (Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le (rowsDecrease v (by intro e; contradiction)) h))

theorem minRounds (xs : List P) (ds : List (Rule P)) :
    Valid xs ds ↔ residual (min xs.length ds.length) xs ds = [] := by
  refine ⟨fun h => ?_,validOfExhaust⟩
  rw [Nat.min_def]
  split
  · exact exhaustRows h (Nat.le_refl _)
  · exact exhaust h (Nat.le_refl _)

def check (xs : List P) (ds : List (Rule P)) : Bool :=
  decide ((residual (min xs.length ds.length) xs ds).length = 0)

theorem check_iff (xs : List P) (ds : List (Rule P)) :
    check xs ds = true ↔ Valid xs ds := by
  unfold check
  rw [decide_eq_true_eq,List.length_eq_zero,minRounds]

/-- For tautological consequents, validity is the conjunction of the
    column-wise disjunctions in the antecedent matrix. -/
theorem columns {xs : List P} {ds : List (Rule P)}
    (total : ∀ d, d ∈ ds → ∀ x, x ∈ xs → d.post x = true) :
    Valid xs ds ↔ ∀ d, d ∈ ds → ∃ x, x ∈ xs ∧ d.pre x = true := by
  constructor
  · intro v d hd
    have sub : Within [d] ds := by
      intro e h
      have eq : e = d := by simpa using h
      exact eq.symm ▸ hd
    obtain ⟨e,m,x,hx,_,p⟩ := v [d] sub (by intro h; contradiction)
    have eq : e = d := by simpa using m
    subst e
    exact ⟨x,hx,p⟩
  · intro h es s ne
    cases es with
    | nil => exact False.elim (ne rfl)
    | cons e es =>
      obtain ⟨x,hx,p⟩ := h e (s e (List.mem_cons_self _ _))
      refine ⟨e,List.mem_cons_self _ _,x,hx,List.all_eq_true.mpr ?_,p⟩
      intro d hd
      rw [total d (s d hd) x hx]
      simp

/-- If one row discharges every rule, the only possible ranks are 0 and 1. -/
def binaryRank (ds : List (Rule P)) (x : P) := if agrees ds x then 0 else 1

/-- A validity-preserving encoding of an AND of row-wise ORs by one query.
    The distinguished row z triggers all antecedents. Every consequent
    on the table is true precisely at z. -/
theorem rows [DecidableEq P] {xs : List P} {ds : List (Rule P)} {z : P}
    (hz : z ∈ xs) (p : ∀ d, d ∈ ds → d.pre z = true)
    (q : ∀ d, d ∈ ds → ∀ x, x ∈ xs → (d.post x = true ↔ x = z)) :
    Valid xs ds ∧ nextRules xs ds = [] ∧
    (Normally (binaryRank ds) (fun x => x ∈ xs) (fun x => x = z) ↔
      ∀ x, x ∈ xs → x ≠ z → ∃ d, d ∈ ds ∧ d.pre x = true) := by
  have witness : agrees ds z = true := by
    apply List.all_eq_true.mpr
    intro d hd
    rw [(q d hd z hz).mpr rfl]
    simp
  have clears : nextRules xs ds = [] := by
    apply List.filter_eq_nil.mpr
    intro d hd
    have a : (xs.filter (agrees ds)).any d.pre = true :=
      List.any_eq_true.mpr ⟨z,List.mem_filter.mpr ⟨hz,witness⟩,p d hd⟩
    rw [a]
    exact Bool.false_ne_true
  refine ⟨validOfExhaust (n := 1) ?_,clears,?_⟩
  · cases ds with
    | nil => rfl
    | cons _ _ => exact clears
  constructor
  · intro h x hx ne
    cases a : ds.any (fun d => d.pre x) with
    | true => exact List.any_eq_true.mp a
    | false =>
      have agree : agrees ds x = true := by
        apply List.all_eq_true.mpr
        intro d hd
        cases b : d.pre x with
        | false => rfl
        | true =>
          have hit : ds.any (fun d => d.pre x) = true :=
            List.any_eq_true.mpr ⟨d,hd,b⟩
          rw [a] at hit
          contradiction
      exact False.elim (ne (h x ⟨hx,fun y _ => by
        unfold binaryRank
        rw [agree]
        exact Nat.zero_le _⟩))
  · intro h x hx
    by_cases e : x = z
    · exact e
    obtain ⟨d,hd,b⟩ := h x hx.1 e
    have no : ¬ agrees ds x = true := by
      intro a
      have holds := List.all_eq_true.mp a d hd
      exact e ((q d hd x hx.1).mp (by simpa [b] using holds))
    have le := hx.2 z hz
    simp [binaryRank,no,witness] at le

/-- Non-vacuity matters even in the singleton case. -/
theorem single (xs : List P) (d : Rule P) :
    Valid xs [d] ↔ ∃ x, x ∈ xs ∧ d.pre x = true ∧ d.post x = true := by
  constructor
  · intro h
    obtain ⟨e,m,x,hx,a,p⟩ := h [d] (fun _ v => v) (by intro e; contradiction)
    have eq : e = d := by simpa using m
    subst e
    exact ⟨x,hx,p,by simpa [agrees,p] using a⟩
  · rintro ⟨x,hx,p,q⟩ es s ne
    cases es with
    | nil => exact False.elim (ne rfl)
    | cons e es =>
      have same (u : Rule P) (m : u ∈ e :: es) : u = d := by simpa using s _ m
      have eq := same e (List.mem_cons_self e es)
      subst e
      refine ⟨d,List.mem_cons_self _ _,x,hx,List.all_eq_true.mpr ?_,p⟩
      intro t ht
      rw [same t ht,q]
      simp

/-- Two levels with a witnessing object at each level. -/
def demo : List (Rule Nat) :=
  [⟨fun _ => true,fun n => n == 0⟩, ⟨fun n => n == 1,fun _ => true⟩]

theorem delayed :
    (residual 1 [0,1] demo).length = 1 ∧ Valid [0,1] demo ∧ ¬Valid [0] demo := by
  rw [validityTest,validityTest]
  exact ⟨rfl,rfl,fun h => by contradiction⟩

section Tight

/-- Consecutive indices from i, of length n. -/
def segment (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => i :: segment (i+1) n

def level (i : Nat) : Rule Nat :=
  ⟨fun x => decide (i ≤ x),fun x => decide (x = i)⟩

def chain (i n : Nat) := (segment i n).map level

private theorem lower {i n x : Nat} (h : x ∈ segment i n) : i ≤ x := by
  induction n generalizing i with
  | zero => exact False.elim (List.not_mem_nil _ h)
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (ih mem)

private theorem keep {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ x, x ∈ xs → p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_pos _ (h x (List.mem_cons_self _ _)),
        ih (fun y m => h y (List.mem_cons.mpr (.inr m)))]

private theorem oneStep (i n : Nat) :
    nextRows (segment i (n+1)) (chain i (n+1)) = segment (i+1) n ∧
    nextRules (segment i (n+1)) (chain i (n+1)) = chain (i+1) n := by
  have first : agrees (chain i (n+1)) i = true := by
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    rcases List.mem_cons.mp hj with rfl | m
    · simp [level]
    · have bound : i+1 ≤ j := lower m
      simp [level,show ¬ j ≤ i by omega]
  have later (x : Nat) (m : x ∈ segment (i+1) n) :
      agrees (chain i (n+1)) x = false := by
    have bound := lower m
    simp [agrees,chain,segment,List.all_cons,level,show i ≤ x by omega,show x ≠ i by omega]
  have firstOnly :
      (segment i (n+1)).filter (agrees (chain i (n+1))) = [i] := by
    rw [segment,List.filter_cons_of_pos _ first]
    have rest := List.filter_eq_nil.mpr
      (show ∀ x, x ∈ segment (i+1) n → ¬ agrees (chain i (n+1)) x = true from
        fun x h => by rw [later x h]; exact Bool.false_ne_true)
    rw [rest]
  constructor
  · unfold nextRows
    rw [segment,List.filter_cons_of_neg _ (by simp only [first]; decide)]
    exact keep (fun x h => by simp only [later x h,Bool.not_false])
  · unfold nextRules
    rw [firstOnly]
    change (level i :: chain (i+1) n).filter (fun d => !([i].any d.pre)) = _
    rw [List.filter_cons_of_neg _ (by simp [level])]
    apply keep
    intro d h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    have bound : i+1 ≤ j := lower m
    simp [level,show ¬ j ≤ i by omega]

/-- Exactly one rule leaves each nonempty round. -/
theorem chainLength (r i n : Nat) :
    (residual r (segment i n) (chain i n)).length = n - r := by
  induction r generalizing i n with
  | zero =>
    change (chain i n).length = n
    unfold chain
    rw [List.length_map]
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [segment,List.length_cons,ih]
  | succ r ih =>
    cases n with
    | zero => rw [Nat.zero_sub]; rfl
    | succ n =>
      change (residual r (nextRows (segment i (n+1)) (chain i (n+1)))
        (nextRules (segment i (n+1)) (chain i (n+1)))).length = _
      rw [(oneStep i n).1,(oneStep i n).2,ih,Nat.succ_sub_succ]

theorem chainValid (i n : Nat) : Valid (segment i n) (chain i n) :=
  validOfExhaust (n := n) (List.length_eq_zero.mp ((chainLength n i n).trans (Nat.sub_self _)))

end Tight

end ObjectRank

end Foundations.Defaults
