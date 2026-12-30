import Tableau

/- Executable exhaustive scans for DTDS. The counter charges one per visited
   element and one per primitive predicate. Lists are explicit parameters
   where forming them would itself require testing local consistency. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Tableau.LocalCost

open Agency Bound
attribute [local instance] columnEnum Enum.eqDec readDec linkDec
  dischargeDec booleanDec goodDec

variable {A I : Type}

abbrev Check := Bool × Nat

def probe (p : Prop) [Decidable p] : Check := (decide p, 1)

def conj (p q : Check) : Check := (p.1 && q.1, p.2 + q.2)
def condCheck (p q : Check) : Check := (!p.1 || q.1, p.2 + q.2)
def agree (p q : Check) : Check := (decide (p.1 = q.1), p.2 + q.2)

theorem probe_iff (p : Prop) [Decidable p] : (probe p).1 = true ↔ p :=
  decide_eq_true_iff p

theorem conj_iff (p q : Check) : (conj p q).1 = true ↔ p.1 = true ∧ q.1 = true :=
  by simp only [conj, Bool.and_eq_true]

theorem condCheck_iff (p q : Check) :
    (condCheck p q).1 = true ↔ (p.1 = true → q.1 = true) := by
  cases p with
  | mk b n => cases b <;> simp [condCheck]

theorem agree_iff (p q : Check) : (agree p q).1 = true ↔ (p.1 = true ↔ q.1 = true) :=
  (decide_eq_true_iff _).trans Bool.eq_iff_iff

def every (xs : List A) (p : A → Check) : Check :=
  match xs with
  | [] => (true, 0)
  | x :: ys =>
    let a := p x
    let b := every ys p
    (a.1 && b.1, (a.2 + 1) + b.2)

def anyOf (xs : List A) (p : A → Check) : Check :=
  match xs with
  | [] => (false, 0)
  | x :: ys =>
    let a := p x
    let b := anyOf ys p
    (a.1 || b.1, (a.2 + 1) + b.2)

theorem every_spec (xs : List A) (p : A → Check) :
    (every xs p).1 = true ↔ ∀ x ∈ xs, (p x).1 = true := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih => simp [every,ih]

theorem anyOf_spec (xs : List A) (p : A → Check) :
    (anyOf xs p).1 = true ↔ ∃ x ∈ xs, (p x).1 = true := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih => simp [anyOf,ih]

theorem every_cover (xs : List A) (cover : ∀ x, x ∈ xs) (p : A → Check) :
    (every xs p).1 = true ↔ ∀ x, (p x).1 = true :=
  (every_spec xs p).trans ⟨fun h x => h x (cover x), fun h x _ => h x⟩

theorem anyOf_cover (xs : List A) (cover : ∀ x, x ∈ xs) (p : A → Check) :
    (anyOf xs p).1 = true ↔ ∃ x, (p x).1 = true :=
  (anyOf_spec xs p).trans ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨x,cover x,h⟩⟩

theorem every_iff [Enum A] (p : A → Check) :
    (every Enum.vals p).1 = true ↔ ∀ x, (p x).1 = true :=
  every_cover _ Enum.all _

theorem anyOf_iff [Enum A] (p : A → Check) :
    (anyOf Enum.vals p).1 = true ↔ ∃ x, (p x).1 = true :=
  anyOf_cover _ Enum.all _

theorem every_le (xs : List A) (p : A → Check) {b : Nat} (hp : ∀ x, (p x).2 ≤ b) :
    (every xs p).2 ≤ xs.length * (b + 1) := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    rw [every, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (hp x)) ih

theorem anyOf_le (xs : List A) (p : A → Check) {b : Nat} (hp : ∀ x, (p x).2 ≤ b) :
    (anyOf xs p).2 ≤ xs.length * (b + 1) := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    rw [anyOf, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (hp x)) ih

def vectorCheck [Enum A] (u v : A → Bool) : Check :=
  every Enum.vals (fun a => probe (u a = v a))

theorem vectorCheck_iff [Enum A] (u v : A → Bool) :
    (vectorCheck u v).1 = true ↔ u = v := by
  simp only [vectorCheck, every_iff, probe_iff]
  exact ⟨funext, congrFun⟩

theorem vectorCheck_le [Enum A] (u v : A → Bool) : (vectorCheck u v).2 ≤ size A * 2 :=
  every_le _ _ (b := 1) (fun _ => Nat.le_refl 1)

variable [DecidableEq I] {f : Formula I}

def actCheck (d : Holders I) (i : I) (x y : Row f) : Check :=
  conj (conj (probe (x.1.2 i = y.1.2 i))
      (vectorCheck (code (.stit i) x.1) (code (.stit i) y.1)))
    (conj (condCheck (probe (i = d.l)) (vectorCheck x.2.1 y.2.1))
      (condCheck (probe (i = d.r)) (vectorCheck x.2.2 y.2.2)))

theorem actCheck_iff (d : Holders I) (i : I) (x y : Row f) :
    (actCheck d i x y).1 = true ↔ Act d i x y := by
  simp only [actCheck, conj_iff, probe_iff, vectorCheck_iff, condCheck_iff,
    Act, action, Prod.mk.injEq]

def actBudget (c : Nat) := 1 + c * 2 + ((1 + c * 2) + (1 + c * 2))

theorem actCheck_le (d : Holders I) (i : I) (x y : Row f) :
    (actCheck d i x y).2 ≤ actBudget (size (Col f)) := by
  have mask (u v : Mask f) : (vectorCheck u v).2 ≤ size (Col f) * 2 :=
    Nat.le_trans (vectorCheck_le u v) (Nat.mul_le_mul_right 2 (grand f))
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (vectorCheck_le _ _))
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (mask _ _))
      (Nat.add_le_add (Nat.le_refl 1) (mask _ _)))


variable [Enum I]

def domCheck (d : Holders I) (a : Mode I) (x y : Row f) : Check :=
  match a with
  | .box => (true, 1)
  | .stit i => actCheck d i x y
  | .grand => every Enum.vals (fun i => actCheck d i x y)
  | .ought i => probe (y.1.2 i = true)

theorem domCheck_iff (d : Holders I) (a : Mode I) (x y : Row f) :
    (domCheck d a x y).1 = true ↔ Dom d a x y := by
  cases a <;> simp [domCheck, Dom, actCheck_iff, every_iff, probe_iff]

def domBudget (m c : Nat) := actBudget c + (m * (actBudget c + 1) + 1)

theorem domCheck_le (d : Holders I) (a : Mode I) (x y : Row f) :
    (domCheck d a x y).2 ≤ domBudget (size I) (size (Col f)) := by
  unfold domBudget
  cases a with
  | box | ought _ => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_left _ _)
  | stit i => exact Nat.le_trans (actCheck_le d i x y) (Nat.le_add_right _ _)
  | grand =>
    exact Nat.le_trans (Nat.le.step (every_le _ _ (fun i => actCheck_le d i x y)))
      (Nat.le_add_left _ _)

/-- Only an outer modal operator quantifies over targets. Each target check
    includes the guard for table membership and the relevant domain. -/
def testCheck (d : Holders I) (T : Table f) (x : Row f) (p : Formula I) : Check :=
  match p with
  | .modal a q =>
    agree (probe (readBit x (.modal a q)))
      (every Enum.vals (fun y =>
        condCheck (probe (T y = true)) (condCheck (domCheck d a x y) (probe (readBit y q)))))
  | q => probe (booleanTest x q)

theorem testCheck_iff (d : Holders I) (T : Table f) (x : Row f) (p : Formula I) :
    (testCheck d T x p).1 = true ↔ Test d T x p := by
  cases p <;> simp only [testCheck, Test, booleanTest, probe_iff, agree_iff,
    every_iff, condCheck_iff, domCheck_iff]

def testBudget (m c R : Nat) := 1 + R * (1 + (domBudget m c + 1) + 1)

theorem testCheck_le (d : Holders I) (T : Table f) (x : Row f) (p : Formula I) :
    (testCheck d T x p).2 ≤ testBudget (size I) (size (Col f)) (size (Row f)) := by
  cases p with
  | modal a q =>
    exact Nat.add_le_add (Nat.le_refl 1) (every_le _ _ (fun y =>
      Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add (domCheck_le d a x y) (Nat.le_refl 1))))
  | _ => exact Nat.le_add_right 1 _

/-- Exhaust all profiles, including the profiles discarded by the antecedent.
    Only one input profile is held fixed inside the witness scan. -/
def d2Check (d : Holders I) (T : Table f) : Check :=
  every Enum.vals (fun u : I → Row f =>
    condCheck (every Enum.vals (fun i => probe (T (u i) = true)))
      (anyOf Enum.vals (fun y => conj (probe (T y = true))
        (every Enum.vals (fun i => actCheck d i (u i) y)))))

theorem d2Check_iff (d : Holders I) (T : Table f) :
    (d2Check d T).1 = true ↔ ∀ u : I → Row f, (∀ i, T (u i) = true) →
      ∃ y, T y = true ∧ ∀ i, Act d i (u i) y := by
  simp only [d2Check, every_iff, condCheck_iff, anyOf_iff, conj_iff, probe_iff, actCheck_iff]

def d2Budget (m c R P : Nat) := P * (m * 2 + R * (1 + m * (actBudget c + 1) + 1) + 1)

theorem d2Check_le (d : Holders I) (T : Table f) :
    (d2Check d T).2 ≤ d2Budget (size I) (size (Col f)) (size (Row f)) (size (I → Row f)) := by
  exact every_le _ _ (fun u : I → Row f =>
    Nat.add_le_add (every_le _ _ (b := 1) (fun _ => Nat.le_refl 1))
      (anyOf_le _ _ (fun y => Nat.add_le_add (Nat.le_refl 1)
          (every_le _ _ (fun i => actCheck_le d i (u i) y)))))

def permitCheck (T : Table f) : Check :=
  every Enum.vals (fun i : I =>
    anyOf Enum.vals (fun x => conj (probe (T x = true)) (probe (x.1.2 i = true))))

theorem permitCheck_iff (T : Table f) :
    (permitCheck T).1 = true ↔ ∀ i : I, ∃ x, T x = true ∧ x.1.2 i = true := by
  simp only [permitCheck, every_iff, anyOf_iff, conj_iff, probe_iff]

def goodCheck (d : Holders I) (T : Table f) : Check :=
  conj (permitCheck T) (conj (d2Check d T)
    (every Enum.vals (fun x => condCheck (probe (T x = true))
      (every Enum.vals (fun j : Col f => testCheck d T x j.val)))))

theorem goodCheck_iff (d : Holders I) (T : Table f) :
    (goodCheck d T).1 = true ↔ Good d T := by
  simp only [Good, goodCheck, conj_iff, permitCheck_iff, d2Check_iff, every_iff,
    condCheck_iff, probe_iff, testCheck_iff]

def goodBudget (m c R P : Nat) :=
  m * (R * (2 + 1) + 1) + (d2Budget m c R P + R * (1 + c * (testBudget m c R + 1) + 1))

theorem goodCheck_le (d : Holders I) (T : Table f) :
    (goodCheck d T).2 ≤ goodBudget (size I) (size (Col f)) (size (Row f)) (size (I → Row f)) := by
  have h : (permitCheck T).2 ≤ size I * (size (Row f) * (2 + 1) + 1) := by
    exact every_le _ _ (fun _ => anyOf_le _ _ (fun _ => Nat.le_refl 2))
  exact Nat.add_le_add h (Nat.add_le_add (d2Check_le d T)
    (every_le _ _ (fun x => Nat.add_le_add (Nat.le_refl 1)
      (every_le _ _ (fun j : Col f => testCheck_le d T x j.val)))))


/-- Selection with a dependent result. The proof used in the cons cell is
    erased. It does not rerun the check for the subtype membership field. -/
def measuredSelect (P : A → Prop) (q : A → Check) (ok : ∀ x, (q x).1 = true ↔ P x) :
    List A → List (Subtype P) × Nat
  | [] => ([],0)
  | x :: xs =>
    let a := q x
    let t := measuredSelect P q ok xs
    let ys := if h : a.1 = true then (⟨x,(ok x).mp h⟩ : Subtype P) :: t.1 else t.1
    (ys,(a.2 + 1) + t.2)

theorem measuredSelect_eq (P : A → Prop) [DecidablePred P] (q : A → Check)
    (ok : ∀ x, (q x).1 = true ↔ P x) (xs : List A) :
    (measuredSelect P q ok xs).1 = Enum.select P xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [measuredSelect,Enum.select]
    by_cases h : P x
    · simp only [dif_pos h, dif_pos ((ok x).mpr h), ih]
    · simp only [dif_neg h, dif_neg (mt (ok x).mp h), ih]

theorem measuredSelect_le (P : A → Prop) (q : A → Check)
    (ok : ∀ x, (q x).1 = true ↔ P x) (xs : List A) {b : Nat} (hp : ∀ x, (q x).2 ≤ b) :
    (measuredSelect P q ok xs).2 ≤ xs.length * (b + 1) := by
  induction xs with
  | nil => simp [measuredSelect]
  | cons x xs ih =>
    rw [measuredSelect, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (hp x)) ih

def validPair (d : Holders I) (z : Table f × Row f) : Check :=
  conj (goodCheck d z.1) (probe (z.1 z.2 = true))

theorem validPair_iff (d : Holders I) (z : Table f × Row f) :
    (validPair d z).1 = true ↔ Good d z.1 ∧ z.1 z.2 = true := by
  rw [validPair,conj_iff,goodCheck_iff,probe_iff]

def pointList (d : Holders I) (f : Formula I) : List (Point d f) × Nat :=
  measuredSelect (fun z : Table f × Row f => Good d z.1 ∧ z.1 z.2 = true)
    (validPair d) (validPair_iff d) Enum.vals

theorem pointList_eq (d : Holders I) (f : Formula I) : (pointList d f).1 = points d f := by
  unfold pointList
  rw [measuredSelect_eq]
  rfl

theorem pointList_le (d : Holders I) (f : Formula I) :
    (pointList d f).2 ≤ (2 ^ size (Row f) * size (Row f)) *
      (goodBudget (size I) (size (Col f)) (size (Row f)) (size (I → Row f)) + 2) := by
  rw [← tables, ← product]
  exact measuredSelect_le _ _ _ _ (fun z => Nat.succ_le_succ (goodCheck_le d z.1))

variable {d : Holders I}

def sameCheck (x y : Point d f) : Check := vectorCheck x.val.1 y.val.1

theorem sameCheck_iff (x y : Point d f) :
    (sameCheck x y).1 = true ↔ (cells d f).same x y := vectorCheck_iff _ _

theorem sameCheck_le (x y : Point d f) : (sameCheck x y).2 ≤ size (Row f) * 2 :=
  vectorCheck_le _ _

def rowCheck (x y : Row f) : Check :=
  conj (conj (vectorCheck x.1.1 y.1.1) (vectorCheck x.1.2 y.1.2))
    (conj (vectorCheck x.2.1 y.2.1) (vectorCheck x.2.2 y.2.2))

theorem rowCheck_iff (x y : Row f) : (rowCheck x y).1 = true ↔ x = y := by
  rcases x with ⟨⟨_,_⟩,_,_⟩
  rcases y with ⟨⟨_,_⟩,_,_⟩
  simp only [rowCheck, conj_iff, vectorCheck_iff, Prod.mk.injEq]

theorem rowCheck_le (x y : Row f) :
    (rowCheck x y).2 ≤ (size (Col f) * 2 + size I * 2) +
      (size (Col f) * 2 + size (Col f) * 2) := by
  have mask (u v : Mask f) : (vectorCheck u v).2 ≤ size (Col f) * 2 :=
    Nat.le_trans (vectorCheck_le u v) (Nat.mul_le_mul_right 2 (grand f))
  exact Nat.add_le_add (Nat.add_le_add (vectorCheck_le _ _) (vectorCheck_le _ _))
    (Nat.add_le_add (mask _ _) (mask _ _))

def eqCheck (x y : Point d f) : Check := conj (sameCheck x y) (rowCheck x.val.2 y.val.2)

theorem eqCheck_iff (x y : Point d f) : (eqCheck x y).1 = true ↔ x = y := by
  rw [eqCheck,conj_iff,sameCheck_iff,rowCheck_iff]
  exact ⟨fun h => Subtype.eq (Prod.ext h.1 h.2), fun e => e ▸ ⟨rfl,rfl⟩⟩

def passCheck (j : Col f) (x : Point d f) : Check := probe (Discharge x.val.2 j.val)

theorem passCheck_iff (j : Col f) (x : Point d f) :
    (passCheck j x).1 = true ↔ pass j x := probe_iff _

theorem passCheck_le (j : Col f) (x : Point d f) : (passCheck j x).2 ≤ 1 := Nat.le_refl 1

def bitCheck (x : Point d f) : Check := probe (readBit x.val.2 f)

theorem bitCheck_iff (x : Point d f) : (bitCheck x).1 = true ↔ readBit x.val.2 f :=
  probe_iff _

theorem bitCheck_le (x : Point d f) : (bitCheck x).2 ≤ 1 := Nat.le_refl 1

def coherentCheck (x y : Point d f) : Check :=
  every Enum.vals (fun j : Col f => probe (Link x.val.2 y.val.2 j.val))

theorem coherentCheck_iff (x y : Point d f) :
    (coherentCheck x y).1 = true ↔ Coherent x y := by
  simp only [coherentCheck, Coherent, every_iff, probe_iff]

theorem coherentCheck_le (x y : Point d f) : (coherentCheck x y).2 ≤ size (Col f) * 2 :=
  every_le _ _ (b := 1) (fun _ => Nat.le_refl 1)

def jointCheck (x y : Point d f) : Check :=
  conj (sameCheck x y) (every Enum.vals (fun i => actCheck d i x.val.2 y.val.2))

theorem jointCheck_iff (x y : Point d f) :
    (jointCheck x y).1 = true ↔ (cells d f).joint x y := by
  simp only [jointCheck, conj_iff, sameCheck_iff, every_iff, actCheck_iff]
  exact Iff.rfl

theorem jointCheck_le (x y : Point d f) :
    (jointCheck x y).2 ≤ size (Row f) * 2 + size I * (actBudget (size (Col f)) + 1) :=
  Nat.add_le_add (sameCheck_le x y) (every_le _ _ (fun i => actCheck_le d i x.val.2 y.val.2))

/-- The same complete list is reused twice. Replacing it by the current
    survivors would change the universal quantifier of MaxEdge. -/
def edgeCheck (xs : List (Point d f)) (x y : Point d f) : Check :=
  conj (coherentCheck x y) (every xs (fun z => condCheck (sameCheck y z)
    (anyOf xs (fun w => conj (jointCheck x w) (coherentCheck w z)))))

theorem edgeCheck_iff (xs : List (Point d f)) (cover : ∀ z, z ∈ xs) (x y : Point d f) :
    (edgeCheck xs x y).1 = true ↔ edge d f x y := by
  simp only [edgeCheck, edge, Cells.MaxEdge, conj_iff, coherentCheck_iff,
    every_cover xs cover, condCheck_iff, sameCheck_iff, anyOf_cover xs cover, jointCheck_iff]

def edgeBudget (m c R L : Nat) :=
  c * 2 + L * (R * 2 + L * (R * 2 + m * (actBudget c + 1) + c * 2 + 1) + 1)

theorem edgeCheck_le (xs : List (Point d f)) (x y : Point d f) :
    (edgeCheck xs x y).2 ≤ edgeBudget (size I) (size (Col f)) (size (Row f)) xs.length := by
  exact Nat.add_le_add (coherentCheck_le x y) (every_le _ _ (fun z =>
    Nat.add_le_add (sameCheck_le y z) (anyOf_le _ _ (fun w =>
      Nat.add_le_add (jointCheck_le x w) (coherentCheck_le w z)))))


theorem eqCheck_le (x y : Point d f) :
    (eqCheck x y).2 ≤ size (Row f) * 2 + ((size (Col f) * 2 + size I * 2) +
      (size (Col f) * 2 + size (Col f) * 2)) :=
  Nat.add_le_add (sameCheck_le x y) (rowCheck_le _ _)

/- Uniform polynomial envelopes for composition with deletion and reachability.
   All inequalities count occurrences, even for lists with duplicate entries. -/
variable {N m c R P L a b k : Nat}

theorem base (ha : a ≤ N) : a ≤ N ^ 1 := by rw [Nat.pow_one]; exact ha

theorem feed (ha : a ≤ N) (hb : b ≤ N ^ k) : a * b ≤ N ^ (k+1) := by
  rw [Nat.pow_succ,Nat.mul_comm a b]
  exact Nat.mul_le_mul hb ha

theorem boost (l : Nat) (h : 2 ≤ N) (ha : a ≤ N ^ k) (le : k ≤ l) :
    a ≤ N ^ l :=
  Nat.le_trans ha (Nat.pow_le_pow_right (by omega) le)

theorem combine (h : 2 ≤ N) (ha : a ≤ N ^ k) (hb : b ≤ N ^ k) :
    a + b ≤ N ^ (k+1) := by
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add ha hb)
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem constCap (k : Nat) (h : 2 ≤ N) (ha : a ≤ 2 ^ k) : a ≤ N ^ k :=
  Nat.le_trans ha (Nat.pow_le_pow_left h k)

theorem actBudget_pow (h : 2 ≤ N) (hc : c ≤ N) : actBudget c + 1 ≤ N ^ 4 := by
  have h3 : 8 ≤ N ^ 3 := Nat.pow_le_pow_left h 3
  have t := feed (Nat.le_refl N) h3
  unfold actBudget
  refine Nat.le_trans ?_ t
  omega

theorem domBudget_pow (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) :
    domBudget m c + 3 ≤ N ^ 6 := by
  have act := actBudget_pow h hc
  have t := combine h (combine h act (constCap 4 h (by decide : 3 ≤ 2 ^ 4))) (feed hm act)
  unfold domBudget
  refine Nat.le_trans ?_ t
  omega

theorem testBudget_pow (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) (hr : R ≤ N) :
    testBudget m c R + 1 ≤ N ^ 8 := by
  have t := combine h (feed hr (domBudget_pow h hm hc)) (constCap 7 h (by decide : 2 ≤ 2 ^ 7))
  rw [testBudget,show 1 + (domBudget m c + 1) + 1 = domBudget m c + 3 by omega]
  refine Nat.le_trans ?_ t
  omega

theorem d2Budget_pow (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) (hr : R ≤ N) (hp : P ≤ N) :
    d2Budget m c R P ≤ N ^ 9 := by
  have join := combine h (feed hm (actBudget_pow h hc)) (constCap 5 h (by decide : 2 ≤ 2 ^ 5))
  have inputs := combine h (feed hm (base h)) (constCap 2 h (by decide : 1 ≤ 2 ^ 2))
  have inner := combine h (boost 7 h inputs (by decide)) (feed hr join)
  unfold d2Budget
  apply feed hp
  rw [show 1 + m * (actBudget c + 1) + 1 = m * (actBudget c + 1) + 2 by omega]
  refine Nat.le_trans ?_ inner
  omega

theorem goodBudget_pow (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) (hr : R ≤ N) (hp : P ≤ N) :
    goodBudget m c R P + 2 ≤ N ^ 13 := by
  have permit := feed hm (combine h (feed hr (constCap 2 h (by decide : 2+1 ≤ 2 ^ 2)))
    (constCap 3 h (by decide : 1 ≤ 2 ^ 3)))
  have left := combine h permit (constCap 5 h (by decide : 2 ≤ 2 ^ 5))
  have modal := feed hr (combine h (feed hc (testBudget_pow h hm hc hr))
    (constCap 9 h (by decide : 2 ≤ 2 ^ 9)))
  have right := combine h (boost 11 h (d2Budget_pow h hm hc hr hp) (by decide)) modal
  have t := combine h (boost 12 h left (by decide)) right
  rw [goodBudget, show 1 + c * (testBudget m c R + 1) + 1 = c * (testBudget m c R + 1) + 2 by omega]
  refine Nat.le_trans ?_ t
  omega

theorem edgeBudget_pow (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) (hr : R ≤ N) (hl : L ≤ N) :
    edgeBudget m c R L ≤ N ^ 16 := by
  have same := feed hr (base h)
  have coh := feed hc (base h)
  have joint := combine h (boost 5 h same (by decide)) (feed hm (actBudget_pow h hc))
  have pair := combine h joint (boost 6 h coh (by decide))
  have one := base (Nat.le_trans (by decide : 1 ≤ 2) h)
  have witness := feed hl (combine h pair (boost 7 h one (by decide)))
  have target := combine h (boost 9 h same (by decide)) witness
  have allTargets := feed hl (combine h target (boost 10 h one (by decide)))
  exact boost 16 h (combine h (boost 12 h coh (by decide)) allTargets) (by decide)

theorem sameCheck_pow (x y : Point d f) (h : 2 ≤ N) (hr : size (Row f) ≤ N) :
    (sameCheck x y).2 ≤ N ^ 2 :=
  Nat.le_trans (sameCheck_le x y) (feed hr (base h))

theorem eqCheck_pow (x y : Point d f) (h : 2 ≤ N) (hm : size I ≤ N)
    (hc : size (Col f) ≤ N) (hr : size (Row f) ≤ N) :
    (eqCheck x y).2 ≤ N ^ 6 := by
  have sh := feed hr (base h)
  have ch := feed hc (base h)
  have row := combine h (combine h ch (feed hm (base h))) (combine h ch ch)
  exact Nat.le_trans (eqCheck_le x y)
    (boost 6 h (combine h (boost 4 h sh (by decide)) row) (by decide))

theorem edgeCheck_pow (xs : List (Point d f)) (x y : Point d f) (h : 2 ≤ N)
    (hm : size I ≤ N) (hc : size (Col f) ≤ N) (hr : size (Row f) ≤ N) (hl : xs.length ≤ N) :
    (edgeCheck xs x y).2 ≤ N ^ 16 :=
  Nat.le_trans (edgeCheck_le xs x y) (edgeBudget_pow h hm hc hr hl)

theorem pointList_pow (d : Holders I) (f : Formula I) (h : 2 ≤ N)
    (hm : size I ≤ N) (hc : size (Col f) ≤ N) (hr : size (Row f) ≤ N)
    (hp : size (I → Row f) ≤ N) (hb : 2 ^ size (Row f) * size (Row f) ≤ N) :
    (pointList d f).2 ≤ N ^ 20 :=
  Nat.le_trans (pointList_le d f) (boost 20 h (feed hb (goodBudget_pow h hm hc hr hp)) (by decide))

end Foundations.Tableau.LocalCost


namespace Foundations.Tableau.LocalCost.Storage

open Agency Bound
attribute [local instance] columnEnum Enum.eqDec readDec linkDec dischargeDec booleanDec
variable {A B C D E I : Type} {n k N : Nat}

/-- A singly linked list of updates with its length in the type. -/
abbrev Tape (A B : Type) (n : Nat) := {xs : List (A × B) // xs.length = n}

def push (a : A) (b : B) (t : Tape A B n) : Tape A B (n+1) :=
  ⟨(a,b) :: t.val, by rw [List.length_cons,t.property]⟩

def tapes [Enum B] : (xs : List A) → List (Tape A B xs.length)
  | [] => [⟨[],rfl⟩]
  | a :: xs => Enum.cross (push a) Enum.vals (tapes xs)

def decode [DecidableEq A] [Inhabited B] : List (A × B) → A → B
  | [], _ => default
  | (a,b) :: xs, i => if i = a then b else decode xs i

theorem cross_map (g : A → B → C) (p : C → D) (g' : A → E → D) (q : B → E)
    (h : ∀ a b, p (g a b) = g' a (q b)) (xs : List A) (ys : List B) :
    (Enum.cross g xs ys).map p = Enum.cross g' xs (ys.map q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : p ∘ g a = g' a ∘ q := funext (h a)
    rw [Enum.cross, Enum.cross, List.map_append, ih, List.map_map, List.map_map, eq]

theorem tapes_exact [DecidableEq A] [Enum B] [Inhabited B] (xs : List A) :
    (tapes (B := B) xs).map (fun t => decode t.val) = Enum.assignments xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tapes, Enum.assignments, ← ih]
    exact cross_map (push (n := xs.length) a) (fun t => decode t.val)
      (fun (b : B) (g : A → B) (i : A) => if i = a then b else g i)
      (fun t => decode t.val) (by intros; rfl) _ _

theorem represented [DecidableEq A] [Enum A] [Enum B] [Inhabited B] (u : A → B) :
    ∃ t : Tape A B (size A), t ∈ tapes Enum.vals ∧ decode t.val = u := by
  have h : u ∈ Enum.assignments Enum.vals := Enum.all u
  rw [← tapes_exact] at h
  exact List.mem_map.mp h

/-- An eager implementation. All suffixes are scanned, but only the first
    matching entry contributes its value. This also handles duplicate keys. -/
def fetch [Inhabited B] (eq : A → A → Check) (i : A) : List (A × B) → B × Nat
  | [] => (default,0)
  | (a,b) :: xs =>
    let hit := eq i a
    let t := fetch eq i xs
    (if hit.1 then b else t.1, (hit.2 + 1) + t.2)

theorem fetch_eq [DecidableEq A] [Inhabited B] (eq : A → A → Check)
    (he : ∀ x y, (eq x y).1 = true ↔ x = y) (i : A) (xs : List (A × B)) :
    (fetch eq i xs).1 = decode xs i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | mk a b => simp only [fetch, decode, ih, he]

theorem fetch_le [Inhabited B] (eq : A → A → Check)
    (he : ∀ x y, (eq x y).2 ≤ k) (i : A) (xs : List (A × B)) :
    (fetch eq i xs).2 ≤ xs.length * (k + 1) := by
  induction xs with
  | nil => simp [fetch]
  | cons p xs ih =>
    cases p with
    | mk a b =>
      rw [fetch, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * _)]
      exact Nat.add_le_add (Nat.succ_le_succ (he i a)) ih

def simple [DecidableEq A] (x y : A) : Check := probe (x = y)

theorem simple_eq [DecidableEq A] [Inhabited B] (i : A) (t : Tape A B n) :
    (fetch simple i t.val).1 = decode t.val i :=
  fetch_eq _ (fun _ _ => probe_iff _) _ _

theorem simple_le [DecidableEq A] [Inhabited B] (i : A) (t : Tape A B n) :
    (fetch simple i t.val).2 ≤ n * 2 := by
  have h := fetch_le (k := 1) simple (fun _ _ => Nat.le_refl 1) i t.val
  rw [t.property] at h
  exact h

variable [DecidableEq I] {f : Formula I}

abbrev StoredBits (f : Formula I) [DecidableEq I] := Tape (Col f) Bool (size (Col f))

def readAt (t : StoredBits f) (p : Formula I) : Check :=
  anyOf Enum.vals (fun j : Col f => conj (probe (j.val = p)) (fetch simple j t.val))

theorem readAt_iff (x : Row f) (t : StoredBits f) (h : decode t.val = x.1.1)
    (p : Formula I) : (readAt t p).1 = true ↔ readBit x p := by
  simp only [readAt,anyOf_iff,conj_iff,probe_iff,simple_eq _ t,h]
  unfold readBit
  constructor
  · rintro ⟨⟨p',hp'⟩,e,hb⟩
    change p' = p at e
    subst p'
    rw [dif_pos hp']
    exact hb
  · intro hb
    split at hb
    · rename_i hp
      exact ⟨⟨p,hp⟩, rfl, hb⟩
    · contradiction

def readBudget (c : Nat) := c * (1 + c * 2 + 1)

theorem readAt_le (t : StoredBits f) (p : Formula I) :
    (readAt t p).2 ≤ readBudget (size (Col f)) :=
  anyOf_le _ _ (fun j => Nat.add_le_add (Nat.le_refl 1) (simple_le j t))


def disj (p q : Check) : Check := (p.1 || q.1, p.2 + q.2)
def negated (p : Check) : Check := (!p.1,p.2)

theorem disj_iff (p q : Check) : (disj p q).1 = true ↔ p.1 = true ∨ q.1 = true := by
  simp only [disj,Bool.or_eq_true]

theorem negated_iff (p : Check) : (negated p).1 = true ↔ ¬ p.1 = true := by
  simp [negated]

def localAt (t : StoredBits f) : Formula I → Check
  | .neg p => agree (readAt t (.neg p)) (negated (readAt t p))
  | .both p q => agree (readAt t (.both p q)) (conj (readAt t p) (readAt t q))
  | _ => (true,1)

def linkAt (s t : StoredBits f) : Formula I → Check
  | .next p => agree (readAt s (.next p)) (readAt t p)
  | .untilF p q => agree (readAt s (.untilF p q))
      (disj (readAt s p) (conj (readAt s q) (readAt t (.untilF p q))))
  | _ => (true,1)

def dischargeAt (s : StoredBits f) : Formula I → Check
  | .untilF p q => disj (negated (readAt s (.untilF p q))) (readAt s p)
  | _ => (true,1)

theorem localAt_iff (x : Row f) (s : StoredBits f) (hs : decode s.val = x.1.1)
    (p : Formula I) : (localAt s p).1 = true ↔ booleanTest x p := by
  cases p <;> simp only [localAt, booleanTest, agree_iff, negated_iff, conj_iff,
    readAt_iff x s hs, eq_self, iff_self]

theorem linkAt_iff (x y : Row f) (s t : StoredBits f) (hs : decode s.val = x.1.1)
    (ht : decode t.val = y.1.1) (p : Formula I) : (linkAt s t p).1 = true ↔ Link x y p := by
  cases p <;> simp only [linkAt, Link, agree_iff, disj_iff, conj_iff, readAt_iff x s hs,
    readAt_iff y t ht, eq_self, iff_self]

theorem dischargeAt_iff (x : Row f) (s : StoredBits f) (hs : decode s.val = x.1.1)
    (p : Formula I) : (dischargeAt s p).1 = true ↔ Discharge x p := by
  cases p <;> simp only [dischargeAt, Discharge, negated_iff, disj_iff, readAt_iff x s hs,
    eq_self, iff_self]

theorem localAt_le (s : StoredBits f) (p : Formula I) :
    (localAt s p).2 ≤ 3 * readBudget (size (Col f)) + 1 := by
  cases p with
  | neg a =>
    have h := readAt_le s (.neg a)
    have k := readAt_le s a
    simp only [localAt,agree,negated]
    omega
  | both a b =>
    have h := readAt_le s (.both a b)
    have k := readAt_le s a
    have l := readAt_le s b
    simp only [localAt,agree,conj]
    omega
  | _ => exact Nat.le_add_left 1 _

theorem linkAt_le (s t : StoredBits f) (p : Formula I) :
    (linkAt s t p).2 ≤ 4 * readBudget (size (Col f)) + 1 := by
  cases p with
  | next a =>
    have h := readAt_le s (.next a)
    have k := readAt_le t a
    simp only [linkAt,agree]
    omega
  | untilF a b =>
    have h := readAt_le s (.untilF a b)
    have k := readAt_le s a
    have l := readAt_le s b
    have g := readAt_le t (.untilF a b)
    simp only [linkAt,agree,disj,conj]
    omega
  | _ => exact Nat.le_add_left 1 _

theorem dischargeAt_le (s : StoredBits f) (p : Formula I) :
    (dischargeAt s p).2 ≤ 2 * readBudget (size (Col f)) + 1 := by
  cases p with
  | untilF a b =>
    have h := readAt_le s (.untilF a b)
    have k := readAt_le s a
    simp only [dischargeAt,disj,negated]
    omega
  | _ => exact Nat.le_add_left 1 _

theorem readBudget_pow {c : Nat} (h : 2 ≤ N) (hc : c ≤ N) : readBudget c ≤ N ^ 4 := by
  rw [readBudget, show 1 + c * 2 + 1 = c * 2 + 2 by omega]
  exact feed hc (combine h (feed hc (base h)) (constCap 2 h (by decide)))

theorem formulaBudget_pow {c : Nat} (h : 2 ≤ N) (hc : c ≤ N) :
    4 * readBudget c + 1 ≤ N ^ 7 := by
  have hc4 : 4 * readBudget c ≤ N ^ 6 := by
    rw [show (6 : Nat) = 2 + 4 by decide, Nat.pow_add]
    exact Nat.mul_le_mul (constCap 2 h (by decide)) (readBudget_pow h hc)
  exact combine h hc4 (constCap 6 h (by decide))

variable [Enum I]

abbrev StoredTable (f : Formula I) [DecidableEq I] [Enum I] :=
  Tape (Row f) Bool (size (Row f))

def tableAt (t : StoredTable f) (x : Row f) : Check := fetch rowCheck x t.val

theorem tableAt_eq (T : Table f) (t : StoredTable f) (ht : decode t.val = T) (x : Row f) :
    (tableAt t x).1 = T x := by
  rw [tableAt,fetch_eq _ rowCheck_iff,ht]

def tableBudget (m c R : Nat) := R * ((c * 2 + m * 2) + (c * 2 + c * 2) + 1)

theorem tableAt_le (t : StoredTable f) (x : Row f) :
    (tableAt t x).2 ≤ tableBudget (size I) (size (Col f)) (size (Row f)) := by
  have h := fetch_le rowCheck rowCheck_le x t.val
  rw [t.property] at h
  exact h

theorem tableBudget_pow {m c R : Nat} (h : 2 ≤ N) (hm : m ≤ N) (hc : c ≤ N) (hr : R ≤ N) :
    tableBudget m c R ≤ N ^ 6 := by
  have ch := feed hc (base h)
  have row := combine h (combine h ch (feed hm (base h))) (combine h ch ch)
  exact feed hr (combine h row (constCap 4 h (by decide)))

end Foundations.Tableau.LocalCost.Storage


namespace Foundations.Tableau.LocalCost.Storage

open Agency Bound
attribute [local instance] columnEnum Enum.eqDec
variable {A B C D I : Type} {N n : Nat}

def asKeys (q : C → A) (xs : List (C × B)) := xs.map (fun z => (q z.1,z.2))

theorem tapes_rename [DecidableEq A] [Enum B] [Inhabited B] (q : C → A) (xs : List C) :
    (tapes (B := B) xs).map (fun t => decode (asKeys q t.val)) =
      Enum.assignments (xs.map q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tapes, List.map_cons, Enum.assignments, ← ih]
    exact cross_map (push (n := xs.length) a) (fun t => decode (asKeys q t.val))
      (fun (b : B) (g : A → B) (i : A) => if i = q a then b else g i)
      (fun t => decode (asKeys q t.val)) (by intros; rfl) _ _

theorem fetch_rename [DecidableEq A] [Inhabited B] (q : C → A) (eq : C → C → Check)
    (he : ∀ x y, (eq x y).1 = true ↔ q x = q y) (i : C) (xs : List (C × B)) :
    (fetch eq i xs).1 = decode (asKeys q xs) (q i) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | mk a b =>
      change (fetch eq i ((a,b) :: xs)).1 = decode ((q a,b) :: asKeys q xs) (q i)
      simp only [fetch,decode,ih,he]

theorem product_map (p : A → B) (q : C → D) (xs : List A) (ys : List C) :
    (Enum.cross Prod.mk xs ys).map (fun z => (p z.1,q z.2)) =
      Enum.cross Prod.mk (xs.map p) (ys.map q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Enum.cross, List.map_cons, Enum.cross, List.map_append, ih, List.map_map, List.map_map]
    rfl

abbrev Vector (A : Type) [Enum A] := Tape A Bool (size A)

def packedEq [Enum A] [DecidableEq A] (u v : Vector A) : Check :=
  every Enum.vals (fun i => agree (fetch simple i u.val) (fetch simple i v.val))

theorem packedEq_iff [Enum A] [DecidableEq A] (u v : Vector A) :
    (packedEq u v).1 = true ↔ decode u.val = decode v.val := by
  simp only [packedEq,every_iff,agree_iff,simple_eq _ u,simple_eq _ v,← Bool.eq_iff_iff]
  exact ⟨funext,congrFun⟩

def vectorBudget (a : Nat) := a * (a * 2 + a * 2 + 1)

theorem packedEq_le [Enum A] [DecidableEq A] (u v : Vector A) :
    (packedEq u v).2 ≤ vectorBudget (size A) :=
  every_le _ _ (fun i => Nat.add_le_add (simple_le i u) (simple_le i v))

theorem vectorBudget_pow {a : Nat} (h : 2 ≤ N) (ha : a ≤ N) :
    vectorBudget a ≤ N ^ 5 :=
  feed ha (combine h (combine h (feed ha (base h)) (feed ha (base h))) (constCap 3 h (by decide)))

abbrev PackedRow (f : Formula I) [DecidableEq I] [Enum I] :=
  (Vector (Col f) × Vector I) × (Vector (Grand f) × Vector (Grand f))

variable [DecidableEq I] [Enum I] {f : Formula I}

def expand (r : PackedRow f) : Row f :=
  ((decode r.1.1.val,decode r.1.2.val),decode r.2.1.val,decode r.2.2.val)

def packedRows (f : Formula I) : List (PackedRow f) :=
  Enum.cross Prod.mk
    (Enum.cross Prod.mk (tapes Enum.vals) (tapes Enum.vals))
    (Enum.cross Prod.mk (tapes Enum.vals) (tapes Enum.vals))

theorem packedRows_eq (f : Formula I) :
    (packedRows f).map expand = (Enum.vals (A := Row f)) := by
  let bit := fun t : Vector (Col f) => decode t.val
  let perm := fun t : Vector I => decode t.val
  let mask := fun t : Vector (Grand f) => decode t.val
  let basic := fun z : Vector (Col f) × Vector I => (bit z.1,perm z.2)
  let extra := fun z : Vector (Grand f) × Vector (Grand f) => (mask z.1,mask z.2)
  change (packedRows f).map (fun r => (basic r.1,extra r.2)) = _
  rw [packedRows,product_map basic extra]
  dsimp only [basic,extra]
  rw [product_map bit perm,product_map mask mask]
  dsimp only [bit,perm,mask]
  erw [tapes_exact (B := Bool) (Enum.vals (A := Col f)),
    tapes_exact (B := Bool) (Enum.vals (A := I)),
    tapes_exact (B := Bool) (Enum.vals (A := Grand f))]
  rfl

theorem packedRows_length (f : Formula I) : (packedRows f).length = size (Row f) := by
  rw [← List.length_map _ expand,packedRows_eq]; rfl

def packedRowEq (x y : PackedRow f) : Check :=
  conj (conj (packedEq x.1.1 y.1.1) (packedEq x.1.2 y.1.2))
    (conj (packedEq x.2.1 y.2.1) (packedEq x.2.2 y.2.2))

theorem packedRowEq_iff (x y : PackedRow f) :
    (packedRowEq x y).1 = true ↔ expand x = expand y := by
  simp only [packedRowEq,conj_iff,packedEq_iff,expand,Prod.mk.injEq]

theorem packedRowEq_pow (x y : PackedRow f) (h : 2 ≤ N) (hm : size I ≤ N)
    (hc : size (Col f) ≤ N) : (packedRowEq x y).2 ≤ N ^ 7 := by
  have hg := Nat.le_trans (grand f) hc
  have comp {A : Type} [Enum A] [DecidableEq A] (u v : Vector A) (ha : size A ≤ N) :
      (packedEq u v).2 ≤ N ^ 5 := Nat.le_trans (packedEq_le u v) (vectorBudget_pow h ha)
  exact combine h (combine h (comp x.1.1 y.1.1 hc) (comp x.1.2 y.1.2 hm))
    (combine h (comp x.2.1 y.2.1 hg) (comp x.2.2 y.2.2 hg))

abbrev PackedTable (f : Formula I) [DecidableEq I] [Enum I] :=
  Tape (PackedRow f) Bool (packedRows f).length

def unpack (t : PackedTable f) : Table f := decode (asKeys expand t.val)

theorem packedTables_eq (f : Formula I) :
    (tapes (packedRows f)).map unpack = (Enum.vals (A := Table f)) := by
  unfold unpack
  rw [tapes_rename,packedRows_eq]
  rfl

def lookupAt (t : PackedTable f) (x : PackedRow f) : Check := fetch packedRowEq x t.val

theorem lookupAt_eq (t : PackedTable f) (x : PackedRow f) :
    (lookupAt t x).1 = unpack t (expand x) :=
  fetch_rename expand packedRowEq packedRowEq_iff x t.val

theorem lookupAt_pow (t : PackedTable f) (x : PackedRow f) (h : 2 ≤ N)
    (hm : size I ≤ N) (hc : size (Col f) ≤ N) (hr : size (Row f) ≤ N) :
    (lookupAt t x).2 ≤ N ^ 9 := by
  have cost := fetch_le packedRowEq (fun x y => packedRowEq_pow (f := f) x y h hm hc) x t.val
  have short := Nat.le_trans (Nat.le_of_eq (t.property.trans (packedRows_length f))) hr
  exact Nat.le_trans cost (feed short (combine h (Nat.le_refl _) (constCap 7 h (by decide))))

end Foundations.Tableau.LocalCost.Storage


namespace Foundations.Tableau.LocalCost.Generation

open Bound Storage
variable {A B C : Type} {b n N : Nat}

def emit (g : A → B) : List A → List B × Nat
  | [] => ([],0)
  | x :: xs =>
    let t := emit g xs
    (g x :: t.1,t.2 + 1)

theorem emit_exact (g : A → B) (xs : List A) :
    emit g xs = (xs.map g,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [emit,ih]; rfl

/-- Charge each outer item and both visits to each product cell, first
    while mapping and again while copying the left side of append. -/
def productRun (g : A → B → C) : List A → List B → List C × Nat
  | [], _ => ([],0)
  | x :: xs, ys =>
    let row := emit (g x) ys
    let tail := productRun g xs ys
    (row.1 ++ tail.1,tail.2 + (1 + row.2 + row.2))

theorem productRun_exact (g : A → B → C) (xs : List A) (ys : List B) :
    productRun g xs ys =
      (Enum.cross g xs ys, xs.length * (1 + ys.length + ys.length)) := by
  induction xs with
  | nil => simp [productRun,Enum.cross]
  | cons x xs ih =>
    rw [productRun,emit_exact,ih,Enum.cross,List.length_cons,Nat.succ_mul]

theorem productRun_pow (g : A → B → C) (xs : List A) (ys : List B) (h : 2 ≤ N)
    (hx : xs.length ≤ N) (hy : ys.length ≤ N) :
    (productRun g xs ys).2 ≤ N ^ 4 := by
  rw [productRun_exact]
  exact feed hx (combine h (combine h (constCap 1 h (by decide)) (base hy))
    (boost 2 h (base hy) (by decide)))

def charge (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => charge b n + (1 + b * (1 + b ^ n + b ^ n))

def assignRun [DecidableEq A] [Enum B] [Inhabited B] : List A → List (A → B) × Nat
  | [] => ([fun _ => default],1)
  | a :: xs =>
    let prev := assignRun xs
    let curr := productRun (fun b f i => if i = a then b else f i) Enum.vals prev.1
    (curr.1,prev.2 + (1 + curr.2))

theorem assignRun_exact [DecidableEq A] [Enum B] [Inhabited B] (xs : List A) :
    assignRun (B := B) xs = (Enum.assignments xs,charge (size B) xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [assignRun,ih,Enum.assignments,List.length_cons,charge]
    simp only [productRun_exact,Enum.assignments_length,size]

theorem tapes_length [Enum B] (xs : List A) :
    (tapes (B := B) xs).length = size B ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tapes,Enum.cross_length,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    rfl

def tapeRun [Enum B] : (xs : List A) → List (Tape A B xs.length) × Nat
  | [] => ([⟨[],rfl⟩],1)
  | a :: xs =>
    let prev := tapeRun xs
    let curr := productRun (push a) Enum.vals prev.1
    (curr.1,prev.2 + (1 + curr.2))

theorem tapeRun_exact [Enum B] (xs : List A) :
    tapeRun (B := B) xs = (tapes xs,charge (size B) xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tapeRun,ih,tapes]
    simp only [productRun_exact,tapes_length,List.length_cons,charge,size]

theorem charge_le (hb : 1 ≤ b) (n : Nat) : charge b n ≤ 1 + n * (1 + 3 * b ^ n) := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    have inc : b ^ n ≤ b ^ (n+1) := Nat.pow_le_pow_right hb (Nat.le_succ _)
    have once : b ≤ b ^ (n+1) := by
      have h := Nat.pow_le_pow_right hb (by omega : 1 ≤ n+1)
      rw [Nat.pow_one] at h
      exact h
    have prev := Nat.mul_le_mul_left n (show 1 + 3 * b ^ n ≤ 1 + 3 * b ^ (n+1) by omega)
    have level : b * (1 + b ^ n + b ^ n) ≤ 3 * b ^ (n+1) := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm b (b ^ n),← Nat.pow_succ]
      change b + b ^ (n+1) + b ^ (n+1) ≤ 3 * b ^ (n+1)
      omega
    rw [charge,Nat.succ_mul]
    omega

theorem charge_pow (h : 2 ≤ N) (hb : 1 ≤ b) (hn : n ≤ N) (hout : b ^ n ≤ N) :
    charge b n ≤ N ^ 6 := by
  have size3 : 3 * b ^ n ≤ N ^ 3 := by
    rw [Nat.mul_comm]
    exact feed hout (constCap 2 h (by decide))
  exact Nat.le_trans (charge_le hb n) (combine h (constCap 5 h (by decide))
    (feed hn (combine h (constCap 3 h (by decide)) size3)))

end Foundations.Tableau.LocalCost.Generation

