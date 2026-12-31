import RetainContext
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau BitSyntax Agency
attribute [local instance] columnEnum Enum.eqDec readDec
variable {I : Type} {m : Nat} {f : Formula (Fin m)} {u : Holders (Fin m)}

theorem unary_concat (n : Nat) (a b : Word) : unary n a ++ b = unary n (a ++ b) := by
  induction n <;> simp [unary, *]

theorem put_concat (n : Nat) (a b : Word) : BitSyntax.put n a ++ b = BitSyntax.put n (a ++ b) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    conv => lhs;lhs;rw [BitSyntax.put]
    conv => rhs;rw [BitSyntax.put]
    split
    · rfl
    · rw [List.cons_append,List.cons_append,ih _ (Nat.div_lt_self (by omega) (by decide : 1 < 2))]

theorem write_concat (p : Formula (Fin m)) (a b : Word) : write p a ++ b = write p (a ++ b) := by
  induction p generalizing a <;> simp [write,unary_concat,put_concat, *]

theorem key_until (p q : Formula (Fin m)) :
    unary 5 [] ++ (Keys.key p ++ Keys.key q) = Keys.key (.untilF p q) := by
  rw [unary_concat,Keys.key,Keys.key,write_concat];rfl

def nextRule (x y : Row f) (z p : Col f) :=
  z.val = .next p.val → (readBit x z.val ↔ readBit y p.val)

def untilRule (x y : Row f) (z p q : Col f) :=
  z.val = .untilF p.val q.val →
    (readBit x z.val ↔ readBit x p.val ∨ readBit x q.val ∧ readBit y z.val)

def goalRule (x : Row f) (z p q : Col f) :=
  z.val = .untilF p.val q.val → ¬ readBit x z.val ∨ readBit x p.val

theorem next_col {p : Formula (Fin m)} (h : Formula.next p ∈ parts f) : p ∈ parts f :=
  downward h p (.tail _ (self_part p))

theorem until_cols {p q : Formula (Fin m)} (h : Formula.untilF p q ∈ parts f) :
    p ∈ parts f ∧ q ∈ parts f :=
  ⟨downward h p (.tail _ (List.mem_append_of_mem_left _ (self_part p))),
   downward h q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))⟩

theorem temporal_iff (x y : Row f) (z : Col f) :
    (∀ p, nextRule x y z p ∧ ∀ q, untilRule x y z p q) ↔ Tableau.Link x y z.val := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := z
    cases z with
    | next p => exact (h ⟨p,next_col e⟩).1 rfl
    | untilF p q => exact (h ⟨p,(until_cols e).1⟩).2 ⟨q,(until_cols e).2⟩ rfl
    | _ => exact True.intro
  · intro h p
    constructor
    · intro eq
      rw [eq] at h ⊢;exact h
    · intro q eq
      rw [eq] at h ⊢;exact h

theorem goal_iff (x : Row f) (z : Col f) :
    (∀ p q, goalRule x z p q) ↔ Discharge x z.val := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := z
    cases z with
    | untilF p q => exact h ⟨p,(until_cols e).1⟩ ⟨q,(until_cols e).2⟩ rfl
    | _ => exact True.intro
  · intro h p q eq
    rw [eq] at h ⊢;exact h

variable [DecidableEq I] {a : Names I} {d : Data I}
  {x y : Point u f} {z p q : Col f} {i j k v w : I}

theorem next_shape (e : d k = colKey z) (l : d v = colKey p) :
    Means (bound f) 2 (shape (unary 4 []) k v none) d (z.val = .next p.val) := by
  refine ⟨_,(shape_run d (unary 4 []) k v none).more (cheap (large_bound f) ?_),?_⟩
  · rw [e,l];have c := job_bound z;have b := job_bound p;have h := large_bound f
    change 6*(colKey z).length+6*(colKey p).length+6*0+4*5+17 ≤ _
    omega
  · rw [decide_eq_true_iff,e,l]
    change Keys.key z.val = unary 4 [] ++ (Keys.key p.val ++ []) ↔ _
    rw [List.append_nil]
    exact Keys.key_eq z.val (.next p.val)

theorem until_shape (e : d k = colKey z) (l : d v = colKey p) (g : d w = colKey q) :
    Means (bound f) 2 (shape (unary 5 []) k v (Option.some w)) d (z.val = .untilF p.val q.val) := by
  refine ⟨_,(shape_run d (unary 5 []) k v (Option.some w)).more (cheap (large_bound f) ?_),?_⟩
  · change 6*(d k).length+6*(d v).length+6*(d w).length+4*6+17 ≤ _
    rw [e,l,g];have c := job_bound z;have b := job_bound p;have r := job_bound q
    have h := large_bound f;omega
  · rw [decide_eq_true_iff,e,l]
    change Keys.key z.val = unary 5 [] ++ (Keys.key p.val ++ d w) ↔ _
    rw [g,colKey,key_until,Keys.key_eq]

def goal (a : Names I) (i k : I) :=
  all a.cols (all a.up.cols
    (imp (shape (unary 5 []) (Option.some (Option.some k)) (Option.some none) (Option.some none))
      (gate true (neg (read a.up.up.cols (Option.some (Option.some i)) (Option.some (Option.some k))))
        (read a.up.up.cols (Option.some (Option.some i)) (Option.some none)))))

def nextC (a : Names I) (i j k v : I) :=
  imp (shape (unary 4 []) k v none)
    (agree (read a.cols i k) (read a.cols j v))

def untilC (a : Names I) (i j k v w : I) :=
  imp (shape (unary 5 []) k v (Option.some w))
    (agree (read a.cols i k)
      (gate true (read a.cols i v) (gate false (read a.cols i w) (read a.cols j k))))

def temporal (a : Names I) (i j k : I) :=
  all a.cols (gate false (nextC a.up (Option.some i) (Option.some j) (Option.some k) none)
    (all a.up.cols (untilC a.up.up (Option.some (Option.some i)) (Option.some (Option.some j))
      (Option.some (Option.some k)) (Option.some none) none)))

def coherent (a : Names I) (i j : I) :=
  all a.cols (temporal a.up (Option.some i) (Option.some j) none)

theorem Has.nextC (h : Has u f a d) (ex : d i = DTDS.point x) (ey : d j = DTDS.point y)
    (e : d k = colKey z) (l : d v = colKey p) :
    Means (bound f) 6 (nextC a i j k v) d (nextRule x.val.2 y.val.2 z p) := by
  have g := large_bound f
  unfold nextC nextRule
  have w₁ := next_shape e l
  have w₂ := (h.read ex e).agree (h.read ey l) g
  have answer := w₁.imp w₂ g
  exact Means.raise g (by decide) answer

theorem Has.untilC (h : Has u f a d) (ex : d i = DTDS.point x) (ey : d j = DTDS.point y)
    (e : d k = colKey z) (l : d v = colKey p) (b : d w = colKey q) :
    Means (bound f) 8 (untilC a i j k v w) d (untilRule x.val.2 y.val.2 z p q) := by
  have g := large_bound f
  unfold untilC untilRule
  have w₁ := until_shape e l b
  have w₂ := (h.read ex e).agree ((h.read ex l).or ((h.read ex b).and (h.read ey e) g) g) g
  have answer := w₁.imp w₂ g
  exact Means.raise g (by decide) answer

theorem Has.goal (h : Has u f a d) (ex : d i = DTDS.point x) (e : d k = colKey z) :
    Means (bound f) 13 (goal a i k) d (pass z x) := by
  have g := large_bound f
  refine Means.iff ?_ (goal_iff x.val.2 z)
  refine h.jobs (r:=9) (fun p => ?_)
  have hp := h.up (colKey p)
  refine hp.jobs (r:=5) (fun q => ?_)
  have hq := hp.up (colKey q)
  have a₁ : add (add d (colKey p)) (colKey q) (Option.some (Option.some k)) = colKey z := e
  have a₂ : add (add d (colKey p)) (colKey q) (Option.some (Option.some i)) = DTDS.point x := ex
  have a₃ : add (add d (colKey p)) (colKey q) (Option.some none) = colKey p := rfl
  have a₄ : add (add d (colKey p)) (colKey q) none = colKey q := rfl
  unfold goalRule
  have w₁ := until_shape a₁ a₃ a₄
  have w₂ := ((hq.read a₂ a₁).flip g).or (hq.read a₂ a₃) g
  have answer := w₁.imp w₂ g
  exact Means.raise g (by decide) answer

theorem Has.temporal (h : Has u f a d) (ex : d i = DTDS.point x) (ey : d j = DTDS.point y)
    (e : d k = colKey z) :
    Means (bound f) 17 (temporal a i j k) d (Tableau.Link x.val.2 y.val.2 z.val) := by
  refine Means.iff ?_ (temporal_iff x.val.2 y.val.2 z)
  refine h.jobs (r:=13) (fun p => ?_)
  have hp := h.up (colKey p)
  refine Means.and (r:=6) (s:=12) ?_ ?_ (large_bound f)
  · exact hp.nextC (i:=Option.some i) (j:=Option.some j) (k:=Option.some k) (v:=none) (p:=p) ex ey e rfl
  · refine hp.jobs (r:=8) (fun q => ?_)
    exact (hp.up (colKey q)).untilC (i:=Option.some (Option.some i)) (j:=Option.some (Option.some j))
      (k:=Option.some (Option.some k)) (v:=Option.some none) (w:=none) (p:=p) (q:=q) ex ey e rfl rfl

theorem Has.coherent (h : Has u f a d) (ex : d i = DTDS.point x) (ey : d j = DTDS.point y) :
    Means (bound f) 21 (coherent a i j) d (Coherent x y) :=
  h.jobs (r:=17) (fun z => (h.up (colKey z)).temporal
    (i:=Option.some i) (j:=Option.some j) (k:=none) (z:=z) ex ey rfl)

end Foundations.Machine.Retain
