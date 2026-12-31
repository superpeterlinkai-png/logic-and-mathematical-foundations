import SixDemand
set_option autoImplicit false

/-!
# Pulses along a single departing ray

A persistent test leaves one successor class for its own continuation.
At each time through n request a fresh marked copy of that continuation.
The clock sends the distinguished history out of that class at n+1.
-/
namespace Foundations.Pyramid
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck
open Higher (may)
open FibExt (Leaves)
open ThreeProbe (Bound)
variable {H : Type} {s : Slice H} {v : Val H} {h x y : H}
  {D d n k i j t b a : Nat} {E : BForm}

/-- Each class has at most D immediate successor classes. -/
def Branches (D : Nat) {H : Type} (s : Slice H) :=
  ∀ t x, ∃ c : H → Fin D, ∀ y z, s t x y → s t x z → c y=c z → s (t+1) y z

theorem one_spare (m : Memory s) (z : Branches D s) (size : d+1=D)
    (u : s t x y) (f : Fin d → H) (here : ∀ i, s t x (f i))
    (apart : ∀ i j, s (t+1) (f i) (f j) → i=j)
    (left : ∀ i, ¬s (t+1) x (f i)) (right : ∀ i, ¬s (t+1) y (f i)) :
    s (t+1) x y := by
  obtain ⟨c,q⟩ := z t x
  have self := (m.eqv t).refl x
  apply q _ _ self u
  by_cases eq : c x=c y
  · exact eq
  exfalso
  let code (i : Fin (d+2)) := if l : i.val<d then c (f ⟨i.val,l⟩)
    else if i.val=d then c x else c y
  have inj (i j : Fin (d+2)) (h : code i=code j) : i=j := by
    dsimp only [code] at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (@Fin.val d) (apart _ _ (q _ _ (here _) (here _) h)))
    · split at h
      · exact False.elim (left _ (q _ _ self (here _) h.symm))
      exact False.elim (right _ (q _ _ u (here _) h.symm))
    · split at h
      · exact False.elim (left _ (q _ _ self (here _) h))
      split at h
      · exact Fin.ext (by omega)
      exact False.elim (eq h)
    split at h
    · exact False.elim (right _ (q _ _ u (here _) h))
    split at h
    · exact False.elim (eq h.symm)
    exact Fin.ext (by omega)
  have bad := LinearSplit.limit_of_injection code inj
  omega

def clock (b : Nat) : Nat → BForm
  | 0 => atom b
  | n+1 => conj (neg (atom b)) (next (clock b n))

def pulse (E : BForm) (a : Nat) :=
  conj (atom a) (conj (next (always (neg (atom a)))) E)

def alarm (E : BForm) (b a n : Nat) :=
  conj (clock b (n+1)) (untilF (atom b) (FibArity.possible (pulse E a)))

theorem clock_shape (b n : Nat) : scopes (clock b n)=[] ∧ Encoding.depth (clock b n)=0 ∧
    BitSyntax.extent (clock b n)=b+1 ∧ ThreeSingle.negCount true (clock b n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    unfold BitSyntax.extent at *
    simp [clock,scopes,Encoding.depth,Encoding.embed,Definitions.limit,ThreeSingle.negCount,ih]

theorem alarm_shape (E : BForm) (b a n : Nat) (l : b<a) (size : BitSyntax.extent E≤a) :
    (scopes (alarm E b a n)).length=(scopes E).length+1 ∧
    Encoding.depth (alarm E b a n)=Encoding.depth E+1 ∧
    BitSyntax.extent (alarm E b a n)=a+1 ∧
    ThreeSingle.negCount true (alarm E b a n)=ThreeSingle.negCount true E+1 := by
  obtain ⟨x,y,g,d⟩ := clock_shape b n
  unfold BitSyntax.extent at *
  simp [alarm,clock,pulse,FibArity.possible,always,sometimes,truth,scopes,x,Encoding.depth,y,
    Encoding.embed,Definitions.limit,g,ThreeSingle.negCount,d] <;> omega

theorem clock_iff (b n t : Nat) : dst s v (clock b n) t h ↔
    v b (t+n) h ∧ ∀ i, i<n → ¬v b (t+i) h := by
  induction n generalizing t with
  | zero => simp [clock,dst,Nat.not_lt_zero]
  | succ n ih =>
    rw [clock]
    change (¬v b t h ∧ dst s v (clock b n) (t+1) h) ↔ _
    rw [ih,show t+1+n=t+(n+1) by omega]
    constructor
    · rintro ⟨u,w,c⟩
      refine ⟨w,?_⟩
      rintro (_|i) l
      · exact u
      rw [show t+(i+1)=t+1+i by omega]
      exact c _ (by omega)
    · rintro ⟨u,w⟩
      refine ⟨w 0 (Nat.succ_pos n),u,fun i l => ?_⟩
      rw [show t+1+i=t+(i+1) by omega]
      exact w _ (by omega)

theorem marks (e : dst s v (alarm E b a n) 0 h) :
    v b (n+1) h ∧ ∀ i, i≤n → ∃ x, s i h x ∧ dst s v (pulse E a) i x := by
  have c := (clock_iff ..).mp e.1
  simp only [Nat.zero_add] at c
  obtain ⟨u,_,w,d⟩ := e.2
  have l : n+1≤u := Nat.le_of_not_lt (fun z => c.2 _ z w)
  exact ⟨c.1,fun i k => (may ..).mp (d i (Nat.zero_le _) (by omega))⟩

/-- A clock bit excluded from every active class, and uniqueness of
the next class among histories carrying an active test. -/
structure Guard (s : Slice H) (v : Val H) (E : BForm) (b : Nat) : Prop where
  quiet : ∀ i x, dst s v E i x → ∀ t, i≤t → ∀ y, s t x y → ¬v b t y
  keep : ∀ i x, dst s v E i x → ∀ t, i≤t → ∀ j y, dst s v E j y → j≤t+1 →
    s t x y → s (t+1) x y

theorem follows (m : Memory s) (r : Guard s v E b) (e : dst s v (alarm E b a n) 0 h)
    (p : dst s v (pulse E a) i x) (d : s i h x) (l : i≤t) (k : t≤n) : s t h x := by
  induction l with
  | refl => exact d
  | @step t u ih =>
    obtain ⟨y,q,w⟩ := (marks e).2 (t+1) k
    have f := (m.eqv t).trans ((m.eqv _).symm (ih (by omega))) (m.back _ _ _ q)
    exact (m.eqv _).trans q ((m.eqv _).symm (r.keep _ _ p.2.2 t u _ _ w.2.2 (Nat.le_refl _) f))

theorem departs (m : Memory s) (r : Guard s v E b) (e : dst s v (alarm E b a n) 0 h)
    (p : dst s v (pulse E a) i x) (d : s i h x) (l : i≤n) : Leaves s h x n :=
  ⟨follows m r e p d l (Nat.le_refl _),
    fun g => r.quiet _ _ p.2.2 _ (Nat.le.step l) h ((m.eqv _).symm g) (marks e).1⟩

theorem together (m : Memory s) (r : Guard s v E b)
    (p : dst s v (pulse E a) i x) (q : dst s v (pulse E a) j y)
    (u : s n h x) (w : s n h y) (l : i≤n) (k : j≤n) (t : Nat) : s t x y := by
  have g := (m.eqv n).trans ((m.eqv n).symm u) w
  rcases Nat.le_total t n with z|z
  · exact past m _ _ _ _ z g
  induction z with
  | refl => exact g
  | step z ih =>
    exact r.keep _ _ p.2.2 _ (Nat.le_trans l z) _ _ q.2.2 (Nat.le.step (Nat.le_trans k z)) ih

theorem unique_mark (p : dst s v (pulse E a) i x) (q : dst s v (pulse E a) j x) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((glob ..).mp p.2.1 j l q.1)
  · exact l
  · exact False.elim ((glob ..).mp q.2.1 i l p.1)

theorem one_ray (m : Memory s) (r : Guard s v E b) (e : dst s v (alarm E b a n) 0 h) :
    ∃ f : Fin (n+1) → H, (∀ i, Leaves s h (f i) n) ∧
      (∀ i j t, s t (f i) (f j)) ∧ ∀ i j, f i=f j → i=j := by
  have g (i : Fin (n+1)) := (marks e).2 i.val (Nat.le_of_lt_succ i.isLt)
  let f (i : Fin (n+1)) := (g i).choose
  have d (i : Fin (n+1)) : s i.val h (f i) ∧ dst s v (pulse E a) i.val (f i) := (g i).choose_spec
  have j (i : Fin (n+1)) := departs m r e (d i).2 (d i).1 (Nat.le_of_lt_succ i.isLt)
  refine ⟨f,j,fun i k => together m r (d i).2 (d k).2 (j i).1 (j k).1
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt),fun i k w => ?_⟩
  exact Fin.ext (unique_mark (d i).2 (w.symm ▸ (d k).2))

theorem multiplicity (m : Memory s) (r : Guard s v E b) (u : Bound s h n k)
    (e : dst s v (alarm E b a n) 0 h) : n+1≤k := by
  obtain ⟨f,d,g,q⟩ := one_ray m r e
  obtain ⟨c,x⟩ := u
  exact LinearSplit.limit_of_injection (fun i => c (f i))
    (fun i j t => q i j (x _ _ (d i) (d j) (g i j) t))

end Foundations.Pyramid
