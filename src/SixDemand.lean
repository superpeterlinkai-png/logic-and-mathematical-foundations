import HigherQuad
import ThreeProbeSplice
set_option autoImplicit false

/-!
# Six boxes force arbitrarily large multiplicity on a four-way frame

The stem has bits 11 until the first failure of bit zero at n+1.
Each pulse witness requires the two present bits throughout its class
and three disjoint successor classes with values 10, 01, 00. This leaves
only one successor for all pulse witnesses that are still together.
-/
namespace Foundations.SixProbe
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck
open Higher (Quad third request may)
open FibExt (Leaves)
open ThreeProbe (Bound)
variable {H : Type} {s : Slice H} {v : Val H} {h x y : H} {n k i j t : Nat}

def Universal (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤6 → FibExt.Sat a → ∃ v, dst s v a 0 h

def signal := neg (atom 0)
def pulsePath := conj (atom 2) (conj (next (always (neg (atom 2)))) third)
def clock : Nat → BForm
  | 0 => signal
  | n+1 => conj (atom 0) (next (clock n))

def demand (n : Nat) := conj (clock (n+1)) (untilF signal (FibArity.possible pulsePath))

theorem clock_data (n : Nat) : scopes (clock n)=[] ∧ Encoding.depth (clock n)=0 ∧
    BitSyntax.extent (clock n)=1 ∧ ThreeSingle.negCount true (clock n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    unfold BitSyntax.extent at *
    simp [clock,scopes,Encoding.depth,Encoding.embed,Definitions.limit,ThreeSingle.negCount,ih]

theorem demand_shape (n : Nat) : (scopes (demand n)).length=6 ∧
    Encoding.depth (demand n)=3 ∧ BitSyntax.extent (demand n)=3 ∧
    ThreeSingle.negCount true (demand n)=4 := by
  obtain ⟨a,b,c,d⟩ := clock_data n
  obtain ⟨u,r,f,g⟩ := Higher.third_cost
  unfold BitSyntax.extent at *
  simp [demand,clock,scopes,a,pulsePath,FibArity.possible,signal,always,sometimes,truth,implies,
    Encoding.depth,b,Encoding.embed,Definitions.limit,c,ThreeSingle.negCount,d,u,r,f,g] <;> decide

theorem clock_iff (n t : Nat) : dst s v (clock n) t h ↔
    ¬v 0 (t+n) h ∧ ∀ i, i<n → v 0 (t+i) h := by
  induction n generalizing t with
  | zero => simp [clock,signal,dst,Nat.not_lt_zero]
  | succ n ih =>
    rw [clock]
    change (v 0 t h ∧ dst s v (clock n) (t+1) h) ↔ _
    rw [ih,show t+1+n=t+(n+1) by omega]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨b,?_⟩
      rintro (_|i) l
      · exact a
      rw [show t+(i+1)=t+1+i by omega]
      exact c _ (by omega)
    · rintro ⟨a,b⟩
      refine ⟨b 0 (Nat.succ_pos n),a,fun i l => ?_⟩
      rw [show t+1+i=t+(i+1) by omega]
      exact b _ (by omega)

theorem demands (e : dst s v (demand n) 0 h) :
    ¬v 0 (n+1) h ∧ ∀ i, i≤n → ∃ x, s i h x ∧ dst s v pulsePath i x := by
  have a := (clock_iff ..).mp e.1
  simp only [Nat.zero_add] at a
  obtain ⟨u,_,b,d⟩ := e.2
  have l : n+1≤u := Nat.le_of_not_lt (fun z => b (a.2 _ z))
  exact ⟨a.1,fun i k => (may ..).mp (d i (Nat.zero_le _) (by omega))⟩

def Both (s : Slice H) (v : Val H) (t : Nat) (x : H) :=
  ∀ y, s t x y → v 0 t y ∧ v 1 t y

theorem clean (m : Memory s) (e : dst s v pulsePath i x) (l : i≤t) :
    Both s v t x := by
  intro y r
  have b := (glob ..).mp e.2.2 t l
  obtain ⟨a,p,c⟩ := (may ..).mp b.1
  obtain ⟨b',u,d⟩ := (may ..).mp b.2.1
  exact ⟨(glob ..).mp c.1 t (Nat.le_refl _) y ((m.eqv _).trans ((m.eqv _).symm p) r),
    (glob ..).mp d.1 t (Nat.le_refl _) y ((m.eqv _).trans ((m.eqv _).symm u) r)⟩

theorem fourth (a b c d e : Fin 4) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (da : d≠a) (db : d≠b) (dc : d≠c) (ea : e≠a) (eb : e≠b) (ec : e≠c) : d=e := by
  omega

theorem keep (m : Memory s) (z : Quad s) (p : dst s v pulsePath i x)
    (l : i≤t) (u : s t x y) (r : Both s v (t+1) y) : s (t+1) x y := by
  have a := (glob ..).mp p.2.2 t l
  obtain ⟨b,e,g⟩ := (may ..).mp a.1
  obtain ⟨c,f,h⟩ := (may ..).mp a.2.1
  obtain ⟨d,j,k⟩ := (may ..).mp a.2.2
  have i' := (glob ..).mp g.1 (t+1) (Nat.le_succ _)
  have j' := (glob ..).mp h.1 (t+1) (Nat.le_succ _)
  obtain ⟨code,o⟩ := z t x
  have w := clean m p (Nat.le.step l)
  have q := (m.eqv t).refl x
  apply o _ _ q u
  exact fourth (code b) (code c) (code d) _ _
    (fun t => h.2 (i' c (o _ _ e f t)))
    (fun t => k.1 (i' d (o _ _ e j t)))
    (fun t => k.2 (j' d (o _ _ f j t)))
    (fun t => g.2 (w _ (o _ _ q e t)).2)
    (fun t => h.2 (w _ (o _ _ q f t)).1)
    (fun t => k.1 (w _ (o _ _ q j t)).1)
    (fun t => g.2 (r _ (o _ _ u e t)).2)
    (fun t => h.2 (r _ (o _ _ u f t)).1)
    (fun t => k.1 (r _ (o _ _ u j t)).1)

theorem follows (m : Memory s) (z : Quad s)
    (e : dst s v (demand n) 0 h) (p : dst s v pulsePath i x) (d : s i h x)
    (l : i≤t) (k : t≤n) : s t h x := by
  induction l with
  | refl => exact d
  | @step t b ih =>
    obtain ⟨y,u,q⟩ := (demands e).2 (t+1) k
    apply (m.eqv _).symm
    exact keep m z p b ((m.eqv _).symm (ih (by omega)))
      fun _ a => clean m q (Nat.le_refl _) _ ((m.eqv _).trans ((m.eqv _).symm u) a)

theorem departs (m : Memory s) (z : Quad s)
    (e : dst s v (demand n) 0 h) (p : dst s v pulsePath i x)
    (d : s i h x) (l : i≤n) : Leaves s h x n :=
  ⟨follows m z e p d l (Nat.le_refl _),
    fun a => (demands e).1 (clean m p (Nat.le.step l) h ((m.eqv _).symm a)).1⟩

theorem together (m : Memory s) (z : Quad s)
    (p : dst s v pulsePath i x) (q : dst s v pulsePath j y)
    (u : s n h x) (w : s n h y) (l : i≤n) (k : j≤n) (t : Nat) : s t x y := by
  have a := (m.eqv n).trans ((m.eqv n).symm u) w
  rcases Nat.le_total t n with b|b
  · exact past m _ _ _ _ b a
  induction b with
  | refl => exact a
  | step b ih => exact keep m z p (Nat.le_trans l b) ih (clean m q (Nat.le.step (Nat.le_trans k b)))

theorem unique_mark (p : dst s v pulsePath i x) (q : dst s v pulsePath j x) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((glob ..).mp p.2.1 j l q.1)
  · exact l
  · exact False.elim ((glob ..).mp q.2.1 i l p.1)

theorem one_ray (m : Memory s) (z : Quad s) (e : dst s v (demand n) 0 h) :
    ∃ f : Fin (n+1) → H, (∀ i, Leaves s h (f i) n) ∧
      (∀ i j t, s t (f i) (f j)) ∧ ∀ i j, f i=f j → i=j := by
  have a (i : Fin (n+1)) := (demands e).2 i.val (Nat.le_of_lt_succ i.isLt)
  let f (i : Fin (n+1)) := (a i).choose
  have d (i : Fin (n+1)) : s i.val h (f i) ∧ dst s v pulsePath i.val (f i) := (a i).choose_spec
  have g (i : Fin (n+1)) := departs m z e (d i).2 (d i).1 (Nat.le_of_lt_succ i.isLt)
  refine ⟨f,g,fun i j => together m z (d i).2 (d j).2 (g i).1 (g j).1
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),fun i j w => ?_⟩
  exact Fin.ext (unique_mark (d i).2 (w.symm ▸ (d j).2))

theorem necessary (m : Memory s) (z : Quad s) (u : Bound s h n k)
    (e : dst s v (demand n) 0 h) : n+1≤k := by
  obtain ⟨f,d,g,r⟩ := one_ray m z e
  obtain ⟨c,x⟩ := u
  exact LinearSplit.limit_of_injection (fun i => c (f i))
    (fun i j a => r i j (x _ _ (d i) (d j) (g i j) a))

end Foundations.SixProbe
