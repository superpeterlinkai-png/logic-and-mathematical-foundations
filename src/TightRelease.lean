import TightBank
set_option autoImplicit false

/-!
# The temporary last position cannot be needed forever

For a request containing no positive box we may drop its colour after
the request date. For a request requiring the positive box already now,
the relevant condition is stability under shifting a later request to an
earlier all-true prefix.
-/
namespace Foundations.Tight.Exact
open Recall BinaryTree
open ThreeStore (line pad before bit after)
variable {H : Type} {x y : Path} {t i j : Nat}
variable (D : Task H)

def Passive := ∀ t a i, t<i → D.col i (D.ask t a)=false

def Bright (t : Nat) (a : H) := ∀ i, i≤t → D.col i a=true

structure Locked : Prop where
  inactive : ∀ t a, D.col t a=false → D.ask t a=a
  persists : ∀ n a, Bright D n a → D.col (n+1) (D.ask n a)=true →
    ∀ t z, n≤t → Bright D t z → D.ask t z≠z → D.col (t+1) (D.ask t z)=true

def Full (x : Path) (t : Nat) :=
  bank D x t (cap x t-1) ≠ bank D x t 0

theorem request (p : Full D x (t+1)) : D.ask t (bank D x t 0)≠bank D x t 0 :=
  fun e => p ((spec D x t).spare (.inl (e.trans (if_pos (positive x t)).symm)) (x t))

theorem prior_full (p : Full D x (t+1)) (l : 0<t) : Full D x t := by
  have s : 1<cap x t := Nat.lt_of_lt_of_le (first_cap x) (mono _ l)
  have z := inc x t
  intro b
  apply p
  apply (spec D x t).spare _ (x t)
  right
  exact ⟨cap x t-1,by omega,by omega,
    (if_pos (by omega : cap x t-1<cap x t)).trans (b.trans (if_pos (positive x t)).symm)⟩

theorem past_full (p : Full D x (t+1)) (l : i≤t) : Full D x (i+1) := by
  induction l with
  | refl => exact p
  | step _ ih => exact ih (prior_full D p (Nat.succ_pos _))

theorem last_source (p : Full D x t) (w : ¬through t line x) :
    ∃ n, n<t ∧ bank D x t (cap x t-1)=D.ask n (bank D x n 0) := by
  induction t with
  | zero => exact False.elim (w fun i l => by omega)
  | succ n ih =>
    rcases (spec D x n).top (x n) with h|h|⟨e,h⟩
    · exact False.elim (p h)
    · exact ⟨n,Nat.lt_succ_self _,h⟩
    have v : ¬through n line x := by
      intro u
      apply w
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
      · exact e.symm
      exact u _ g
    have l : 0<n := Nat.pos_of_ne_zero fun z => v (fun _ q => by omega)
    have r := h
    rw [cap,if_neg v,pool,if_pos (show cap x n-1<cap x n by have := positive x n;omega)] at r
    change ∃ k, k<n+1 ∧ out D x n (x n) (cap x (n+1)-1)=_
    rw [cap,if_neg v,r]
    obtain ⟨k,b,q⟩ := ih (prior_full D p l) v
    exact ⟨k,by omega,q⟩

theorem bright (d : Sound D) (w : Locked D) (p : Full D x (t+1)) :
    Bright D t (bank D x t 0) := by
  intro i l
  rw [history D d x t 0 (positive ..) i l]
  cases e : D.col i (bank D x i 0)
  · exact False.elim (request D (past_full D p l) (w.inactive _ _ e))
  rfl

theorem active_next (d : Sound D) (w : Locked D) (p : Full D x (t+2))
    (v : ¬through t line x) :
    D.col (t+1) (D.ask t (bank D x t 0))=true := by
  obtain ⟨n,l,b⟩ : ∃ n, n<t ∧ x n=true := by
    apply Classical.byContradiction
    intro no
    apply v
    intro n l
    cases e : x n with
    | false => rfl
    | true => exact False.elim (no ⟨n,l,e⟩)
  have nf := past_full D p (show n≤t+1 by omega)
  have e : bank D x (n+1) (cap x (n+1)-1)=D.ask n (bank D x n 0) := by
    rcases (spec D x n).top (x n) with e|e|⟨g,_⟩
    · exact False.elim (nf e)
    · exact e
    exact False.elim (Bool.noConfusion (b.symm.trans g))
  have k : D.col (n+1) (D.ask n (bank D x n 0))=true := by
    rw [←e,history D d x (n+1) _ (by have := two x n;omega) _ (Nat.le_refl _)]
    exact bright D d w (past_full D p (by omega : n+1≤t+1)) _ (Nat.le_refl _)
  have tf := past_full D p (Nat.le_succ t)
  exact w.persists n _ (bright D d w nf) k t _ (Nat.le_of_lt l)
    (bright D d w tf) (request D tf)

/-- If the top row survives on the left and remains distinct, its old
    occupant also survives somewhere under a strictly smaller number. -/
theorem release (d : Sound D) (u : Passive D ∨ Locked D)
    (v : ¬through t line x) (p : Full D x (t+2)) (l : x t=false)
    (r : bank D x (t+1) (cap x t-1)=bank D x t (cap x t-1)) :
    Below (out D x t) (cap x t-1) (bank D x t (cap x t-1)) := by
  have h : cap x (t+1)=cap x t := by rw [cap,if_neg v]
  have a := positive x t
  have b := (spec D x t).release
  rw [h,pool,if_pos a,pool,if_pos (by omega : cap x t-1<cap x t)] at b
  apply b
  apply Eq.trans _ (congrArg (D.col (t+1)) (zero D x t l))
  rcases u with u|u
  · have z : 0<t := Nat.pos_of_ne_zero fun e => v (fun _ q => by omega)
    have f := prior_full D (past_full D p (Nat.le_succ t)) z
    have m : D.col (t+1) (bank D x t (cap x t-1))=false := by
      obtain ⟨n,q,e⟩ := last_source D f v
      rw [e];exact u _ _ _ (by omega)
    rw [←r,history D d _ _ _ (by omega) _ (Nat.le_refl _)] at m
    exact (u t _ _ (Nat.lt_succ_self _)).trans m.symm
  exact (active_next D d u p v).trans (bright D d u p _ (Nat.le_refl _)).symm

end Foundations.Tight.Exact
