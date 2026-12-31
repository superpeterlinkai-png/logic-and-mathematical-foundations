import CellCompile
import CellCompose
import TwoColumnMachine

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Single
open Tableau Alternation
variable {Q Γ I : Type} {M : Program Q Γ} {p : Nat → Nat} {L : Language}

/-- Count the initial input as well as every position visited through the
    first answer. Positions are zero-based, so B cells give the strict
    bound head < B. The computation is frozen on giving that answer. -/
def FirstSpace (M : Program Q Γ) (p : Nat → Nat) (L : Language) :=
  ∀ x, x.length ≤ 2^(p x.length) ∧
    ∃ t, First M x t (L x) ∧ ∀ j, j ≤ t → (freeze M x j).head < 2^(p x.length)

def StandardSpace (L : Language) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), Separate M ∧ IsPoly p ∧ FirstSpace M p L

theorem first_head_iff {x : Word} {b : Bool} {t B : Nat} (a : First M x t b) :
    (∀ j, j ≤ t → (freeze M x j).head < B) ↔ ∀ j, (M.run x j).head < B := by
  constructor
  · intro h j
    by_cases l : j ≤ t
    · rw [← before_answer M a.2 l]
      exact h j l
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
      rw [(M.returning x t k b (first_run M a)).2]
      have z := h t (Nat.le_refl _)
      rw [before_answer M a.2 (Nat.le_refl _)] at z
      omega
  · intro h j le
    rw [before_answer M a.2 le]
    exact h j

theorem FirstSpace.decides (a : FirstSpace M p L) : TwoColumn.DecidesInSpace M p L := by
  intro x
  obtain ⟨_,t,h,z⟩ := a x
  exact ⟨(first_head_iff h).mp z,t,first_run M h⟩

theorem tag_space (a : TwoColumn.DecidesInSpace M p L) :
    FirstSpace (tagged M) (fun n => p n + n) L := by
  intro x
  obtain ⟨g,t,h⟩ := a x
  obtain ⟨s,_,w⟩ := earliest _ (tagged_run M h)
  refine ⟨Nat.le_trans (Nat.le_of_succ_le (exp_room x.length))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)),s,w,(first_head_iff w).mpr ?_⟩
  intro j
  have eq : ((tagged M).run x j).head = (M.run x j).head :=
    congrArg Config.head (tag_run M x j)
  rw [eq]
  exact Nat.lt_of_lt_of_le (g j) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

/-- The lower-bound convention permits coincident letters, counts the
    head position for all times, and may omit input positions beyond the
    head's reach. Tagging and enlarging the polynomial handle all three. -/
theorem standardSpace_iff (L : Language) : StandardSpace L ↔ TwoColumn.ExpSpace L := by
  constructor
  · rintro ⟨Q,Γ,i,j,u,v,T,q,_,h,w⟩
    exact ⟨Q,Γ,i,j,u,v,T,q,h,w.decides⟩
  · rintro ⟨Q,Γ,i,j,u,v,T,q,h,w⟩
    exact ⟨Q,Γ × Option Bool,i,inferInstance,u,inferInstance,tagged T,_,
      tagged_separate T,.add h .id,tag_space w⟩

variable [Enum I] [DecidableEq I] (src out : I) (c : Cmd I) {q : Nat → Nat}

/-- One extra exponent unit pays for the empty column, including at q=0.
    This statement keeps the particular program and polynomial visible. -/
theorem firstSpace_program
    (w : ∀ x, ∃ e, Space c (input src x) e (2^(q x.length)) ∧ (e out).head? = some (L x)) :
    FirstSpace (compile c.stack c.entry src out) (fun n => q n + 1) L := by
  intro x
  obtain ⟨e,a,b⟩ := w x
  obtain ⟨g,t,h,_⟩ := program_space src out c a b
  have len : x.length ≤ 2^(q x.length) := by
    simpa [input] using a.start src
  have le : 2^(q x.length) < 2^(q x.length + 1) := by
    rw [Nat.pow_succ]
    have u := Nat.two_pow_pos (q x.length)
    omega
  exact ⟨Nat.le_trans len (Nat.le_of_lt le),t,h,(first_head_iff h).mpr
    (fun j => Nat.lt_of_le_of_lt (g j) le)⟩

attribute [local instance] Enum.eqDec

theorem standardSpace_program (h : IsPoly q)
    (w : ∀ x, ∃ e, Space c (input src x) e (2^(q x.length)) ∧ (e out).head? = some (L x)) :
    StandardSpace L := by
  exact ⟨_,_,inferInstance,inferInstance,stateEq c,inferInstance,compile c.stack c.entry src out,_,
    compiled_separate ..,.add h (.const 1),firstSpace_program src out c w⟩

theorem expSpace_program (h : IsPoly q)
    (w : ∀ x, ∃ e, Space c (input src x) e (2^(q x.length)) ∧ (e out).head? = some (L x)) :
    TwoColumn.ExpSpace L :=
  (standardSpace_iff L).mp (standardSpace_program src out c h w)

end Foundations.Machine.Single

namespace Foundations.Machine.Tiny
open Tableau Alternation
variable {q : Nat → Nat} {L : Language} (p : Retain.Test Unit)

/-- A single finite one-word routine returning the singleton [L x]
    suffices. Invalid inputs are included in the universal quantifier. -/
theorem standardSpace (h : IsPoly q) (w : ∀ x, Runs p x [L x] (2^(q x.length))) :
    Single.StandardSpace L := by
  letI := p.enum
  letI := p.dec
  letI : Enum Unit := ⟨[()],fun _ => .head _⟩
  refine Single.standardSpace_program (I:=Retain.Port Unit p.Space) (.arg ()) .out p.code h ?_
  intro x
  exact ⟨Retain.bank (fun _ => x) Retain.zero [L x],(w x).raw,rfl⟩

theorem expSpace (h : IsPoly q) (w : ∀ x, Runs p x [L x] (2^(q x.length))) :
    TwoColumn.ExpSpace L :=
  (Single.standardSpace_iff L).mp (standardSpace p h w)

end Foundations.Machine.Tiny
