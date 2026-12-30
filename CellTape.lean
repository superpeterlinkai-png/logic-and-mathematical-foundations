import CellClass

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Single
open Tableau Alternation
variable {Q Γ I : Type} {M : Program Q Γ} {p : Nat → Nat} {L : Language}

/-- The unvisited suffix on the frozen physical tape is blank at every
    time, not just on entry or exit. This also holds for empty input. -/
theorem FirstSpace.blank_suffix (h : FirstSpace M p L) (x : Word) (i j : Nat)
    (hj : 2^(p x.length) ≤ j) :
    (freeze M x i).head < j ∧ (freeze M x i).tape j = M.blank := by
  obtain ⟨len,t,a,w⟩ := h x
  have bound : TwoColumn.Fits M x (2^(p x.length)) := ⟨len,(first_head_iff a).mp w⟩
  have upto (k : Nat) (le : k ≤ t) :
      (freeze M x k).head < j ∧ (freeze M x k).tape j = M.blank := by
    rw [before_answer M a.2 le]
    exact ⟨Nat.lt_of_lt_of_le (bound.2 k) hj,
      congrArg Prod.fst (TwoColumn.outside M x bound k j hj)⟩
  by_cases le : i ≤ t
  · exact upto _ le
  · rw [frozen M a.1 (by omega : t ≤ i)]
    exact upto _ (Nat.le_refl _)

variable [Enum I] [DecidableEq I] (src out : I)

/-- At the first answer the complete tape is the final stack tuple in
    columns. In particular no direction marker remains in column zero. -/
theorem program_output (c : Cmd I) {x : Word} {d : Data I} {N : Nat} {b : Bool}
    (run : Space c (input src x) d N) (a : (d out).head? = some b) :
    let T := compile c.stack c.entry src out
    ∃ t, First T x t b ∧ (freeze T x t).head = 0 ∧
      (freeze T x t).tape = fun j => (false,col d j) := by
  intro T
  obtain ⟨k,r,g⟩ := run.stack_run
  obtain ⟨s,_,z,_⟩ := steps_space c.stack c.entry src out _ k N g
  rw [r] at z
  have finish : T.run x s = encode c.exit d := by
    rw [show T.run x s = _ from run_eq c.stack c.entry src out x s]
    exact z
  have first : First T x (s+1) b := by
    apply first_at
    · rw [finish]; rfl
    · rw [Program.run,finish]
      exact halt c.stack c.entry src out c.exit d b rfl a
  have last : T.step (encode c.exit d) =
      ⟨(c.exit,.done,fun _ => Op.keep,col d 0),0,fun j => (false,col d j)⟩ :=
    Poly.Output.final_state c.stack c.entry src c.exit d rfl
  refine ⟨_,first,?_⟩
  rw [before_answer _ first.2 (Nat.le_refl _),Program.run,finish,last]
  exact ⟨rfl,rfl⟩

end Foundations.Machine.Single

namespace Foundations.Machine.Tiny
open Single Tableau
variable {p : Retain.Test Unit} {x : Word} {b : Bool} {N : Nat}

/-- The original input and the output bit occupy distinct tracks in the
    same tape alphabet. Every scratch track is blank when the machine halts. -/
theorem Runs.tape [Enum p.Space] [DecidableEq p.Space] [Enum Unit]
    (a : Runs p x [b] N) :
    let T := compile p.code.stack p.code.entry (.arg ()) .out
    ∃ t, First T x t b ∧ (freeze T x t).head = 0 ∧
      ∀ j, ((freeze T x t).tape j).1 = false ∧
        ((freeze T x t).tape j).2 (.arg ()) = x.get? j ∧
        ((freeze T x t).tape j).2 .out = [b].get? j ∧
        ∀ r, ((freeze T x t).tape j).2 (.pad r) = none := by
  intro T
  obtain ⟨u,h,w,e⟩ := program_output (I:=Retain.Port Unit p.Space) (.arg ()) .out p.code
    (d:=Retain.bank (fun _ => x) Retain.zero [b]) a.raw (b:=b) rfl
  refine ⟨u,h,w,?_⟩
  intro j
  change (freeze T x u).tape = _ at e
  rw [e]
  exact ⟨rfl,rfl,rfl,fun _ => by cases j <;> rfl⟩

end Foundations.Machine.Tiny
