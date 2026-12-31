import FrontComplete
import AlternationGeneration
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Full
open Tableau Agency Alternation TurnOrder.Challenge
variable {I : Type} [Enum I] [DecidableEq I]

def result (P : Cmd (Link.R I)) (xs : Word) (t : Nat) :=
  iter P.machine.step t (Stacks.lift (P.entry,Link.raw xs))

def Valid (xs : Word) := ∃ n : Nat, 0<n ∧ ∃ f : Formula (Fin n),
  xs=BitSyntax.packet f ∧ Sat f

def Answers (P : Cmd (Link.R I)) (xs : Word) (t : Nat) (b : Bool) :=
  P.machine.halt (result P xs t).1 = true ∧
  (result P xs t).2 .ans 0=some b ∧ ((result P xs t).2 .ans 0=some true ↔ Valid xs)

theorem after {P : Cmd (Link.R I)} {j : Nat} (z : Retain.Decision P j)
    (xs : Word) (t : Nat) (l : TotalCost.tower (6*xs.length+8+j) ≤ t) :
    Answers P xs t (Pipeline.decideBits xs).1 := by
  obtain ⟨r,b,g⟩ := z xs
  change Answers P xs r (Pipeline.decideBits xs).1 at g
  have a : P.machine.step (result P xs r)=result P xs r := by rw [TM.step,if_pos g.1]
  have e : result P xs t=result P xs r := by
    unfold result
    rw [show t=r+(t-r) by omega,iter_add]
    exact iter_fixed _ _ a _
  unfold Answers
  rw [e]
  exact g

def machine := Retain.program (Front.points ())

theorem decides (xs : Word) :
    Answers machine xs (2^2^(6*xs.length+21)) (Pipeline.decideBits xs).1 := by
  apply after Front.decision
  rw [Nat.add_assoc]
  exact Nat.le_refl _

theorem valid_iff (xs : Word) : (Pipeline.decideBits xs).1=true ↔ Valid xs := by
  have e := decides xs
  have b := e.2.2
  rw [e.2.1,Option.some.injEq] at b
  exact b

/-- The same finite generator feeds the concrete machine on every input.
    Only the generator uses its own operation count. -/
theorem composed {L : Language} (h : DoubleTime L) :
    ∃ G : Generator, IsPoly G.limit ∧ ∀ x,
      (G.generate x).2 ≤ G.limit x.length ∧
      ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length) ∧
      Answers machine (G.generate x).1 (2^2^(6*G.limit x.length+21)) (L x) := by
  obtain ⟨G,p,r⟩ := finite_lower h
  refine ⟨G,p,fun x => ⟨(r x).1,(r x).2,?_⟩⟩
  have a := (r x).2
  rw [← a.answer]
  apply after Front.decision
  apply TotalCost.mono
  have l := a.length
  omega

end Foundations.Machine.Full
