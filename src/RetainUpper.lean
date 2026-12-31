import RetainSingleRun
import RetainFinite
import FrontComplete
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Single
open Tableau Alternation Link
attribute [local instance] Enum.eqDec
variable {I : Type}

def language : Language := fun xs => (Pipeline.decideBits xs).1

theorem language_iff (xs : Word) :
    language xs = true ↔ ∃ n : Nat, 0 < n ∧ ∃ f : Agency.Formula (Fin n),
      xs=BitSyntax.packet f ∧ Sat f :=
  (Pipeline.specification xs).1

theorem raw_input [DecidableEq I] (xs : Word) : input (I:=R I) .src xs = raw xs := by
  funext i;cases i <;> rfl

theorem quadratic {n k N : Nat} (le : 2*(n+k)+2 ≤ N) :
    (2*(n+k)+2)*k+1 ≤ N^2 := by
  rw [Nat.pow_two]
  have a := Nat.mul_le_mul le (show k+1 ≤ N by omega)
  rw [Nat.mul_succ] at a
  omega

theorem room {n k N a r : Nat} (large : 64 ≤ N) (small : n ≤ N)
    (bound : k ≤ N^a+(N^(r+74)+1)+1) :
    2*(n+k)+2 ≤ N^(max a (r+74)+3) := by
  have aa := Retain.promote large (Nat.le_max_left a (r+74))
  have bb := Retain.promote large (Nat.le_max_right a (r+74))
  have cc := Retain.promote large (show 1 ≤ max a (r+74) by omega)
  rw [Nat.pow_one] at cc
  have h := Retain.high large (max a (r+74))
  exact Nat.le_trans (by omega) (Retain.promote large
    (show max a (r+74)+1 ≤ max a (r+74)+3 by omega))

theorem final_bound {xs : Word} {k a r j : Nat}
    (bound : k ≤ scale xs^a+(scale xs^(r+74)+1)+1)
    (exp : max a (r+74)+3 ≤ 2^j) :
    (2*(xs.length+k)+2)*k+1 ≤ TotalCost.tower (6*xs.length+8+j+1) := by
  have e := Front.minimum xs
  have b := room (by omega : 64 ≤ scale xs) e.2 bound
  have n := Nat.le_trans b (TotalCost.absorb (6*xs.length+8) exp)
  exact Nat.le_trans (quadratic n) (TotalCost.absorb _ (by decide : 2 ≤ 2^1))

variable [Enum I] [DecidableEq I]

def oneTape (p : Cmd (R I)) := compile p.stack p.entry .src .ans

theorem end_to_end {pre p : Cmd (R I)} {a r j : Nat}
    (f : Prepares pre a) (h : TestsAll p r) (exp : max a (r+74)+3 ≤ 2^j) :
    Decides (oneTape (main pre p)) (fun n => 6*n+8+j+1) language := by
  intro xs
  obtain ⟨d,⟨k,exec,bound⟩,answer⟩ := whole f h xs
  let P := main pre p
  have run : iter P.stack.step k (P.entry,input .src xs) = (P.exit,d) := by
    rw [raw_input];exact P.correct exec
  obtain ⟨t,l,z⟩ := simulation P.stack P.entry .src .ans xs k P.exit d (language xs)
    run rfl answer
  exact ⟨t,Nat.le_trans l (final_bound bound exp),z⟩

def solver := oneTape (Retain.program (Front.points ()))

def exponent (n : Nat) := 6*n+22

theorem decides : Decides solver exponent language := by
  have z := end_to_end (j:=13) Front.prepares Front.testsAll (by decide)
  exact z

theorem polynomial : IsPoly exponent := .add (.mul (.const 6) .id) (.const 22)

theorem upper : DoubleTime language := by
  exact ⟨_,_,inferInstance,inferInstance,stateEq (Retain.program (Front.points ())),
    inferInstance,solver,exponent,polynomial,decides⟩

end Foundations.Machine.Single
