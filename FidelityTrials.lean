import FidelityWitness
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Fidelity
open Singleton Singleton.F Guarded Knowledge
variable {A : Scope} {S T U : Profile A} {m x y z : RowB A}

namespace Trials
def triple : Scope := ⟨Fin 3,[0,1,2],fun i => by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> simp⟩

instance dec : DecidableEq triple.val := inferInstanceAs (DecidableEq (Fin 3))
def all3 : RowB triple := fun _ => true
def unrestricted : Profile triple := fun _ => true
def even : Profile triple := fun x =>
  let y : Fin 3 → Bool := x
  (y 0 != y 1) == y 2
def odd : Profile triple := fun x => !even x

theorem all_three_needed :
    (shortest even odd all3).map size=[3] ∧
    (lost even odd all3).length=4 ∧ (lost odd even all3).length=4 := by decide

theorem partial_reading :
    audit even unrestricted unrestricted all3=true ∧
    audit even even unrestricted all3=false ∧
    audit even unrestricted odd all3=false := by decide

open Knowledge.Tests

instance decPair : DecidableEq pair.val := inferInstanceAs (DecidableEq Bool)
def full : RowB pair := fun _ => true
def left : RowB pair := fun i => !(show Bool from i)
def agreeRows : Profile pair := fun x =>
  let y : Bool → Bool := x
  y false == y true

def evidence : Profile pair := table true [agree] (A:=pair) viewPair
def reversed : Profile pair := table true [.neg agree] (A:=pair) viewPair
end Trials
end Foundations.Fidelity
