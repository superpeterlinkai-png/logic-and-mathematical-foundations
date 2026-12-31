import Preparation
import Challenge
set_option autoImplicit false
namespace Foundations.Review
open TurnOrder.Challenge Encoding Tableau TotalCost Preparation BitSyntax
variable {k m r : Nat}

def translate (D : Input k m r) := embed (Fin 1) D.target

def costLimit (n : Nat) := 2 + Input.bound n * (2*((n+1)+2)+4*1+7)

theorem target_bits (D : Input k m r) :
    (packet (translate D)).length ≤ costLimit D.length := by
  have z := (bytes _ [] (names D.output)).2
  have a := (D.target_lengths (Fin 1)).1
  have l : m ≤ D.length := by unfold Input.length;omega
  have b := Nat.mul_le_mul a
    (show 2*(m+1+2)+4*1+7 ≤ 2*(D.length+1+2)+4*1+7 by omega)
  change (parts (translate D)).length * _ ≤ _ at b
  change (write (translate D) []).length ≤ (parts (translate D)).length *
    (2*(m+1+2)+4*1+7) + 0 at z
  rw [packet,unary_length,costLimit]
  omega

def solve (D : Input k m r) := search (holders (0 : Fin 1)) (translate D)

theorem simultaneous (D : Input k m r) :
    (D.Wins ↔ ¬Sat (translate D)) ∧
    ((solve D).1=false ↔ D.Wins) ∧ depth D.target = 2 ∧
    (packet (translate D)).length ≤ costLimit D.length ∧
    (solve D).2 ≤ tower (6*(packet (translate D)).length+7) ∧
    (Singleton.Provable (Decision.sentence D.output) ↔ D.Wins) ∧
    (Repair.Repaired (Decision.sentence D.output) ↔ D.Wins) := by
  have h := by_bits (0 : Fin 1) (translate D)
  have c := D.complement (0 : Fin 1)
  refine ⟨c,?_,D.target_size.1,target_bits D,h.2,D.old,D.repaired⟩
  rw [← Bool.not_eq_true,solve,h.1]
  exact c.symm

end Foundations.Review
