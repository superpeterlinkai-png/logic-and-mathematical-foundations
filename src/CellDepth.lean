import CellChecks

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.Machine.CellChecks
open Breakpoint

def line (w : Nat) : Search (Fin (2^w)) :=
  ⟨fun _ => True,fun x y => x.val+1=y.val,fun _ => True,fun _ => True⟩

instance lineDec (w : Nat) : DecidableRel (line w).edge :=
  fun x y => inferInstanceAs (Decidable (x.val+1=y.val))

/-- A directed line tests the exact maximum distance recognized by each
    depth, independently of the general loop-shortening argument. -/
theorem line_reach (w j : Nat) (x y : Fin (2^w)) :
    (line w).reach j x y=true ↔ x.val≤y.val ∧ y.val≤x.val+2^j := by
  rw [Search.reach_iff]
  induction j generalizing x y with
  | zero =>
    rw [Nat.pow_zero,Search.unit]
    change x=y ∨ x.val+1=y.val ↔ _
    omega
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_two,Search.split]
    simp only [ih]
    constructor
    · rintro ⟨z,⟨_,_⟩,_,_⟩;omega
    · intro h
      refine ⟨⟨min y.val (x.val+2^j),Nat.lt_of_le_of_lt (Nat.min_le_left ..) y.isLt⟩,?_⟩
      dsimp only
      omega

/-- For every width at least two, reducing the allowed depth by one
    already loses a reachable pair. -/
theorem depth_tight (w : Nat) :
    ∃ x y, (line (w+2)).reach (w+2) x y=true ∧ (line (w+2)).reach (w+1) x y=false := by
  have t : 1 < 2^(w+1) := by
    rw [Nat.pow_succ]
    have h := Nat.two_pow_pos w
    omega
  have d : 2^(w+2)=2^(w+1)*2 := Nat.pow_succ _ _
  refine ⟨⟨0,by omega⟩,⟨2^(w+2)-1,by omega⟩,?_⟩
  rw [line_reach,Bool.eq_false_iff,Ne,line_reach]
  dsimp only
  omega

end Foundations.Machine.CellChecks
