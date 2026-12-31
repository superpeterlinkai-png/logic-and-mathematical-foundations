import ThreeMark
set_option autoImplicit false

namespace Foundations.ThreeProbe
open Recall Recall.BForm BinaryTree FibExt
variable {H : Type}

def Universal (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤3 → FibExt.Sat a → ∃ v, dst s v a 0 h

/-- At each split there are at most two children. -/
def Binary (s : Slice H) :=
  ∀ t x y z, s t x y → s t x z → s (t+1) x y ∨ s (t+1) x z ∨ s (t+1) y z

/-- A uniform bound on the number of names on any ray leaving the distinguished
    ray just after k. No bound on the number of rays in the offshoot. -/
def Bound (s : Slice H) (h : H) (k b : Nat) :=
  ∃ c : H → Fin b, ∀ x y, Leaves s h x k → Leaves s h y k →
    (∀ t, s t x y) → c x=c y → x=y

end Foundations.ThreeProbe