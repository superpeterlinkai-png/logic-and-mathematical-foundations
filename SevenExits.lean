import HigherQuad
import LogFrontier
set_option autoImplicit false
namespace Foundations.Higher
open Recall

def Exits {H : Type} (s : Slice H) (h : H) (d : Nat) :=
  ∀ t, ∃ x : Fin d → H, (∀ i, FibExt.Leaves s h (x i) t) ∧
    ∀ i j, s (t+1) (x i) (x j) → i=j

end Foundations.Higher
