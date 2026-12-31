import HigherPorts
set_option autoImplicit false

namespace Foundations.Higher
open Recall

/-- A class has at most four successor classes. -/
def Quad {H : Type} (s : Slice H) :=
  ∀ t x, ∃ c : H → Fin 4, ∀ y z, s t x y → s t x z → c y=c z → s (t+1) y z

end Foundations.Higher
