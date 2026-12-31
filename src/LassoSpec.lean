import BreakpointClock
set_option autoImplicit false
namespace Foundations.Lasso
open Recall
variable {Q : Type}

/-- 相邻层的回溯条件，只要求后层每个类型在前层有前驱。 -/
def Prev (R : Q → Q → Prop) (U : Nat → Q → Prop) :=
  ∀ t y, U (t+1) y → ∃ x, U t x ∧ R x y

/-- 只描述一个类中的时间边。出口接入的类另行检查。 -/
def graph (lab : Q → BForm → Prop) (R : Q → Q → Prop) (U : Nat → Q → Prop)
    (h : Prev R U) : Layers.Graph Unit Q where
  color := fun _ => ()
  lab := lab
  live := U
  edge _ := R
  parent := fun _ _ _ _ _ _ _ _ => rfl
  prev := h

/-- 每个活类型可公平延续或有限步后离开，指定的路径始终留在本类。 -/
def Spec (lab : Q → BForm → Prop) (f : BForm) (OK : (Q → Prop) → Prop)
    (R : Q → Q → Prop) (exit start : (Q → Prop) → Q → Prop) :=
  ∃ (U : Nat → Q → Prop) (h : Prev R U) (p : Nat → Q),
    (∀ t, OK (U t)) ∧
    (graph lab R U h).ExitCover f (fun t => exit (U t)) ∧
    (graph lab R U h).Good f p 0 ∧ start (U 0) (p 0)

end Foundations.Lasso
