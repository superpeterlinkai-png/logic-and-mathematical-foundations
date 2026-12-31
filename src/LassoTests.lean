import LassoSpec
import BreakpointSpace
set_option autoImplicit false
namespace Foundations.Lasso
open Recall Encoding Tableau
variable {Q : Type}

/-- 五个可执行测试。首层条件和出口可以同时读本层及其指定类型。 -/
structure Tests (Q : Type) where
  lab : Q → BForm → Bool
  ok : (Q → Bool) → Bool
  step : Q → Q → Bool
  exit : (Q → Bool) → Q → Bool
  start : (Q → Bool) → Q → Bool

/-- 仅用于语义规格。程序解码时由有限位串直接读取掩码。 -/
noncomputable def asBool (U : Q → Prop) : Q → Bool := by
  let _ := Classical.propDecidable
  exact fun q => decide (U q)

theorem asBool_iff (U : Q → Prop) (q : Q) : asBool U q = true ↔ U q := by
  let _ := Classical.propDecidable
  simp only [asBool, decide_eq_true_eq]

theorem asBool_mask (v : Q → Bool) : asBool (fun q => v q = true) = v := by
  funext q
  apply Bool.eq_iff_iff.mpr
  exact asBool_iff _ q

def Tests.Goal (t : Tests Q) (f : BForm) :=
  Spec (fun q a => t.lab q a=true) f (fun U => t.ok (asBool U)=true)
    (fun q y => t.step q y=true) (fun U x => t.exit (asBool U) x=true)
    (fun U x => t.start (asBool U) x=true)

def width (Q : Type) [Enum Q] (f : BForm) :=
  (Enum.vals (A:=Q)).length + 2*(Enum.vals (A:=Q)).length*(nodes f+1)

/-- 每次局部检查可单独调用外部测试。其余空间按扫描栈及可达性递归栈计。 -/
def bill (w : Nat) := 20 * Breakpoint.frame w + (w+2) * Breakpoint.frame w

end Foundations.Lasso
