import ExpPlan
import ColumnLocal
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding Lasso Breakpoint.Clock
open Bridge (holds label bit R localTest)
variable {φ : X → BForm} {E S : (x:X) → Probe (φ x)}
  {j : Y → X} {d : Y → Word}
  {q r : (x:X) → RowF (φ x)} {U V : (x:X) → RowSet (φ x)}


attribute [local instance] Tableau.Enum.eqDec
namespace Input
theorem member (h : Input n a φ)
    (hU : K n a (fun x => Keys.vector (U x)))
    (hq : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => holds (U x) (q x)) :=
  h.text.maskEntry h.bound hU hq

theorem edges (h : Input n a φ)
    (hq : K n a (fun x => Keys.vector (q x))) (hr : K n a (fun x => Keys.vector (r x))) :
    Testable n a (fun x => R (q x) (r x)) := by
  refine h.columns.all (p:=fun x z => Bridge.link (q x) (r x) z.val) ?_
  intro Y j d z δ hz
  exact (h.map δ).text.link hz.colRaw (fun y => (z y).property) (hq.atBase δ) (hr.atBase δ)

theorem valid (h : Input n a φ) (hU : K n a (fun x => Keys.vector (U x))) :
    Testable n a (fun x => Bridge.OK (holds (U x))) := by
  refine h.rows.all (p:=fun x q => holds (U x) q →
    ∀ z : Bridge.Col (φ x), localTest (holds (U x)) q z.val) ?_
  intro Y j d q δ hq
  have t := h.map δ
  refine (t.member (hU.atBase δ) hq).imp
    (t.columns.all (p:=fun y z => localTest (holds (U (j y))) (q y) z.val) ?_)
  intro Z i e z ε hz
  have w := t.map ε
  exact w.text.one w.bound hz.colRaw (fun v => (z v).property) (hq.atBase ε)
    (hU.atBase (δ.trans ε))

theorem fromTo (h : Input n a φ)
    (hU : K n a (fun x => Keys.vector (U x))) (hV : K n a (fun x => Keys.vector (V x))) :
    Testable n a (fun x => ∀ y, holds (V x) y → ∃ z, holds (U x) z ∧ R z y) := by
  refine h.rows.all (p:=fun x y => holds (V x) y → ∃ z, holds (U x) z ∧ R z y) ?_
  intro Y j d y δ hy
  have t := h.map δ
  refine (t.member (hV.atBase δ) hy).imp
    (t.rows.some (p:=fun w z => holds (U (j w)) z ∧ R z (y w)) ?_)
  intro Z i e z ε hz
  have w := t.map ε
  exact (w.member (hU.atBase (δ.trans ε)) hz).both (w.edges hz (hy.atBase ε))
end Input

end Foundations.Machine.Bounded
