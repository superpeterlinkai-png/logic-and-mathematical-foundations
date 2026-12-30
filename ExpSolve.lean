import ExpGraph
import BridgeSearch
import ColumnResult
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

theorem branch (h : Input n a φ)
    (hU : K n a (fun x => Keys.vector (U x))) (hq : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => (Bridge.suffix (U x) (q x)).1=true) := by
  have p : Plan n a φ (fun _ _ _ => false)
      (fun x v r => (Bridge.first (U x) (q x) v r).out) := by
    refine ⟨h,?_,?_⟩
    · intro Y j d V r _ _ hr
      exact (Bit.const hr false).test
    · intro Y j d V r δ hv hr
      have w := h.map δ
      exact ((w.edges (hq.atBase δ) hr).both
        (w.fromTo (hU.atBase δ) hv)).iff (fun _ => (Bridge.first_iff ..).symm)
  exact p.diagram.goal.iff (fun x => (Tests.correct _ _ (Bridge.base (φ x))).symm)

theorem readFormula (h : Input n a φ) : K n a (fun x => PrintLower.raw (φ x)) :=
  h.text.tail.tail

theorem result (h : Input n a φ) :
    Testable n a (fun x => (Bridge.solve (φ x)).1=true) := by
  have p : Plan n a φ (fun _ v r => (Bridge.suffix v r).1)
      (fun x _ r => label r (φ x)) := by
    refine ⟨h,?_,?_⟩
    · intro Y j d V r δ hv hr
      exact (h.map δ).branch hv hr
    · intro Y j d V r δ _ hr
      have w := h.map δ
      exact (w.text.label w.readFormula (fun _ => Layers.own (Bridge.whole _)) hr).iff
        (fun _ => (Bridge.label_iff ..).symm)
  exact p.diagram.goal.iff (fun x => (Tests.correct _ _ (Bridge.reserve (φ x))).symm)
end Input

theorem onFragment : OnFragment := by
  intro X n a φ h e
  exact h.result.iff (fun x => (Bridge.two_result (0 : Fin 1) (e x)).1)

theorem upper : Single.StandardSpace language := upper_of onFragment

theorem complete : Complete language := complete_of onFragment

end Foundations.Machine.Bounded
