import CellSearch
import ExpFamily
import Lasso
import BridgeGates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Bounded
open Breakpoint Bits Bridge Recall Front
open Lasso (Tests)
attribute [local instance] Tableau.Enum.eqDec
variable {X : Type} {n : X → Nat} {a : X → Word} {w : X → Nat}

/-- Split the input of a uniform one-vertex test into the original word
    and the little-endian string used to decode the supplied vertex. -/
theorem K.index_inputs (h : K n a (fun x => bars (w x))) :
    LinkTo n a (indexWord (w:=w) a) Sigma.fst ∧
      K (fun i : Index w => n i.1) (indexWord a) (fun i => encode i.2) := by
  have s := K.source h.withIndex.input
  exact ⟨⟨s.fst⟩,s.snd⟩

theorem K.ends_inputs (h : K n a (fun x => bars (w x))) :
    LinkTo n a (endsWord (w:=w) a) Sigma.fst ∧
      K (fun i : Ends w => n i.1) (endsWord a) (fun i => encode i.2.1) ∧
      K (fun i : Ends w => n i.1) (endsWord a) (fun i => encode i.2.2) := by
  have len : Small (fun i : Ends w => n i.1) (fun i => w i.1) := h.width_small.pull Sigma.fst
  have both := Small.pair (l:=fun i : Ends w => encode i.2.1) (r:=fun i => encode i.2.2)
    (len.le (fun i => Nat.le_of_eq (Bits.length i.2.1)))
    (len.le (fun i => Nat.le_of_eq (Bits.length i.2.2)))
  have s := K.source (Small.pair (l:=fun i : Ends w => a i.1)
    (r:=fun i => Bounded.pair (encode i.2.1) (encode i.2.2)) (h.input.pull Sigma.fst) both)
  exact ⟨⟨s.fst⟩,s.snd.fst,s.snd.snd⟩

/-- All binary indices are admitted. The hypotheses are on the decoded
    logical vertices, including any repetitions in their representations. -/
structure Diagram (n : X → Nat) (a : X → Word) (φ : X → BForm)
    (t : (x : X) → Tests (Row (φ x))) : Prop where
  width : K n a (fun x => bars (W (φ x)))
  start : Testable (fun i : Index (fun x => W (φ x)) => n i.1) (indexWord a)
    (fun i => ((t i.1).logical (φ i.1)).start
      (Lasso.Code.decode ((t i.1).schedule (φ i.1)) i.2.val).view)
  first : Testable (fun i : Index (fun x => W (φ x)) => n i.1) (indexWord a)
    (fun i => ((t i.1).logical (φ i.1)).first
      (Lasso.Code.decode ((t i.1).schedule (φ i.1)) i.2.val).view)
  second : Testable (fun i : Index (fun x => W (φ x)) => n i.1) (indexWord a)
    (fun i => ((t i.1).logical (φ i.1)).second
      (Lasso.Code.decode ((t i.1).schedule (φ i.1)) i.2.val).view)
  edge : Testable (fun i : Ends (fun x => W (φ x)) => n i.1) (endsWord a)
    (fun i => ((t i.1).logical (φ i.1)).edge
      (Lasso.Code.decode ((t i.1).schedule (φ i.1)) i.2.1.val).view
      (Lasso.Code.decode ((t i.1).schedule (φ i.1)) i.2.2.val).view)

variable {φ : X → BForm} {t : (x : X) → Tests (Row (φ x))}

theorem Diagram.search (h : Diagram n a φ t) :
    RealizableSearch n a (fun x => W (φ x)) (fun x => ((t x).kernel (φ x) 0).search) := by
  refine ⟨h.width,?_,?_,?_,?_⟩
  · apply h.start.toBit
    intro i
    rw [decide_eq_true_eq]
    exact (t i.1).initial_iff (φ i.1) 0 _
  · apply h.first.toBit
    intro i
    rw [decide_eq_true_eq]
    exact (t i.1).green_iff (φ i.1) 0 _
  · apply h.second.toBit
    intro i
    rw [decide_eq_true_eq]
    exact (t i.1).clear_iff (φ i.1) 0 _
  · apply h.edge.toBit
    intro i
    rw [decide_eq_true_eq]
    exact (t i.1).edge_iff (φ i.1) 0 _ _

/-- Gate equality is used only for truth values. All machine space is
    accounted for by the four programs and the compiled graph search. -/
theorem Diagram.goal (h : Diagram n a φ t) : Testable n a (fun x => (t x).Goal (φ x)) := by
  refine h.search.check.test.iff ?_
  intro x
  exact ((t x).kernel (φ x) 0).search.correct.trans
    (((t x).kernel_iff (φ x) 0).trans ((t x).logical_iff (φ x)))

end Foundations.Machine.Bounded
