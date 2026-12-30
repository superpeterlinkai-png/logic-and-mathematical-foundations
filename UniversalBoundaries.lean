import FirstFailure
import ThreeProbe
import NegativeBudget
import OneLetterBasis
set_option autoImplicit false

namespace Foundations.UniversalBoundaries
open Recall BinaryTree ThreeSingle FoundationsCheck
open ThreeStore (U)
variable {H : Type} {s : Slice H} {h : H}

/-- A genuinely different task from bounding the total syntactic occurrences.
    The binary three-occurrence frame fails a four-occurrence formula with
    only two negative occurrences. -/
theorem two_requests (m : Memory s) (b : ThreeProbe.Binary s) (x : H) :
    ¬ ∃ v, dst s v (ArityFamily.test 2) 0 x := by
  intro e
  obtain ⟨w,_,p,q⟩ := (ArityFamily.correspondence m x 2).mp e
  have a (i j : Nat) (r : i≤2) (d : j≤2) := (m.eqv 0).trans ((m.eqv 0).symm (p i r)) (p j d)
  rcases b 0 (w 0) (w 1) (w 2) (a 0 1 (by decide) (by decide)) (a 0 2 (by decide) (by decide))
    with l|l|l
  · exact (by decide : (0:Nat)≠1) (q _ _ (by decide) (by decide) l)
  · exact (by decide : (0:Nat)≠2) (q _ _ (by decide) (by decide) l)
  · exact (by decide : (1:Nat)≠2) (q _ _ (by decide) (by decide) l)

theorem strict :
    ThreeProbe.Universal U ThreeStore.base ∧ ¬ NegativeBudget.Universal U ThreeStore.base 2 := by
  refine ⟨ThreeStore.universal,fun e => two_requests ThreeStore.mem ThreeStore.binary ThreeStore.base ?_⟩
  exact e _ (show negCount true (ArityFamily.test 2)≤2 from Nat.le_refl _) (arb 2)

/-- A countable family of fixed positive tests, each with a fresh assignment,
    recognizes single-formula universality. Also works for k=0. -/
theorem separate (m : Memory s) (x : H) :
    AllForms s x ↔ ∀ k, ∃ v, dst s v (NegativeBudget.check k) 0 x := by
  refine ⟨fun e k => e _ (NegativeBudget.possible k),?_⟩
  intro e a z
  exact (NegativeBudget.criterion m x (negCount true a)).mpr (e _) a (Nat.le_refl _) z

/-- The exact same distinction arises for the one-letter basis. All finite
    subsets are jointly satisfiable, although the whole is not. -/
theorem order_matters :
    (∀ k, ∃ v, dst D v (NegativeBudget.check k) 0 FoundationsCheck.base) ∧
    (∀ P : List BForm, (∀ f ∈ P, OneLetterBasis.Tests f) → Shares D FoundationsCheck.base P) ∧
    ¬∃ v, ∀ n, dst D v (OneLetterBasis.test n) 0 FoundationsCheck.base :=
  ⟨(separate Dmem _).mp all_drift,OneLetterBasis.finite_drift.1,
   fun e => separation.2 ((OneLetterBasis.sequence_iff Dmem _).mpr e)⟩

end Foundations.UniversalBoundaries
