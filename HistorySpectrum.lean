import Design
import SixFailure
import TightFibre
import HigherInner
/-! Full spectrum for historical necessity with arbitrary per-formula valuations.
    The bounds concern occurrences, not length or running time. -/
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall BinaryTree ThreeProbe FoundationsCheck

theorem optimal (k b : Nat) :
    (∃ P : List BForm, P.length≤2 ∧ (∀ a ∈ P, (scopes a).length≤b) ∧
      ∀ {A : Type} (r : Slice A) (o : A), Memory r →
        (LogCheck.Universal k r o ↔ Pass r o P)) ↔ ¬Gap k ∧ k≤b := by
  constructor
  · rintro ⟨P,_,u,h⟩
    exact ⟨(finite_iff k).mp ⟨P,h⟩,lower (fun a => a ∈ P) u h⟩
  rintro ⟨c,d⟩
  obtain ⟨l,u,h⟩ := valid ((read_band k).mpr c)
  exact ⟨suite k,l,fun a p => Nat.le_trans (Nat.le_of_eq (u a p).2.1) d,h⟩

theorem classification (k : Nat) :
    (FiniteRecognition k ↔ ¬∃ p, 0<p ∧ k=2^p+p) ∧
    (Adaptive k ↔ FiniteRecognition k) ∧
    (FiniteRecognition k ↔ ∃ a, ∀ {A : Type} (r : Slice A) (o : A), Memory r →
      (LogCheck.Universal k r o ↔ ∃ v, dst r v a 0 o)) ∧
    SharpStep k :=
  ⟨finite_iff k,(adaptive_iff k).trans (finite_iff k).symm,Higher.single_iff k,all_steps k⟩

end Foundations.Spectrum
