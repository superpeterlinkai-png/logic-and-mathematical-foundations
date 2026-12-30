import TwoFinite
import TwoRecords
import ThreeWidth
set_option autoImplicit false
namespace Foundations.Sharp
open Recall Recall.BForm Encoding BinaryTree Blocks Polarity Two.Grid TraceGame

/-- Unlimited occurrence count, provided the strictly nested occurrences
    do not mix signs. Vacuous formulas are excluded by Forces. -/
theorem mixed {a : BForm} (q : Forces a) : ¬∃ b, inside b true a := by
  rintro ⟨b,d⟩
  obtain ⟨S,u,w,g,m,e⟩ := q.1
  exact leaves m g b (q.2 (spine_mem m g b) ((spine_transfer m w g b a 0).1 d e))

theorem query_sign {v a : BForm} (x : depth v=0) (y : depth a=0) :
    inside false true (query v a) := by
  have l := empty (pure_scopes _ x)
  have r := empty (pure_scopes _ y)
  change mono false (conj v (always (implies a (neg (box (atom 0))))))
  exact ⟨l _,⟨⟨r _,rfl,trivial⟩,trivial,trivial⟩⟩

theorem all_outputs {k : Nat} {f : Finite k 2} (a : Avoid f) :
    Forces (Three.full f) ∧ (¬ ∃ b, inside b true (Three.full f)) ∧
    (scopes (Three.full f)).length=3 := by
  obtain ⟨v,h,m,e,_⟩ := Three.width_upper a
  have q : Forces (Three.full f) :=
    ⟨⟨_,_,_,_,m,e⟩,fun mem t => all_split mem t⟩
  exact ⟨q,mixed q,(Three.shape_bound f).2.1⟩
end Foundations.Sharp
