import PrintResult
import RetainOutput
import RetainReduction
import FullDecision
import RetainSemantics
import LassoStorage
import SampleCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.DTDS
open Alternation Single Tableau

/-- Polynomial-time many-one reductions with the entire output on the input
    tape, head back at zero, at the first halt. -/
def Reduces (L K : Language) :=
  ∃ f : Word → Word, AtOrigin f ∧ ∀ x, K (f x) = L x

def Complete (K : Language) :=
  Standard K ∧ ∀ L, Standard L → Reduces L K

theorem exact_lower (L : Language) (h : Standard L) :
    ∃ G : Generator, AtOrigin (fun x => (G.generate x).1) ∧ IsPoly G.limit ∧
      ∀ x, language (G.generate x).1 = L x ∧
        ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length) ∧
        ∃ t ≤ TotalCost.tower (6*G.limit x.length+22), First solver (G.generate x).1 t (L x) := by
  obtain ⟨G,p,r⟩ := finite_lower ((standard_iff L).mp h)
  refine ⟨G,print_origin (PrintLower.printable G),p,fun x => ?_⟩
  have s := (r x).2
  have y : language (G.generate x).1 = L x := s.answer
  obtain ⟨t,u,k⟩ := solver_standard.2.2 (G.generate x).1
  rw [y] at k
  have le := s.length
  exact ⟨y,s,t,Nat.le_trans u (TotalCost.mono (by omega)),k⟩

theorem complete : Complete language := by
  refine ⟨(standard_iff language).mpr upper,fun L h => ?_⟩
  obtain ⟨G,g,_,a⟩ := exact_lower L h
  exact ⟨_,g,fun x => (a x).1⟩

/-- The semantic language, the concrete decision clock and reductions from
    all deterministic double-exponential time languages, simultaneously. -/
theorem end_to_end :
    (∀ xs, language xs = true ↔ ∃ n : Nat, 0 < n ∧ ∃ f : Agency.Formula (Fin n),
      xs=BitSyntax.packet f ∧ Interpreted.Sat f) ∧
    Complete language ∧ Separate solver ∧
    ∀ xs, ∃ t ≤ TotalCost.tower (6*xs.length+22), First solver xs t (language xs) :=
  ⟨Interpreted.language_iff,complete,solver_standard.1,solver_standard.2.2⟩

open Recall Encoding Lasso.Storage
variable {I : Type} [DecidableEq I] [Enum I] {f : BForm}

theorem signed_profile (i : I) (z : ∃ b, Polarity.inside b true f) :
    ((profile f).1=true ↔ Interpreted.Sat (embed I f)) ∧
    (Interpreted.Sat (embed I f) ↔ Sample.Small f) ∧
    (profile f).2 ≤ 2^(4*nodes f+16) := by
  rw [Interpreted.sat_iff i,profile_eq]
  exact ⟨Bridge.solve_signed i z,Sample.signed_iff i z,by
    have h := profile_peak f
    rw [profile_eq] at h
    exact h⟩

theorem two_profile (i : I) (z : (BinaryTree.scopes f).length ≤ 2) :
    ((profile f).1=true ↔ Interpreted.Sat (embed I f)) ∧
    (Interpreted.Sat (embed I f) ↔ Sample.Small f) ∧
    (profile f).2 ≤ 2^(4*nodes f+16) :=
  signed_profile i (Polarity.unique_sign z true)

end Foundations.Machine.DTDS
