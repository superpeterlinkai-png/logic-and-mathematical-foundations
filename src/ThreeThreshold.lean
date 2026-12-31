import ThreeUniversal
import ThreeProbeSplice
set_option autoImplicit false

namespace Foundations.ThreeProbe
open Recall BinaryTree FoundationsCheck
variable {H : Type} {s : Slice H} {h : H}

/-- The minimal *first* failure of finite positive recognition. No restriction on
    the vocabulary, modal count or nesting depth of a proposed test. -/
def FiniteRecognition (k : Nat) :=
  ∃ P : List BForm, ∀ {A : Type} (r : Slice A) (x : A), Memory r →
    ((∀ f, (scopes f).length≤k → FibExt.Sat f → ∃ v, dst r v f 0 x) ↔ Pass r x P)

theorem no_finite_three (P : List BForm) :
    ¬ (∀ {A : Type} (r : Slice A) (x : A), Memory r → (Universal r x ↔ Pass r x P)) := by
  intro e
  obtain ⟨_,r,x,m,_,u,b⟩ := checked ThreeStore.mem ThreeStore.binary
    (fun k => ⟨_,ThreeStore.limit k⟩)
    ((e _ _ ThreeStore.mem).mp ThreeStore.universal)
  exact u ((e r x m).mpr b)

theorem finite_two : FiniteRecognition 2 := by
  refine ⟨[FibExt.formula],fun r x m => ?_⟩
  change FibExt.Universal r x ↔ _
  rw [FibExt.universal_iff m]
  constructor
  · intro b a p
    cases p with
    | head => exact b
    | tail _ u => cases u
  · exact fun u => u _ (.head _)

theorem threshold : FiniteRecognition 2 ∧ ¬FiniteRecognition 3 :=
  ⟨finite_two,fun ⟨P,e⟩ => no_finite_three P e⟩

/-- Universality on binary frames entails a lower bound at *every* exit date. -/
theorem every_exit (m : Memory s) (b : Binary s) (u : Universal s h) (n : Nat) :
    ∃ f : Fin (n+1) → H, (∀ i, FibExt.Leaves s h (f i) n) ∧
      (∀ i j t, s t (f i) (f j)) ∧ ∀ i j, f i=f j → i=j := by
  obtain ⟨_,e⟩ := u (demand n) (Nat.le_of_eq (demand_shape n).1) (demand_sat n)
  exact one_ray m b e

theorem sharp_order :
    Universal ThreeStore.U ThreeStore.base ∧
    (∀ n, Bound ThreeStore.U ThreeStore.base n (2*n+3)) ∧
    (∀ {A : Type} (r : Slice A) (x : A), Memory r → Binary r → Universal r x →
      ∀ n k, Bound r x n k → n+1≤k) := by
  refine ⟨ThreeStore.universal,fun n => ?_,?_⟩
  · rw [show 2*n+3=1+2*(n+1) by omega]
    exact ThreeStore.limit _
  · intro A r x m b u n k e
    exact Nat.le_of_not_lt fun l => fails m b e l u

end Foundations.ThreeProbe
