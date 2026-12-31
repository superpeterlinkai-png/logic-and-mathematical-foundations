import MachineLink
set_option autoImplicit false

namespace Foundations.Rectangular
open Tableau Agency
variable {I X : Type} {M : I → X → X → Prop} {S : X → Prop}

/-- The usual independent choice condition, relative to a set S. -/
def Joint (S : X → Prop) (M : I → X → X → Prop) :=
  ∀ u : I → X, (∀ i, S (u i)) → ∃ y, S y ∧ ∀ i, M i (u i) y

/-- One row is the base, another supplies one coordinate. -/
def Swap (S : X → Prop) (M : I → X → X → Prop) :=
  ∀ x, S x → ∀ y, S y → ∀ i, ∃ z, S z ∧ M i y z ∧ ∀ j, j≠i → M j x z

theorem swap_of_joint (a : Joint S M) : Swap S M := by
  let _ := Classical.typeDecidableEq I
  intro x b y c i
  obtain ⟨z,h,t⟩ := a (fun j => if j=i then y else x) (fun j => by
    dsimp only
    split
    · exact c
    · exact b)
  exact ⟨z,h,by simpa only [if_pos rfl] using t i,fun j e => by
    simpa only [if_neg e] using t j⟩

/-- Only transitivity is needed when extending a finite partial choice.
    The list can contain repeated indices. -/
theorem partial_choice (tr : ∀ i x y z, M i x y → M i y z → M i x z)
    (a : Swap S M) (u : I → X) (b : ∀ i, S (u i)) (x : X) (e : S x)
    (l : List I) : ∃ y, S y ∧ ∀ i ∈ l, M i (u i) y := by
  induction l with
  | nil => exact ⟨x,e,fun _ h => by cases h⟩
  | cons i l ih =>
    obtain ⟨y,h,t⟩ := ih
    obtain ⟨z,g,p,q⟩ := a y h (u i) (b i) i
    refine ⟨z,g,fun j r => ?_⟩
    by_cases d : j=i
    · subst j;exact p
    · exact tr j _ y z (t j ((List.mem_cons.mp r).resolve_left d)) (q j d)

theorem joint_iff [Enum I] (i : I) (tr : ∀ k x y z, M k x y → M k y z → M k x z) :
    Joint S M ↔ Swap S M := by
  refine ⟨swap_of_joint,fun a u b => ?_⟩
  obtain ⟨y,h,t⟩ := partial_choice tr a u b _ (b i) Enum.vals
  exact ⟨y,h,fun j => t j (Enum.all j)⟩

variable [DecidableEq I] [Enum I] {f : Formula I}

def Local (d : Holders I) (T : Table f) :=
  (∀ i, ∃ x, T x = true ∧ x.1.2 i = true) ∧
  Swap (fun x => T x=true) (Act d) ∧
  ∀ x, T x=true → ∀ j : Col f, Test d T x j.val

theorem good (d : Holders I) (T : Table f) : Good d T ↔ Local d T :=
  and_congr Iff.rfl (and_congr (joint_iff (S:= fun x => T x=true) (M:=Act d) d.l (fun k _ _ _ => (actEq d k).trans)) Iff.rfl)

end Foundations.Rectangular
