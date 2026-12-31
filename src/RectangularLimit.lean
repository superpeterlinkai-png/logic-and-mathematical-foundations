import Rectangular
set_option autoImplicit false
namespace Foundations.Rectangular
open Tableau
variable {I X : Type} {M : I → X → X → Prop} {S : X → Prop}

/-- Only families of coordinate constraints from admissible rows occur here. -/
def Compact (S : X → Prop) (M : I → X → X → Prop) :=
  ∀ u : I → X, (∀ i, S (u i)) →
    (∀ l : List I, ∃ y, S y ∧ ∀ i ∈ l, M i (u i) y) →
    ∃ y, S y ∧ ∀ i, M i (u i) y

theorem joint_compact (i : I) (tr : ∀ k x y z, M k x y → M k y z → M k x z) :
    Joint S M ↔ Swap S M ∧ Compact S M := by
  refine ⟨fun h => ⟨swap_of_joint h,fun u a _ => h u a⟩,?_⟩
  rintro ⟨p,c⟩ u h
  exact c u h (partial_choice tr p u h (u i) (h i))

def finiteSupport (x : I → Prop) := ∃ l : List I, ∀ i, x i → i ∈ l
def agree (i : I) (x y : I → Prop) := x i ↔ y i

theorem coord (i : I) : Equivalence (agree i) :=
  ⟨fun _ => Iff.rfl,fun e => Iff.symm e,fun a b => Iff.trans a b⟩

theorem exchange : Swap (finiteSupport (I:=I)) agree := by
  rintro x ⟨l,a⟩ y _ i
  refine ⟨fun j => (j=i ∧ y j) ∨ (j≠i ∧ x j),⟨i::l,?_⟩,?_,?_⟩
  · rintro j (⟨rfl,_⟩|⟨_,b⟩)
    · exact .head _
    · exact .tail _ (a j b)
  · simp [agree]
  · intro j h
    simp [agree,h]

theorem support_iff :
    Joint (finiteSupport (I:=I)) agree ↔ Nonempty (Enum I) := by
  constructor
  · intro p
    obtain ⟨x,⟨l,c⟩,e⟩ := p (fun i j => j=i)
      (fun i => ⟨[i],fun j h => by cases h;exact .head _⟩)
    exact ⟨⟨l,fun j => c j ((e j).mp rfl)⟩⟩
  · rintro ⟨u⟩ v _
    exact ⟨fun i => v i i,⟨u.vals,fun i _ => u.all i⟩,fun _ => Iff.rfl⟩

def Universal (I : Type) :=
  ∀ (A : Type) (T : A → Prop) (R : I → A → A → Prop),
    (∀ i, Equivalence (R i)) → Swap T R → Joint T R

theorem exact_scope (i : I) : Universal I ↔ Nonempty (Enum I) := by
  refine ⟨fun h => support_iff.mp (h _ _ agree coord exchange),?_⟩
  rintro ⟨e⟩ A T R a p
  letI := e
  exact (joint_iff (M:=R) i (fun k _ _ _ => (a k).trans)).mpr p

theorem missing (l : List Nat) : ∃ n, ¬n ∈ l := by
  have bound : ∃ m, ∀ j ∈ l, j<m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x s step =>
      obtain ⟨m,r⟩ := step
      refine ⟨m+x+1,fun j e => ?_⟩
      rcases List.mem_cons.mp e with rfl|b
      · omega
      · have := r j b;omega
  obtain ⟨m,r⟩ := bound
  exact ⟨m,fun e => Nat.lt_irrefl _ (r m e)⟩

theorem countable_failure :
    Swap (finiteSupport (I:=Nat)) agree ∧ ¬Joint (finiteSupport (I:=Nat)) agree := by
  refine ⟨exchange,fun z => ?_⟩
  obtain ⟨e⟩ := support_iff.mp z
  obtain ⟨n,a⟩ := missing e.vals
  exact a (e.all n)

end Foundations.Rectangular
