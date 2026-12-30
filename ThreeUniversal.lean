import ThreeTrack
import ThreePolarity
set_option autoImplicit false
namespace Foundations.ThreeStore
open Recall Recall.BForm BinaryTree FoundationsCheck Classical
variable {H : Type} {s : Slice H} {x y : H} {t i : Nat}

def agree (C : Nat → H → Bool) (t : Nat) (x y : H) :=
  ∀ i, i≤t → C i x=C i y

noncomputable def colour (s : Slice H) (v : Val H) (q : BForm) (i : Nat) (x : H) :=
  decide (dst s v (box q) i x)

theorem identical (v : Val H) (q : BForm) (i : Nat) :
    colour s v q i x=colour s v q i y ↔ (dst s v (box q) i x ↔ dst s v (box q) i y) := by
  simp [colour,decide_eq_decide]

theorem previous (m : Memory s) (v : Val H) (q : BForm) (e : s t x y) :
    agree (colour s v q) t x y :=
  fun _ l => (identical ..).mpr (equal m (earlier m e l) q v)

def Suits (s : Slice H) (v : Val H) (q a : BForm) (t : Nat) (x y : H) :=
  agree (colour s v q) t x y ∧
  ∀ z, agree (colour s v q) t x z → ¬dst s v (box a) t z → ¬dst s v a t y

theorem suits (m : Memory s) (v : Val H) (q a : BForm) (t : Nat) (x : H) :
    ∃ y, Suits s v q a t x y := by
  by_cases b : ∃ y, agree (colour s v q) t x y ∧ ¬dst s v a t y
  · obtain ⟨y,u,r⟩ := b
    exact ⟨y,u,fun _ _ _ => r⟩
  refine ⟨x,fun _ _ => rfl,fun z d p => False.elim (p ?_)⟩
  intro y r
  exact Classical.byContradiction fun g =>
    b ⟨y,fun i l => (d i l).trans (previous m v q r i l),g⟩

theorem routes (m : Memory s) (h : H) (v : Val H) (q f₁ f₂ g : BForm) :
    ∃ π, π base=h ∧ ThreePolarity.Routes s v U base π q f₁ f₂ g := by
  let D : Task H := ⟨h,colour s v q,fun t x => (suits m v q g t x).choose,
    fun t => (suits m v q f₁ t h).choose,fun t => (suits m v q f₂ t h).choose⟩
  have d : Sound D :=
    ⟨fun t a i l => ((suits m v q g t a).choose_spec.1 i l).symm,
      fun t i l => ((suits m v q f₁ t h).choose_spec.1 i l).symm,
      fun t i l => ((suits m v q f₂ t h).choose_spec.1 i l).symm⟩
  refine ⟨read D,initial D,?_,?_,?_,?_⟩
  · intro t x y l
    apply (identical ..).mp
    change D.col t (read D x)=D.col t (read D y)
    rw [read_correct D d,read_correct D d,bank_eq D (show through t x.bits y.bits from l)]
  · intro n e
    obtain ⟨y,l,r⟩ := enter₁ D n
    rw [initial] at e
    exact ⟨y,l,by rw [r];exact (suits m v q f₁ n h).choose_spec.2 h (fun _ _ => rfl) e⟩
  · intro n e
    obtain ⟨y,l,r⟩ := enter₂ D n
    rw [initial] at e
    exact ⟨y,l,by rw [r];exact (suits m v q f₂ n h).choose_spec.2 h (fun _ _ => rfl) e⟩
  · intro x n e
    obtain ⟨y,l,r⟩ := add D x n
    refine ⟨y,l,?_⟩
    rw [r]
    refine (suits m v q g n (bank D x.bits n 0)).choose_spec.2 (read D x) ?_ e
    intro i b
    exact (history D d x.bits n 0 (positive ..) i b).trans (read_correct D d x i).symm

theorem universal : ThreeProbe.Universal U base :=
  ThreePolarity.sufficient mem marked (routes Tmem root)

end Foundations.ThreeStore
