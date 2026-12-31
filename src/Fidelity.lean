import Knowledge
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Fidelity
open Singleton Singleton.F Guarded Knowledge
variable {A : Scope}
abbrev Profile (A : Scope) := RowB A → Bool

def Same (m x y : RowB A) := ∀ i, m i=true → x i=y i
def Extends (S T : Profile A) (m : RowB A) :=
  ∀ x, S x=true → ∃ y, T y=true ∧ Same m x y
def Local (m : RowB A) (P : RowB A → Prop) :=
  ∀ x y, Same m x y → (P x ↔ P y)
def Entails (S : Profile A) (C P : RowB A → Prop) :=
  ∀ x, S x=true → C x → P x

variable {S T U : Profile A} {m x y z : RowB A}

theorem Same.refl (m x : RowB A) : Same m x x := fun _ _ => rfl
theorem Same.symm (h : Same m x y) : Same m y x := fun i e => (h i e).symm
theorem Same.trans (h : Same m x y) (g : Same m y z) : Same m x z :=
  fun i e => (h i e).trans (g i e)

theorem Extends.trans (h : Extends S T m) (g : Extends T U m) : Extends S U m := by
  intro x e
  obtain ⟨y,b,c⟩ := h x e
  obtain ⟨z,d,f⟩ := g y b
  exact ⟨z,d,c.trans f⟩

/-- All consequences survive in the reverse direction, even when the same
    observable background condition is imposed on both sides. -/
theorem contextual (S T : Profile A) (m : RowB A) :
    Extends S T m ↔ ∀ C P, Local m C → Local m P → Entails T C P → Entails S C P := by
  constructor
  · intro h C P u v a x e b
    obtain ⟨y,d,g⟩ := h x e
    exact (v x y g).mpr (a y d ((u x y g).mp b))
  · intro h x e
    let P (y : RowB A) := ∃ z, T z=true ∧ Same m y z
    have l : Local m P := by
      intro y z g
      exact ⟨fun ⟨w,t,b⟩ => ⟨w,t,g.symm.trans b⟩,
        fun ⟨w,t,b⟩ => ⟨w,t,g.trans b⟩⟩
    exact h (fun _ => True) P (fun _ _ _ => Iff.rfl) l
      (fun y a _ => ⟨y,a,Same.refl _ _⟩) x e trivial

/-- A lower set of readings is required. An upper set describes what the
    evidence permits. Unresolved readings need not be silently settled. -/
def Fits (lo hi target : Profile A) (m : RowB A) :=
  Extends lo target m ∧ Extends target hi m

theorem possible (lo hi : Profile A) (m : RowB A) :
    (∃ T, Fits lo hi T m) ↔ Extends lo hi m :=
  ⟨fun ⟨_,h,g⟩ => h.trans g,fun h => ⟨lo,fun x e => ⟨x,e,Same.refl _ _⟩,h⟩⟩

theorem pipeline {lo hi : Profile A} (h : Fits lo hi S m) (a : Extends S T m)
    (b : Extends T S m) : Fits lo hi T m := ⟨h.1.trans a,b.trans h.2⟩

theorem at_model (S : Profile A) (m : RowB A) (r : Bool) (L : List F) (q : A.val → F) :
    Extends S (table r L q) m ↔ ∀ x, S x=true → ∃ w : World r,
      models L w ∧ ∀ i, m i=true → (holds w (q i) ↔ x i=true) := by
  constructor
  · intro h x e
    obtain ⟨y,t,s⟩ := h x e
    obtain ⟨w,u,v⟩ := (table_iff ..).mp t
    exact ⟨w,u,fun i a => by rw [s i a];exact v i⟩
  · intro h x e
    obtain ⟨w,t,s⟩ := h x e
    exact ⟨row q w,(table_iff ..).mpr ⟨w,t,row_reads q w⟩,fun i a =>
      Bool.eq_iff_iff.mpr ((s i a).symm.trans (row_reads q w i))⟩

theorem from_model (T : Profile A) (m : RowB A) (r : Bool) (L : List F) (q : A.val → F) :
    Extends (table r L q) T m ↔ ∀ w : World r, models L w → ∃ y, T y=true ∧
      ∀ i, m i=true → (holds w (q i) ↔ y i=true) := by
  constructor
  · intro h w t
    obtain ⟨y,d,z⟩ := h (row q w) ((table_iff ..).mpr ⟨w,t,row_reads q w⟩)
    exact ⟨y,d,fun i a => by rw [← z i a];exact row_reads q w i⟩
  · intro h x e
    obtain ⟨w,d,z⟩ := (table_iff ..).mp e
    obtain ⟨y,t,s⟩ := h w d
    exact ⟨y,t,fun i a => Bool.eq_iff_iff.mpr ((z i).symm.trans (s i a))⟩

end Foundations.Fidelity
