import FidelityWitness
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Fidelity
open Singleton Singleton.F Guarded Knowledge
variable {A : Scope} {S T U : Profile A} {m x y z : RowB A}

/-- Keep track of which original reading goes with which output model. -/
def Presents {I : Type} (p : I → RowB A) (S : Profile A) :=
  ∀ x, S x=true ↔ ∃ i, x=p i

theorem paired {I : Type} {s t : I → RowB A}
    (a : Presents s S) (b : Presents t T) (h : Anchored m s t) :
    Extends S T m ∧ Extends T S m := by
  constructor
  · intro x e
    obtain ⟨i,rfl⟩ := (a x).mp e
    exact ⟨t i,(b _).mpr ⟨i,rfl⟩,h i⟩
  · intro x e
    obtain ⟨i,rfl⟩ := (b x).mp e
    exact ⟨s i,(a _).mpr ⟨i,rfl⟩,(h i).symm⟩

def Hits (T : Profile A) (m x : RowB A) :=
  ∀ y, T y=true → ∃ i, m i=true ∧ x i≠y i

theorem failure : ¬ Extends S T m ↔ ∃ x, S x=true ∧ Hits T m x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    apply h
    intro x s
    apply Classical.byContradiction
    intro k
    refine n ⟨x,s,fun y t => ?_⟩
    apply Classical.byContradiction
    intro g
    exact k ⟨y,t,fun i e => Classical.byContradiction (fun b => g ⟨i,e,b⟩)⟩
  · rintro ⟨x,s,t⟩ h
    obtain ⟨y,e,g⟩ := h x s
    obtain ⟨i,l,r⟩ := t y e
    exact r (g i l)

variable [DecidableEq A.val]
theorem minimal {v : RowB A} :
    v ∈ shortest S T m ↔
      ((∀ i, v i=true → m i=true) ∧ ∃ x, S x=true ∧ Hits T v x) ∧
      (∀ w, (∀ i, w i=true → m i=true) →
        ∀ x, S x=true → Hits T w x → size v ≤ size w) := by
  simp only [shortest_iff,gap_iff,failure]
  exact and_congr_right fun _ =>
    ⟨fun h w b x e t => h w ⟨b,x,e,t⟩,fun h w ⟨b,x,e,t⟩ => h w b x e t⟩

/-- Exact coverage in both directions, relative to the observations. -/
theorem all_contexts : audit S S T m=true ↔
    ∀ C P, Local m C → Local m P → (Entails S C P ↔ Entails T C P) := by
  rw [audit_iff,Fits,contextual,contextual]
  exact ⟨fun ⟨h,g⟩ C P c p => ⟨g C P c p,h C P c p⟩,fun h =>
    ⟨fun C P c p => (h C P c p).mpr,fun C P c p => (h C P c p).mp⟩⟩
end Foundations.Fidelity
