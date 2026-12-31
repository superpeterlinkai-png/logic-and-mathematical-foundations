import PyramidDemand
import HigherCriterion
import StrictHierarchy
import ThreeProbe
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall BinaryTree ThreeProbe FoundationsCheck Classical
variable {p k : Nat}

theorem needed (l : 2≤p) :
    PyramidCover.Needs (2^p) (edge p) := by
  intro A r o m b e n c z
  obtain ⟨_,w⟩ := e _ (Nat.le_of_eq (Pyramid.demand_shape l n).1) (Pyramid.demand_sat l n)
  exact Pyramid.necessary l m b z w

theorem edge_fails (l : 0<p) : ¬FiniteRecognition (edge p) := by
  by_cases z : p=1
  · subst p;exact first_failure.2
  have a : 2≤p := by omega
  have b : 2^p=2^p-1+1 := Eq.symm (Nat.sub_add_cancel (Nat.pow_pos (by decide)))
  have d : PyramidCover.Needs (2^p-1+1) (edge p) := by rw [←b];exact needed a
  exact PyramidCover.failure d (PyramidStore.universal a b)

theorem finite_iff (k : Nat) : FiniteRecognition k ↔ ¬Gap k := by
  refine ⟨fun f ⟨_,l,e⟩ => edge_fails l (e ▸ f),?_⟩
  intro b
  by_cases l : 3≤k
  · obtain ⟨p,u,g,q⟩ := region l
    have ne : edge p ≠ k := fun z => b ⟨p,u,z.symm⟩
    obtain ⟨_,j,r,w,rfl⟩ := between (Nat.lt_of_le_of_ne g ne) q
    exact Higher.finite_interval u r w
  exact first_failure.1 _ (by omega)

def Adaptive (k : Nat) :=
  ∃ plan, ∀ {A : Type} (r : Slice A) (o : A), Memory r →
    (LogCheck.Universal k r o ↔ Accepts plan (Realizes r o) [])

theorem no_plan (l : 0<p) : ¬Adaptive (edge p) := by
  rintro ⟨t,h⟩
  by_cases z : p=1
  · subst p;exact ThreeProbe.no_adaptive t fun r o m _ => h r o m
  have a : 2≤p := by omega
  have b : 2^p=2^p-1+1 := Eq.symm (Nat.sub_add_cancel (Nat.pow_pos (by decide)))
  have d : PyramidCover.Needs (2^p-1+1) (edge p) := by rw [←b];exact needed a
  exact PyramidCover.no_adaptive d (PyramidStore.universal a b) t fun r o m _ => h r o m

def covered (P : List BForm) (v : Vector P → Prop) :=
  ∀ i, ∃ q, v q ∧ q i=true

theorem covered_iff {A : Type} (r : Slice A) (o : A) (P : List BForm) :
    covered P (Realizes r o P) ↔ Pass r o P := by
  constructor
  · intro c a l
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp l
    obtain ⟨_,⟨v,rfl⟩,b⟩ := c i
    exact ⟨v,of_decide_eq_true b⟩
  intro b i
  obtain ⟨v,u⟩ := b (P.get i) (List.get_mem ..)
  exact ⟨_,⟨v,rfl⟩,decide_eq_true u⟩

def lastOK : Record → Prop
  | [] => False
  | r::_ => covered r.1 r.2

noncomputable def once (P : List BForm) : Strategy := fun l =>
  if lastOK l then none else some P

theorem once_iff (P : List BForm) (obs : Oracle) :
    Accepts (once P) obs [] ↔ covered P (obs P) := by
  constructor
  · suffices ∀ l, Accepts (once P) obs l → ¬lastOK l → covered P (obs P)
      from fun g => this _ g id
    intro l h
    induction h with
    | done e =>
      intro n
      rw [once,if_neg n] at e
      cases e
    | @ask l p u _ ih =>
      intro n
      rw [once,if_neg n] at u
      cases u
      exact byContradiction fun z => z (ih z)
  exact fun z => .ask (P:=P) (if_neg (show ¬lastOK [] from id)) (.done (if_pos z))

theorem adaptive_iff (k : Nat) : Adaptive k ↔ ¬Gap k := by
  refine ⟨fun h ⟨p,a,e⟩ => no_plan a (e ▸ h),fun z => ?_⟩
  obtain ⟨P,q⟩ := (finite_iff k).mpr z
  exact ⟨once P,fun r o m => (q r o m).trans
    ((covered_iff r o P).symm.trans (once_iff P (Realizes r o)).symm)⟩

end Foundations.Spectrum
