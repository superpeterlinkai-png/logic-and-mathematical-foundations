import ColumnExactPattern

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Encoding Recall BitSyntax BinaryTree PrintLower
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}

open Blocks Two.Grid Safety

theorem K.formAlways (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (always (f x))) :=
  (h.formNeg.formUntil (g:=fun _ => truth) (h.lit (raw truth))).formNeg

theorem K.formImplies (h : K n a (fun x => raw (f x)))
    (u : K n a (fun x => raw (g x))) :
    K n a (fun x => raw (implies (f x) (g x))) :=
  (h.formConj u.formNeg).formNeg

theorem K.formQuery (h : K n a (fun x => raw (f x)))
    (u : K n a (fun x => raw (g x))) :
    K n a (fun x => raw (query (f x) (g x))) := by
  let r := BForm.neg (.box (.atom 0))
  exact (h.formConj (u.formImplies (g:=fun _ => r) (h.lit (raw r))).formAlways).formBox

theorem K.unG (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (Safety.unG (f x))) :=
  h.formLeft.formLeft.formLeft

/-- Read all six parameters from fixed positions, test their local
    subtrees, and compare the reconstructed formula to the entire key. -/
theorem K.checkShape (h : K n a (fun x => raw (f x))) :
    Bit n a (fun x => Safety.check (f x)) := by
  have first := h.formLeft.formLeft.formLeft
  have second := h.formLeft.formLeft.formRight
  have hx := first.formLeft
  have hy := first.formRight.formLeft
  have hz := first.formRight.formRight.unG
  have ha := second.formLeft
  have hb := second.formRight.unG
  have ht := h.formLeft.formRight.unG.formLeft.formLeft
  have lhs := hx.formConj (hy.formConj hz.formAlways)
  have rhs := ha.formConj hb.formAlways
  have body := (lhs.formConj rhs).formQuery ht
  exact hx.checkLocal.and (hy.checkLocal.and (hz.checkLocal.and
    (ha.checkLocal.and (hb.checkLocal.and (ht.checkLocal.and (h.same body))))))

def safety := Refine.selected Safety.check

theorem safety_iff (x : Word) :
    safety x=true ↔ ∃ f : BForm, TwoColumn.SafetyShape f ∧
      x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f) := by
  rw [safety,Refine.specification]
  simp only [Safety.check_iff]
  constructor
  · exact fun ⟨f,_,_,h,e,t⟩ => ⟨f,h,e,t⟩
  · rintro ⟨f,h,e,t⟩
    obtain ⟨l,_,m⟩ := Safety.profile h
    exact ⟨f,m,Nat.le_of_eq l,h,e,t⟩

theorem safety_complete : Complete safety := by
  refine ⟨Refine.upper ?_,Refine.lower (fun s _ => (Safety.check_iff _).mpr s)⟩
  intro X n a f h
  exact h.readFormula.checkShape

/-- A single printer and a single packet work for all three target
    languages, including negative instances of the source language. -/
theorem common_reduction (L : Language) (h : Single.StandardSpace L) :
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, language (encode x)=L x ∧ exactlyTwo (encode x)=L x ∧ safety (encode x)=L x ∧
        TwoColumn.SafetyShape (F x) ∧
        TwoColumn.ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨F,encode,q,t,p,w⟩ := exact_lower L h
  refine ⟨F,encode,q,t,p,fun x => ?_⟩
  obtain ⟨e,s,r⟩ := w x
  have f : Refine.form (encode x) = F x := by rw [r.encoded,Refine.recover]
  refine ⟨e,?_,?_,s,r⟩
  · rw [exactlyTwo,Refine.selected,f,decide_eq_true r.two.1,Bool.true_and]
    exact e
  · rw [safety,Refine.selected,f,(Safety.check_iff _).mpr s,Bool.true_and]
    exact e

end Foundations.Machine.Bounded
