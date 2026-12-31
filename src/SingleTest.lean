import HigherOptimal
import SeparationCriterion
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall Recall.BForm BinaryTree ThreeProbe FoundationsCheck
variable {p k j : Nat} {f : BForm}

def Defines (k : Nat) (f : BForm) :=
  ∀ {H : Type} (r : Slice H) (x : H), Memory r →
    (LogCheck.Universal k r x ↔ ∃ v, dst r v f 0 x)

theorem trimmed (l : 2≤k) : ¬LogCheck.Universal k trim root := by
  intro t
  obtain ⟨_,e⟩ := (FibExt.universal_iff trim_mem).mp (fun a b => t a (Nat.le_trans b l))
  let x := reroute root 0 (atom 0)
  have a : ¬T 1 root x := by
    intro w
    have g := w 0 (by decide)
    simp [root,x,reroute] at g
  have d : trim 0 root x := (trim_main ..).mpr (fun _ u => by omega)
  obtain ⟨y,u,c⟩ := FibExt.many trim_mem e x d 1 [x]
  exact c (by rw [u.resolve_left (fun b => a b.1)];exact .head _)

theorem need_depth (l : 2≤k) (g : Defines k f) : 2≤Encoding.depth f := by
  apply Nat.le_of_not_gt
  intro d
  obtain ⟨v,b⟩ := (g T root Tmem).mp (fun a _ => FoundationsCheck.universal a)
  exact trimmed l ((g _ _ trim_mem).mpr ⟨v,(OneLetterBasis.flat _ _ _ (by omega)).mpr b⟩)

def oneTest (k : Nat) :=
  if k<3 then (suite k).headD Blocks.truth
  else Higher.Compact.test (band k) (k-band k-1)

def compile (k : Nat) : Option BForm := if admits k then some (oneTest k) else none

theorem generated (e : admits k=true) :
    Defines k (oneTest k) ∧ Encoding.depth (oneTest k)≤2 ∧ BitSyntax.extent (oneTest k)≤band k+1 ∧
    (scopes (oneTest k)).length≤k+1 := by
  by_cases l : k<3
  · obtain ⟨_,_,g⟩ := valid e
    rw [oneTest,if_pos l]
    have one (a : BForm) (z : suite k=[a]) : Defines k a := by
      intro A r x m
      rw [(g r x m),z]
      simp [Pass]
    match k with
    | 0 => exact ⟨fun r x m => (g r x m).trans (Higher.together_iff r x []),by decide⟩
    | 1 | 2 => exact ⟨one _ rfl,by decide⟩
    | _+3 => omega
  have ⟨u,b,c⟩ := band_spec (Nat.le_of_not_lt l)
  have n : edge (band k)≠k := fun z => (read_band k).mp e ⟨_,u,z.symm⟩
  have ⟨_,j,x,y,z⟩ := between (Nat.lt_of_le_of_ne b n) c
  rw [oneTest,if_neg l,show k-band k-1=j by omega]
  obtain ⟨i,d,w⟩ := Higher.Compact.test_cost x
  refine ⟨fun r o m => ?_,d,w,?_⟩
  · exact (congrArg (fun a => LogCheck.Universal a r o) z).to_iff.trans
      (Higher.Compact.test_iff m o u x y)
  split at i <;> omega

theorem compiler (k : Nat) :
    match compile k with
    | none => ¬Adaptive k
    | some a => Defines k a ∧ (2≤k → Encoding.depth a=2) ∧ (scopes a).length≤k+1 := by
  unfold compile
  by_cases e : admits k=true
  · rw [if_pos e]
    obtain ⟨d,l,_,u⟩ := generated e
    exact ⟨d,fun z => Nat.le_antisymm l (need_depth z d),u⟩
  rw [if_neg e];exact fun t => e ((read_band k).mpr ((adaptive_iff k).mp t))

theorem best (e : admits k=true) (g : Defines k f) :
    (scopes (oneTest k)).length≤(scopes f).length := by
  by_cases l : k<3
  · have h := lower (k:=k) (b:=(scopes f).length) (fun a => a=f)
      (fun a z => z.symm ▸ Nat.le_refl _) (fun r x m => (g r x m).trans
        ⟨fun d a z => z.symm ▸ d,fun d => d f rfl⟩)
    have v : (scopes (oneTest k)).length=k := by
      match k with
      | 0 | 1 | 2 => decide
      | _+3 => omega
    rwa [v]
  have ⟨u,b,c⟩ := band_spec (Nat.le_of_not_lt l)
  have n : edge (band k)≠k := fun z => (read_band k).mp e ⟨_,u,z.symm⟩
  have ⟨_,j,x,y,z⟩ := between (Nat.lt_of_le_of_ne b n) c
  rw [oneTest,if_neg l,show k-band k-1=j by omega,(Higher.Compact.test_cost x).1]
  have v : Defines (j+band k+1) f := (congrArg (fun j => Defines j f) z).mp g
  exact (Higher.Compact.lower u x y v).1

theorem end_to_end (k : Nat) :
    match compile k with
    | none => ¬Adaptive k
    | some a => Defines k a ∧ (2≤k → Encoding.depth a=2) ∧
        ∀ f, Defines k f → (scopes a).length≤(scopes f).length := by
  have d := compiler k
  unfold compile at *
  by_cases e : admits k=true
  · rw [if_pos e] at *
    exact ⟨d.1,d.2.1,fun _ g => best e g⟩
  rw [if_neg e] at *
  exact d

end Foundations.Spectrum
