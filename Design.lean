import Recognition
import HigherDouble
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall ThreeProbe BinaryTree FoundationsCheck Classical
variable {p k : Nat}

def band : Nat → Nat
  | 0 => 1
  | n+1 =>
    let p := band n
    if edge (p+1)≤n+1 then p+1 else p

theorem band_spec (e : 3≤k) : 0<band k ∧ edge (band k)≤k ∧ k<edge (band k+1) := by
  induction e with
  | refl => exact ⟨by decide,by decide,by decide⟩
  | @step k _ ih =>
    rw [band];dsimp only
    split
    · next b =>
      unfold edge at *
      omega
    omega

def admits (k : Nat) := decide (k≠edge (band k))

theorem small (e : k<3) : ¬Gap k := (finite_iff k).mp (first_failure.1 k e)

theorem read_band (k : Nat) : admits k=true ↔ ¬Gap k := by
  by_cases e : k<3
  · rw [iff_true_intro (small e)]
    match k with
    | 0 | 1 | 2 => decide
    | _+3 => omega
  have ⟨u,b,c⟩ := band_spec (Nat.le_of_not_gt e)
  simp only [admits,decide_eq_true_eq]
  exact ⟨fun n => (between (Nat.lt_of_le_of_ne b (Ne.symm n)) c).1,fun f n => f ⟨_,u,n⟩⟩

theorem single (k : Nat) :
    (∃ a, ∀ {A : Type} (r : Slice A) (x : A), Memory r →
      (LogCheck.Universal k r x ↔ ∃ v, dst r v a 0 x)) ↔ ¬Gap k :=
  (Higher.single_iff k).symm.trans (finite_iff k)

theorem lower {b : Nat} (P : BForm → Prop) (l : ∀ f, P f → (scopes f).length≤b)
    (e : ∀ {A : Type} (r : Slice A) (x : A), Memory r →
      (LogCheck.Universal k r x ↔ ∀ a, P a → ∃ v, dst r v a 0 x)) : k≤b := by
  apply Nat.le_of_not_gt
  intro a
  obtain ⟨K,r,o,m,u,z⟩ := strict b
  apply z
  have h := (e T root Tmem).mp (fun f _ => FoundationsCheck.universal f)
  have w := (e r o m).mpr (fun f t => u f (l _ t) (by
    obtain ⟨v,g⟩ := h f t
    exact ⟨_,_,_,_,Tmem,g⟩))
  exact fun f d => w f (Nat.le_trans d a)

def suite (k : Nat) : List BForm :=
  if k=0 then [] else if k=1 then [fresh] else if k=2 then [FibExt.formula]
  else Higher.twoTests (band k) (k-band k-1)

def design (k : Nat) := if admits k then some (suite k) else none

def Valid (k : Nat) (P : List BForm) :=
  P.length≤2 ∧
  (∀ a ∈ P, FibExt.Sat a ∧ (scopes a).length=k ∧ BitSyntax.extent a≤band k+1) ∧
  ∀ {A : Type} (r : Slice A) (o : A), Memory r → (LogCheck.Universal k r o ↔ Pass r o P)

theorem valid (e : admits k=true) : Valid k (suite k) := by
  by_cases l : 3≤k
  · have ⟨u,b,c⟩ := band_spec l
    have n : edge (band k)≠k := fun z => (read_band k).mp e ⟨_,u,z.symm⟩
    have ⟨_,j,x,y,z⟩ := between (Nat.lt_of_le_of_ne b n) c
    have t : suite k=Higher.twoTests (band k) j := by
      simp only [suite,if_neg (show k≠0 by omega),if_neg (show k≠1 by omega),
        if_neg (show k≠2 by omega),show k-band k-1=j by omega]
    rw [t]
    refine ⟨Nat.le_refl _,fun a g => ?_,fun r o m => ?_⟩
    · exact ⟨(Higher.two_cost x y a g).1,(Higher.two_cost x y a g).2.1.trans z.symm,
        (Higher.two_cost x y a g).2.2⟩
    exact (congrArg (fun j => LogCheck.Universal j r o) z).to_iff.trans (Higher.two_pass m u x y)
  match k with
  | 0 =>
    refine ⟨by decide,fun _ z => (by cases z),fun r o _ => ⟨fun _ _ z => (by cases z),?_⟩⟩
    exact fun _ a x => positive_only _ _ _ (by have u := ThreePolarity.total a true;omega)
  | 1 =>
    refine ⟨by decide,?_,fun r o _ => ⟨fun b f z => ?_,fun b => ?_⟩⟩
    · intro a t
      have c : a=fresh := by simpa [suite] using t
      subst a;exact ⟨fresh_sat,rfl,by decide⟩
    · have c : f=fresh := by simpa [suite] using z
      subst f;exact b _ (Nat.le_refl _) fresh_sat
    obtain ⟨_,p⟩ := b _ (List.Mem.head _)
    exact available (ThreeProbe.necessary p)
  | 2 =>
    refine ⟨by decide,?_,fun r o m => (FibExt.universal_iff m).trans ?_⟩
    · intro a t
      have c : a=FibExt.formula := by simpa [suite] using t
      subst a
      exact ⟨⟨_,_,_,_,FibExt.repeated_mem,FibExt.repeated_model⟩,rfl,by decide⟩
    exact ⟨fun b f z => (show f=FibExt.formula from by simpa [suite] using z).symm ▸ b,
      fun b => b _ (List.Mem.head _)⟩
  | _+3 => omega

theorem complete (k : Nat) :
    match design k with
    | none => ¬Adaptive k
    | some P => Valid k P := by
  unfold design
  by_cases z : admits k=true
  · rw [if_pos z];exact valid z
  rw [if_neg z];exact fun a => z ((read_band k).mpr ((adaptive_iff k).mp a))

end Foundations.Spectrum
