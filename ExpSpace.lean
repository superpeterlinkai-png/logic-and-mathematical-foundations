import SignResult
import CellHistory
import ColumnExactShape
import CellChecks
import CellDepth
import CellWitness
import CellHistoryChecks
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding BinaryTree BitSyntax
theorem History.complete : Complete History.language := History.complete_of onFragment

/-- From arbitrary bit strings to satisfaction in the interpreted systems.
    The machine in the upper bound and all the reducing machines use
    finite control, finite alphabets and a single tape. -/
theorem end_to_end :
    (∀ x, language x=true ↔ ∃ f : BForm, extent f=1 ∧ (scopes f).length≤2 ∧
      x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f)) ∧
    Complete language ∧
    ∀ L, Single.StandardSpace L →
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, language (encode x)=L x ∧ TwoColumn.SafetyShape (F x) ∧
        TwoColumn.ReductionAt (L x) (F x) (encode x) (q x.length) :=
  ⟨language_iff,complete,exact_lower⟩

theorem variants :
    Complete safety ∧ Complete exactlyTwo ∧ Complete language ∧
    Complete History.language ∧ Complete Signed.language :=
  ⟨safety_complete,exactlyTwo_complete,complete,History.complete,Signed.complete⟩

theorem uniform_space :
    ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
        (M : Program Q Γ) (p : Nat → Nat),
      Single.Separate M ∧ IsPoly p ∧ ∀ x : Word, x.length ≤ 2^(p x.length) ∧
        ∃ t, Single.First M x t (language x) ∧
          ∀ j, j ≤ t → (Single.freeze M x j).head < 2^(p x.length) := upper

theorem Refine.clean {p : BForm → Bool} (u : Refine.UniformCheck p) :
    Single.CleanSpace (Refine.selected p) := by
  refine Bit.tape (((Refine.syntax_check u).and (algorithm_of onFragment)).eq ?_)
  intro x
  dsimp only [language,Refine.selected]
  cases decide (Packet x) <;> simp

theorem clean_variants :
    Single.CleanSpace safety ∧ Single.CleanSpace exactlyTwo ∧ Single.CleanSpace language ∧
    Single.CleanSpace History.language ∧ Single.CleanSpace Signed.language := by
  refine ⟨Refine.clean ?_,Refine.clean ?_,tape_of onFragment,History.tape_of onFragment,
    Signed.algorithm.tape⟩
  · intro X n a f h
    exact h.readFormula.checkShape
  · intro X n a f h
    exact h.text.scopeCount.sameBars (v:=fun _ => 2) (h.text.lit (Front.bars 2))

theorem joint_reduction (L : Language) (h : Single.StandardSpace L) :
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, language (encode x)=L x ∧ exactlyTwo (encode x)=L x ∧ safety (encode x)=L x ∧
        History.language (encode x)=L x ∧ Signed.language (encode x)=L x ∧
        TwoColumn.SafetyShape (F x) ∧
        TwoColumn.ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨F,g,q,t,p,w⟩ := common_reduction L h
  refine ⟨F,g,q,t,p,fun x => ?_⟩
  obtain ⟨a,b,c,s,r⟩ := w x
  have z : History.Packet (g x) := ⟨0,F x,Nat.le_of_eq r.two.1,r.encoded⟩
  have d : History.Pure (g x) := ⟨0,F x,r.encoded⟩
  have e := (Signed.filter_iff ((History.shrink_iff (F x) (g x)).mpr ⟨0,r.encoded⟩)).mpr
    (Polarity.unique_sign (Nat.le_of_eq r.two.1) true)
  refine ⟨a,b,c,?_,?_,s,r⟩
  · rw [History.language,decide_eq_true z,Bool.true_and];exact r.answer
  · rw [Signed.language,decide_eq_true d,e,Bool.true_and,Bool.true_and];exact r.answer

/-- Any uniformly testable restriction among signed packets that keeps
    the safety template inherits the same lower bound. -/
theorem Signed.interval (keep : Language)
    (u : Bit List.length (fun x : Word => x) keep)
    (safe : ∀ f, TwoColumn.SafetyShape f → keep (packet (embed (Fin 1) f))=true) :
    Complete (fun x => keep x && Signed.language x) := by
  refine ⟨(u.and Signed.algorithm).tape.standard,fun L h => ?_⟩
  obtain ⟨F,g,_,t,_,w⟩ := joint_reduction L h
  refine ⟨g,t,fun x => ?_⟩
  obtain ⟨_,_,_,_,e,s,r⟩ := w x
  have b : keep (g x)=true := by rw [r.encoded];exact safe _ s
  exact (congrArg (fun z => z && Signed.language (g x)) b).trans
    ((Bool.true_and _).trans e)

end Foundations.Machine.Bounded
