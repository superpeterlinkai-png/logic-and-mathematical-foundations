import ColumnPrint
import ColumnParse
import ExpFamily
import CellClass
import DTDSComplete

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Recall Encoding BitSyntax BinaryTree

/-- A total language on arbitrary bit strings. Syntax is checked separately
    from satisfiability. Single.language fixes the answer specification. -/
def language : Language := fun x => decide (Packet x) && Single.language x

def Complete (K : Language) :=
  Single.StandardSpace K ∧ ∀ L, Single.StandardSpace L → DTDS.Reduces L K

theorem single_packet (f : BForm) :
    Single.language (packet (embed (Fin 1) f))=true ↔ Tableau.Sat (embed (Fin 1) f) := by
  rw [Single.language_iff]
  constructor
  · rintro ⟨m,_,g,e,b⟩
    have t := BitSyntax.header _ _ e
    subst m
    rw [(BitSyntax.injective ..).mp e]
    exact b
  · exact fun e => ⟨1,by decide,_,rfl,e⟩

theorem language_iff (x : Word) :
    language x=true ↔ ∃ f : BForm, extent f=1 ∧ (scopes f).length≤2 ∧
      x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f) := by
  rw [language,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f,s,b,rfl⟩,e⟩
    exact ⟨f,s,b,rfl,(Interpreted.sat_iff (0 : Fin 1) _).mpr ((single_packet f).mp e)⟩
  · rintro ⟨f,s,b,rfl,e⟩
    exact ⟨⟨f,s,b,rfl⟩,(single_packet f).mpr ((Interpreted.sat_iff (0 : Fin 1) _).mp e)⟩

theorem reject {x : Word} (h : ¬Packet x) : language x=false := by
  rw [language,decide_eq_false h];rfl

/-- Every many-one instance has the sharper safety shape, with exactly
    two historical occurrences, even when the source answer is false. -/
theorem exact_lower (L : Language) (h : Single.StandardSpace L) :
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, language (encode x)=L x ∧ TwoColumn.SafetyShape (F x) ∧
        TwoColumn.ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨F,encode,q,e,p,w⟩ := TwoColumn.print_sharp ((Single.standardSpace_iff L).mp h)
  refine ⟨F,encode,q,e,p,fun x => ?_⟩
  obtain ⟨s,r⟩ := w x
  have formatOK : Packet (encode x) :=
    ⟨F x,r.single,Nat.le_of_eq r.two.1,r.encoded⟩
  refine ⟨?_,s,r⟩
  rw [language,decide_eq_true formatOK,Bool.true_and]
  exact r.answer

theorem lower (L : Language) (h : Single.StandardSpace L) : DTDS.Reduces L language := by
  obtain ⟨_,f,_,p,_,w⟩ := exact_lower L h
  exact ⟨f,p,fun x => (w x).1⟩

/-- Uniformity is required also when the formula varies with the input. -/
def OnFragment : Prop :=
  ∀ {X : Type} {n : X → Nat} {a : X → Word} {φ : X → BForm},
    Input n a φ → (∀ x, (scopes (φ x)).length≤2) →
      Testable n a (fun x => Tableau.Sat (embed (Fin 1) (φ x)))

/-- The formula chosen below indexes the proof of the valid branch.
    The tested program receives the original word and no extra data. -/
theorem algorithm_of (h : OnFragment) :
    Bit List.length (fun x : Word => x) language := by
  apply K.byCases fragment
  · let V := {x : Word // decide (Packet x)=true}
    have good (v : V) : Packet v.val := of_decide_eq_true v.property
    let φ (v : V) := Classical.choose (good v)
    have ok (v : V) : extent (φ v)=1 ∧ (scopes (φ v)).length≤2 ∧
        v.val=packet (embed (Fin 1) (φ v)) := Classical.choose_spec (good v)
    have src : Input (fun v => v.val.length) (fun v => v.val) φ :=
      ⟨(K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))).eq
        (fun v => (ok v).2.2),fun v => Nat.le_of_eq (congrArg List.length (ok v).2.2.symm)⟩
    refine (h src (fun v => (ok v).2.1)).toBit (fun v => ?_)
    change language v.val=true ↔ Tableau.Sat (embed (Fin 1) (φ v))
    rw [language,v.property,Bool.true_and,(ok v).2.2]
    exact single_packet (φ v)
  · let V := {x : Word // decide (Packet x)=false}
    have src := K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))
    refine (src.lit [false]).eq (fun v => ?_)
    change [false] = [language v.val]
    rw [language,v.property]
    rfl

theorem upper_of (h : OnFragment) : Single.StandardSpace language := by
  obtain ⟨p,q,l,r⟩ := K.fixed (algorithm_of h)
  exact Tiny.standardSpace p l r

theorem complete_of (h : OnFragment) : Complete language := ⟨upper_of h,lower⟩

end Foundations.Machine.Bounded
