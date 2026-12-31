import SignMachine
import CellHistoryPure
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding Lasso Breakpoint.Clock
open Bridge (holds label bit R localTest)
variable {φ : X → BForm} {E S : (x:X) → Probe (φ x)}
  {j : Y → X} {d : Y → Word}
  {q r : (x:X) → RowF (φ x)} {U V : (x:X) → RowSet (φ x)}


namespace Signed
open BForm Polarity
attribute [local instance] Tableau.Enum.eqDec

open BitSyntax
def scan {I : Type} (b d p : Bool) : Agency.Formula I → Bool
  | .atom _ => true
  | .neg f => scan b d (!p) f
  | .next f => scan b d p f
  | .modal .box f => (!d || (p==b)) && scan b true p f
  | .modal _ _ => false
  | .both g r | .untilF g r => scan b d p g && scan b d p r

theorem scan_iff (b d p : Bool) (f : BForm) :
    scan b d p (embed (Fin 1) f)=true ↔ Judge b d p f := by
  induction f generalizing d p with
  | atom _ => cases d <;> simp [Judge,scan,embed,inside,mono]
  | neg f ih =>
    rw [embed,scan,ih]
    cases d <;> cases p <;> cases b <;> rfl
  | next f ih =>
    rw [embed,scan,ih]
    cases d <;> rfl
  | box f ih =>
    rw [embed,scan,Bool.and_eq_true,ih]
    cases d
    · exact and_iff_right rfl
    · rfl
  | conj f g ih jh | untilF f g ih jh =>
    rw [embed,scan,Bool.and_eq_true,ih,jh]
    cases d <;> rfl

def filterWord (x : Word) :=
  match Parser.parse (History.shrink x) with
  | none => false
  | some v => scan false false true v.formula || scan true false true v.formula

theorem filter_iff {x : Word} {f : BForm} (e : History.shrink x=packet (embed (Fin 1) f)) :
    filterWord x=true ↔ ∃ b, inside b true f := by
  rw [filterWord,e,Parser.roundtrip 0 _]
  change (_ || _)=true ↔ _
  rw [Bool.or_eq_true,scan_iff,scan_iff]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h

def language : Language := fun x => decide (History.Pure x) && (filterWord x && Single.language x)

theorem language_iff (x : Word) :
    language x=true ↔ ∃ (m : Nat) (f : BForm), (∃ b, inside b true f) ∧
      x=packet (embed (Fin (m+1)) f) ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [language,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨m,f,rfl⟩,s,e⟩
    exact ⟨m,f,(filter_iff (History.shrink_packet f m)).mp s,rfl,(History.on_packet m f).mp e⟩
  · rintro ⟨m,f,s,rfl,e⟩
    exact ⟨⟨m,f,rfl⟩,(filter_iff (History.shrink_packet f m)).mpr s,(History.on_packet m f).mpr e⟩

theorem algorithm : Bit List.length (fun x : Word => x) language := by
  apply K.byCases History.pureTest.dec
  · let Y := {x : Word // decide (History.Pure x)=true}
    obtain ⟨φ,h,e⟩ := History.extract (a:=fun x : Y => x.val) (fun x => of_decide_eq_true x.property)
    refine ((check h).both h.result).toBit ?_
    intro y
    change language y.val=true ↔ _
    rw [language,y.property,Bool.true_and,Bool.and_eq_true,filter_iff (e y),History.single_iff (e y)]
    exact and_congr_right fun a => (Bridge.solve_signed (0 : Fin 1) a).symm
  · let Y := {x : Word // decide (History.Pure x)=false}
    have s := K.source (a:=fun x : Y => x.val) (.id (fun x => x.val.length))
    refine (s.lit [false]).eq (fun x => ?_)
    change [false]=[language x.val]
    rw [language,x.property]
    rfl

theorem complete : Complete language := by
  constructor
  · obtain ⟨p,q,l,r⟩ := K.fixed algorithm
    exact Tiny.standardSpace p l r
  · intro L h
    obtain ⟨F,c,_,e,_,w⟩ := exact_lower L h
    refine ⟨c,e,fun x => ?_⟩
    obtain ⟨_,_,r⟩ := w x
    have g : History.Pure (c x) := ⟨0,F x,r.encoded⟩
    have p := (filter_iff ((History.shrink_iff (F x) (c x)).mpr ⟨0,r.encoded⟩)).mpr
      (unique_sign (Nat.le_of_eq r.two.1) true)
    rw [language,decide_eq_true g,p,Bool.true_and,Bool.true_and]
    exact r.answer
end Signed

end Foundations.Machine.Bounded
