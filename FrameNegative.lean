import FrameComplete
import Signs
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


namespace Negative
open Polarity BitSyntax FibExt
def passes (x : Word) :=
  match Parser.parse (History.shrink x) with
  | none => false
  | some v => Signed.scan false false true v.formula

theorem passes_iff {x : Word} {f : BForm} (e : History.shrink x=packet (embed (Fin 1) f)) :
    passes x=true ↔ inside false true f := by
  rw [passes,e,Parser.roundtrip 0 _]
  exact Signed.scan_iff false false true f

def language : Language := fun x => decide (History.Pure x) && (passes x && Single.language x)

theorem algorithm : Bit List.length (fun x : Word => x) language := by
  apply K.byCases History.pureTest.dec
  · let Y := {x : Word // decide (History.Pure x)=true}
    obtain ⟨φ,h,e⟩ := History.extract (a:=fun x : Y => x.val) (fun x => of_decide_eq_true x.property)
    refine ((Signed.signs h false).both h.result).toBit ?_
    intro y
    change language y.val=true ↔ _
    rw [language,y.property,Bool.true_and,Bool.and_eq_true,passes_iff (e y),History.single_iff (e y)]
    exact and_congr_right fun a => (Bridge.solve_signed (f:=φ y) (0 : Fin 1) ⟨false,a⟩).symm
  · let Y := {x : Word // decide (History.Pure x)=false}
    have s := K.source (a:=fun x : Y => x.val) (.id (fun x => x.val.length))
    refine (s.lit [false]).eq (fun x => ?_)
    change [false]=[language x.val]
    rw [language,x.property]
    rfl

theorem language_iff (x : Word) :
    language x=true ↔ ∃ (m : Nat) (f : BForm), inside false true f ∧
      x=packet (embed (Fin (m+1)) f) ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [language,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨m,f,rfl⟩,s,e⟩
    exact ⟨m,f,(passes_iff (History.shrink_packet f m)).mp s,rfl,(History.on_packet m f).mp e⟩
  · rintro ⟨m,f,s,rfl,e⟩
    exact ⟨⟨m,f,rfl⟩,(passes_iff (History.shrink_packet f m)).mpr s,(History.on_packet m f).mpr e⟩

theorem complete : Complete language := by
  refine ⟨algorithm.tape.standard,fun L h => ?_⟩
  obtain ⟨F,c,_,e,_,w⟩ := exact_lower L h
  refine ⟨c,e,fun x => ?_⟩
  obtain ⟨_,_,r⟩ := w x
  obtain ⟨u,v,f,l,t⟩ := r.exactShape
  have g : History.Pure (c x) := ⟨0,F x,r.encoded⟩
  have p := (passes_iff ((History.shrink_iff (F x) (c x)).mpr ⟨0,r.encoded⟩)).mpr
    (by rw [f];exact Sharp.query_sign l t)
  rw [language,decide_eq_true g,p,Bool.true_and,Bool.true_and]
  exact r.answer

variable {H : Type} {s : Slice H} {h : H}

def Realizes (s : Slice H) (h : H) (x : Word) :=
  ∃ (m : Nat) (f : BForm), inside false true f ∧
    x=packet (embed (Fin (m+1)) f) ∧ ∃ v, dst s v f 0 h

theorem agrees (u : Memory s) (d : Universal s h) (x : Word) :
    language x=true ↔ Realizes s h x := by
  rw [language_iff]
  constructor
  · rintro ⟨k,f,z,e,b⟩
    exact ⟨k,f,z,e,(universality u).mp d f (.inl z) ((FixedFrame.semantics k f).mp b)⟩
  · rintro ⟨k,f,z,e,v,b⟩
    exact ⟨k,f,z,e,(FixedFrame.semantics k f).mpr ⟨H,s,v,h,u,b⟩⟩

theorem probe_sign : inside false true formula := by
  simp [formula,Blocks.always,Blocks.sometimes,Blocks.truth,inside,mono]

theorem probe (u : Memory s) :
    (∀ x, language x=true ↔ Realizes s h x) ↔ ∃ v, dst s v formula 0 h := by
  refine ⟨?_,fun b => agrees u ((universal_iff u).mpr b)⟩
  intro a
  have b : language (packet (embed (Fin 1) formula))=true :=
    (language_iff _).mpr ⟨0,formula,probe_sign,rfl,
      (FixedFrame.semantics ..).mpr ⟨_,_,_,_,repeated_mem,repeated_model⟩⟩
  obtain ⟨m,f,_,e,q⟩ := (a _).mp b
  have j := (History.shrink_packet formula 0).symm.trans
      ((congrArg History.shrink e).trans (History.shrink_packet f m))
  have k := congrArg Refine.form j
  rw [Refine.recover,Refine.recover] at k
  exact k.symm ▸ q

theorem same_frames (u : Memory s) :
    (∀ x, language x=true ↔ Realizes s h x) ↔
      (∀ x, History.language x=true ↔ FixedFrame.Realizes s h x) :=
  (probe u).trans (FixedFrame.probe u).symm
end Negative

end Foundations.Machine.Bounded
