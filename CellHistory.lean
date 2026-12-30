import CellHistoryPure
import CellHistoryParse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation Front
open SourceCols (matchesHead)
variable {X : Type} {n : X → Nat} {a b : X → Word}

/-- Read the historical mode tag on validated keys. The test is independent
    of the number of digits in each atom index. -/
def marks (w : Word) :=
  if matchesHead [true,true,true,false,true] w then bars 3
  else if matchesHead [true,true,true,false] w then bars 1 else []

theorem key_marks (f : Formula (Fin 1)) : marks (Keys.key f)=bars (weight f) := by
  unfold marks
  rw [blocking f]
  cases f with
  | modal m f => cases m <;> rfl
  | _ => rfl

theorem tally_bars (l : List (Formula (Fin 1))) :
    Front.concat (fun f => bars (weight f)) l=bars (tally l) := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [Front.concat,ih,tally,Poly.bars_cat]

theorem count {f : X → Formula (Fin 1)} (h : K n a (fun x => packet (f x))) :
    K n a (fun x => bars (score (f x))) := by
  have l : Listed n a (A:=fun _ => Formula (Fin 1)) (fun _ => Keys.key)
      (fun x => parts (f x)) := h.formulaColumns
  have s := l.item.snd
  have r := (Fragment.starts_bit s [true,true,true,false,true]).ite (s.lit (bars 3))
    ((Fragment.starts_bit s [true,true,true,false]).ite (s.lit (bars 1)) (s.lit []))
  exact (l.flat (o:=fun _ g => bars (weight g))
    (r.eq (fun z => key_marks z.2.val))).eq (fun x => tally_bars (parts (f x)))

theorem small {f : X → Formula (Fin 1)} (h : K n a (fun x => packet (f x))) :
    Bit n a (fun x => decide (score (f x)≤2)) := by
  have m := Fragment.starts_bit (count h) [true,true,true]
  exact (m.ite (h.lit [false]) (h.lit [true])).eq (fun x => Fragment.three (score (f x)))

theorem accepts (h : K n a b) : Bit n a (fun x => decide (Packet (b x))) := by
  have c := shrinkK h
  apply K.byCases (Fragment.header c)
  · let Y := {x // Fragment.one (shrink (b x))=true}
    have valid (y : Y) := (Fragment.one_iff _).mp y.property
    let f (y : Y) := Classical.choose (valid y)
    have e (y : Y) : shrink (b y.val)=packet (f y) := Classical.choose_spec (valid y)
    have good := (c.pull (fun y : Y => y.val)).eq e
    refine K.eq (small (f:=f) good) (fun y => ?_)
    dsimp only
    rw [decide_packet,check_packet (e y)]
  · let Y := {x // Fragment.one (shrink (b x))=false}
    refine ((h.pull (fun y : Y => y.val)).lit [false]).eq (fun y => ?_)
    have z : ¬ Packet (b y.val) := by
      intro q
      obtain ⟨f,_,p⟩ := (packet_iff _).mp q
      have g := (Fragment.one_iff _).mpr ⟨_,p⟩
      rw [y.property] at g
      contradiction
    dsimp only
    rw [decide_eq_false z]

theorem fragment : Bit List.length (fun x : Word => x) (fun x => decide (Packet x)) :=
  accepts (K.source (.id List.length))

theorem algorithm_of (h : OnFragment) :
    Bit List.length (fun x : Word => x) language := by
  apply K.byCases fragment
  · let V := {x : Word // decide (Packet x)=true}
    have good (v : V) := (packet_iff _).mp (of_decide_eq_true v.property)
    let φ (v : V) := Classical.choose (good v)
    have ok (v : V) : (scopes (φ v)).length≤2 ∧
        shrink v.val=packet (embed (Fin 1) (φ v)) := Classical.choose_spec (good v)
    have src := K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))
    have tree : Input (fun v => v.val.length) (fun v => v.val) φ :=
      ⟨(shrinkK src).eq (fun v => (ok v).2),fun v => by rw [← (ok v).2];exact shrink_length _⟩
    refine (h tree (fun v => (ok v).1)).toBit (fun v => ?_)
    change language v.val=true ↔ Tableau.Sat (embed (Fin 1) (φ v))
    rw [language,v.property,Bool.true_and]
    exact single_iff (ok v).2
  · let V := {x : Word // decide (Packet x)=false}
    have src := K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))
    refine (src.lit [false]).eq (fun v => ?_)
    change [false]=[language v.val]
    rw [language,v.property]
    rfl

theorem upper_of (h : OnFragment) : Single.StandardSpace language := by
  obtain ⟨p,q,l,r⟩ := K.fixed (algorithm_of h)
  exact Tiny.standardSpace p l r

theorem exact_lower (L : Language) (h : Single.StandardSpace L) :
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, language (encode x)=L x ∧ TwoColumn.SafetyShape (F x) ∧
        TwoColumn.ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨F,encode,q,e,p,w⟩ := Bounded.exact_lower L h
  refine ⟨F,encode,q,e,p,fun x => ?_⟩
  obtain ⟨_,s,r⟩ := w x
  have fmt : Packet (encode x) := ⟨0,F x,Nat.le_of_eq r.two.1,r.encoded⟩
  refine ⟨?_,s,r⟩
  rw [language,decide_eq_true fmt,Bool.true_and]
  exact r.answer

theorem lower (L : Language) (h : Single.StandardSpace L) : DTDS.Reduces L language := by
  obtain ⟨_,f,_,p,_,w⟩ := exact_lower L h
  exact ⟨f,p,fun x => (w x).1⟩

theorem complete_of (h : OnFragment) : Complete language := ⟨upper_of h,lower⟩

end Foundations.Machine.Bounded.History
