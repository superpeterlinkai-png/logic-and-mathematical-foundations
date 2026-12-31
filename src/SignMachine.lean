import SignSpec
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

variable {w : (x:X) → RowF (φ x)} {z : (x:X) → Bridge.Col (φ x)}

theorem one (h : Input n a φ)
    (hu : K n a (fun x => Keys.vector (q x))) (hv : K n a (fun x => Keys.vector (r x)))
    (hw : K n a (fun x => Keys.vector (w x))) (ok : Bool)
    (hz : K n a (fun x => Fragment.colKey (z x))) :
    Testable n a (fun x => Clause (q x) (r x) (w x) ok (z x)) := by
  refine (h.text.label hz.colRaw (fun x => (z x).property) hu).imp
    ((h.columns.all (p:=fun x => Unary (q x) (r x) (w x) ok (z x).val) ?_).both
    ((h.columns.product h.columns).all (p:=fun x => Binary (q x) (z x).val) ?_))
  · intro Y j d i δ hi
    have m := h.map δ
    have l := hz.colRaw.atBase δ
    have e := hi.colRaw
    have s := fun y => (i y).property
    have u := m.text.label e s (hu.atBase δ)
    have v := m.text.label e s (hv.atBase δ)
    have a := m.text.label e s (hw.atBase δ)
    exact ((l.formEq e.formNeg).imp v).both (((l.formEq e.formNext).imp u).both
      ((l.formEq e.formBox).imp ((Bit.const l ok).test.both a)))
  · intro Y j d i δ hi
    have l := hz.colRaw.atBase δ
    have t := (h.map δ).text
    have r := hu.atBase δ
    have u := hi.fst.colRaw
    have v := hi.snd.colRaw
    exact ((l.formEq (u.formConj v)).either (l.formEq (u.formUntil v))).imp
      ((t.label u (fun y => (i y).1.property) r).both (t.label v (fun y => (i y).2.property) r))

theorem booleans {P : X → Bool → Prop} (h : ∀ i, Testable n a (fun x => P x i)) :
    Testable n a (fun x => ∀ i, P x i) :=
  ((h false).both (h true)).iff fun _ =>
    ⟨fun z i => by cases i;exact z.1;exact z.2,fun z => ⟨z false,z true⟩⟩

theorem good (h : Input n a φ) {t : (x:X) → Book (φ x)}
    (e : ∀ d p, K n a (fun x => Keys.vector (t x d p))) (b : Bool) :
    Testable n a (fun x => Good b (t x)) := by
  unfold Good
  apply booleans
  intro c
  apply booleans
  intro p
  refine h.columns.all (p:=fun x => Clause (t x c p) (t x c (!p))
    (t x true p) (!c || (p==b))) ?_
  intro Y j d z δ hz
  exact one (h.map δ) ((e c p).atBase δ) ((e c (!p)).atBase δ)
    ((e true p).atBase δ) _ hz

abbrev Quad (f : BForm) := (RowF f × RowF f) × (RowF f × RowF f)

def restore {f : BForm} (r : Quad f) : Book f
  | false, false => r.1.1
  | false, true => r.1.2
  | true, false => r.2.1
  | true, true => r.2.2

theorem signs (h : Input n a φ) (b : Bool) :
    Testable n a (fun x => inside b true (φ x)) := by
  have double := h.rows.product h.rows
  refine Testable.iff ((double.product double).some (p:=fun x t =>
    Good b (restore t) ∧ bit t.1.2 (φ x)) ?_) ?_
  · intro Y j d t δ ht
    have u := h.map δ
    refine (good u (t:=fun y => restore (t y)) ?_ b).both
      (u.text.label u.readFormula (fun _ => Local.member _) ht.fst.snd)
    intro d p
    cases d <;> cases p
    · exact ht.fst.fst
    · exact ht.fst.snd
    · exact ht.snd.fst
    · exact ht.snd.snd
  · intro x
    rw [← certificate]
    constructor
    · rintro ⟨t,e⟩
      exact ⟨restore t,e⟩
    · rintro ⟨t,e⟩
      let r : Quad (φ x) := ((t false false,t false true),(t true false,t true true))
      have g : restore r=t := by funext d p;cases d <;> cases p <;> rfl
      exact ⟨r,by rw [g];exact e⟩

theorem check (h : Input n a φ) :
    Testable n a (fun x => ∃ b, inside b true (φ x)) := by
  refine ((signs h false).either (signs h true)).iff ?_
  intro x
  constructor
  · rintro (u|u)
    · exact ⟨_,u⟩
    · exact ⟨_,u⟩
  · rintro ⟨b,u⟩
    cases b
    · exact .inl u
    · exact .inr u
end Signed

end Foundations.Machine.Bounded
