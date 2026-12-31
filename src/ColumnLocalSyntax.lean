import ColumnLocalSpec

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Recall Encoding BitSyntax PrintLower
variable {X Y : Type} {n : X → Nat} {a : X → Word} {d : Y → Word} {j : Y → X}
variable {f g : X → BForm} {P : X → Prop}

theorem Testable.atBase (h : Testable n a P) (r : LinkTo n a d j) :
    Testable (fun y => n (j y)) d (fun y => P (j y)) := by
  obtain ⟨_,e,w⟩ := h
  exact ⟨_,e.atBase r,fun y => w (j y)⟩

theorem K.formEq (h : K n a (fun x => raw (f x))) (u : K n a (fun x => raw (g x))) :
    Testable n a (fun x => f x=g x) :=
  (h.equal u).iff (fun _ => Fragment.raw_inj ..)

theorem K.formNeg (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (.neg (f x))) := (h.lit (unary 1 [])).cat h

theorem K.formNext (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (.next (f x))) := (h.lit (unary 4 [])).cat h

theorem K.formBox (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (.box (f x))) :=
  (h.lit (unary 3 (BitSyntax.put 0 []))).cat h

theorem K.formConj (h : K n a (fun x => raw (f x))) (u : K n a (fun x => raw (g x))) :
    K n a (fun x => raw (.conj (f x) (g x))) :=
  ((h.lit (unary 2 [])).cat (h.cat u)).eq (fun _ => (raw_conj ..).symm)

theorem K.formUntil (h : K n a (fun x => raw (f x))) (u : K n a (fun x => raw (g x))) :
    K n a (fun x => raw (.untilF (f x) (g x))) :=
  ((h.lit (unary 5 [])).cat (h.cat u)).eq
    (fun x => Retain.key_until (embed (Fin 1) (f x)) (embed (Fin 1) (g x)))

theorem K.colRaw {u : ∀ x, Bridge.Col (f x)}
    (h : K n a (fun x => Fragment.colKey (u x))) :
    K n a (fun x => raw (u x).val) := h

theorem K.familyCols (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    Family n a (A:=fun x => Bridge.Col (f x)) (fun _ => Fragment.colKey) := h.rowColumns

end Foundations.Machine.Bounded
