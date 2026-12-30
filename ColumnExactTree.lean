import ColumnExact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Encoding Recall BitSyntax BinaryTree PrintLower
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}

namespace Safety

/-- These selectors are total. A missing child returns the input
    itself. Reconstruction checks all required constructors later. -/
def left : BForm → BForm
  | .atom j => .atom j
  | .neg u | .next u | .box u => u
  | .conj u _ | .untilF u _ => u

def right : BForm → BForm
  | .conj _ v | .untilF _ v => v
  | u => u

def afterRoot (f : BForm) := (Layers.parts f).drop 1

theorem split (f : BForm) : Layers.parts f=f::afterRoot f := by cases f <;> rfl

theorem child (f : BForm) :
    afterRoot f ++ [f] = left f :: (afterRoot f ++ [f]).drop 1 := by
  cases f with
  | atom _ => rfl
  | neg u | box u | next u | conj u _ | untilF u _ => cases u <;> rfl

theorem dropKey (x y : Word) : (x++y).drop x.length = y := by
  induction x <;> simp [*]

theorem second (f : BForm) :
    (if SourceCols.matchesHead (unary 2 []) (raw f) then
      ((raw f).drop 3).drop (raw (left f)).length
    else if SourceCols.matchesHead (unary 5 []) (raw f) then
      ((raw f).drop 6).drop (raw (left f)).length
    else raw f) = raw (right f) := by
  cases f with
  | conj p q =>
    rw [raw_conj]
    exact dropKey (raw p) (raw q)
  | untilF p q =>
    have e : unary 5 [] ++ (raw p ++ raw q) = raw (.untilF p q) :=
      Retain.key_until (embed (Fin 1) p) (embed (Fin 1) q)
    rw [← e]
    exact dropKey (raw p) (raw q)
  | _ => rfl

end Safety

open Safety

theorem K.asPacket (h : K n a (fun x => raw (f x))) :
    K n a (fun x => packet (embed (Fin 1) (f x))) :=
  (h.lit [true,false]).cat h

theorem K.formLeft (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (left (f x))) := by
  have tab : K n a (fun x => Bounded.pair (raw (f x)) (Sweep.pack raw (afterRoot (f x)))) :=
    h.asPacket.columns.eq (fun x => by rw [Safety.split];rfl)
  have tail : K n a (fun x => Sweep.pack raw (afterRoot (f x) ++ [f x])) :=
    (tab.snd.cat h.field).eq (fun x => by
      rw [pack_append,Sweep.pack,Sweep.pack,List.append_nil])
  have top : K n a (fun x => Bounded.pair (raw (left (f x)))
      (Sweep.pack raw ((afterRoot (f x) ++ [f x]).drop 1))) :=
    tail.eq (fun x => by rw [child];rfl)
  exact top.fst

theorem K.formRight (h : K n a (fun x => raw (f x))) :
    K n a (fun x => raw (right (f x))) := by
  have bin := Fragment.starts_bit h (unary 2 [])
  have temporal := Fragment.starts_bit h (unary 5 [])
  have need := h.formLeft.length
  have c := h.drop (u:=fun _ => 3) (h.lit (Front.bars 3))
  have u := h.drop (u:=fun _ => 6) (h.lit (Front.bars 6))
  exact (bin.ite (c.drop need) (temporal.ite (u.drop need) h)).eq (fun x => Safety.second (f x))

end Foundations.Machine.Bounded
