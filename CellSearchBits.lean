import ExpPair

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Breakpoint Bits
variable {X : Type} {n : X → Nat} {a b : X → Word}

/-- Prefixing a constant bit to a computed string is a fixed program. -/
theorem K.mark (h : K n a b) (d : Bool) : K n a (fun x => d::b x) :=
  (h.lit [d]).cat h

namespace Binary

structure Rest (b : X → Word) where
  x : X
  v : Word
  limit : v.length ≤ (b x).length

def zeroStep (v : Word) : Word :=
  if v.isEmpty then [false,true] else
  if v.head?.getD false then [false,false] else true::v.drop 1

theorem zeroRoute (b : X → Word) (x : X) (v : Word) (l : v.length ≤ (b x).length) :
    Reach (Rest.x (b:=b)) Rest.v (fun j => zeroStep j.v) x v [isZero v] := by
  induction v with
  | nil => exact Route.last ⟨⟨x,[],l⟩,rfl,rfl,rfl⟩
  | cons d v ih =>
    cases d with
    | true => exact Route.last ⟨⟨x,true::v,l⟩,rfl,rfl,rfl⟩
    | false =>
      exact Route.more ⟨⟨x,false::v,l⟩,rfl,rfl,rfl⟩ (ih (Nat.le_of_succ_le l))

structure Cursor (b : X → Word) where
  x : X
  acc : Word
  v : Word
  limit : acc.length + v.length ≤ (b x).length

def cursorWord (r : Cursor b) := pair r.acc r.v

def borrowStep (u v : Word) : Word :=
  if v.isEmpty then false::u else
  if v.head?.getD false then false::(u ++ (false::v.drop 1))
  else true::pair (u ++ [true]) (v.drop 1)

theorem borrowRoute (b : X → Word) (x : X) (u v : Word)
    (l : u.length+v.length ≤ (b x).length) :
    Reach (Cursor.x (b:=b)) cursorWord (fun r => borrowStep r.acc r.v) x
      (pair u v) (u++borrow v) := by
  induction v generalizing u with
  | nil =>
    rw [borrow,List.append_nil]
    exact Route.last ⟨⟨x,u,[],l⟩,rfl,rfl,rfl⟩
  | cons d v ih =>
    cases d with
    | true => exact Route.last ⟨⟨x,u,true::v,l⟩,rfl,rfl,rfl⟩
    | false =>
      have next := ih (u++[true]) (by
        simp only [List.length_append,List.length_cons,List.length_nil] at *
        omega)
      rw [List.append_assoc] at next
      exact Route.more ⟨⟨x,u,false::v,l⟩,rfl,rfl,rfl⟩ next

end Binary

open Binary

theorem K.isZero (h : K n a b) : Bit n a (fun x => Bits.isZero (b x)) := by
  have s : K (fun r : Rest b => n r.x) Rest.v Rest.v :=
    K.source ((h.size.pull Rest.x).le (fun r => r.limit))
  have one := s.empty.ite (s.lit [false,true]) (s.head.ite (s.lit [false,false]) (s.tail.mark true))
  exact h.thenK (iterate (i:=Rest.x) (t:=fun r => zeroStep r.v) one
    (fun x => zeroRoute b x (b x) (Nat.le_refl _)))

theorem K.borrow (h : K n a b) : K n a (fun x => Bits.borrow (b x)) := by
  let k := Cursor.x (b:=b)
  have bound := h.size.pull k
  have src : K (fun r : Cursor b => n r.x) cursorWord cursorWord := by
    apply K.source
    refine bound.pad.le ?_
    intro r
    have limit := r.limit
    dsimp only [cursorWord,k]
    rw [pair_length]
    omega
  have s : K (fun r : Cursor b => n r.x) cursorWord Cursor.acc := K.fst src
  have t : K (fun r : Cursor b => n r.x) cursorWord Cursor.v := K.snd src
  have one := t.empty.ite (s.mark false) (t.head.ite
    ((s.cat (t.tail.mark false)).mark false) (((s.cat (s.lit [true])).pair t.tail).mark true))
  refine ((h.lit []).pair h).thenK (iterate (i:=k) (s:=cursorWord) (t:=fun r => borrowStep r.acc r.v) one ?_)
  intro x
  exact borrowRoute b x [] (b x) (by simp)

theorem K.decrement (h : K n a b) : K n a (fun x => Bits.decrement (b x)) :=
  h.isZero.ite h h.borrow

end Foundations.Machine.Bounded
