import CellSearchScan
import ExpBit
import SearchStack

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Breakpoint Bits Front
variable {X Y : Type}

/-- Local tests are single fixed programs on the original parameter and one
    or two arbitrary full-width vertex words. The size parameter does not
    increase when an additional vertex is supplied. -/
structure RealizableSearch (n : X → Nat) (a : X → Word) (w : X → Nat)
    (D : (x : X) → Search (Fin (2^w x))) [∀ x, DecidableRel (D x).edge]
    [∀ x, DecidablePred (D x).start] [∀ x, DecidablePred (D x).first]
    [∀ x, DecidablePred (D x).second] : Prop where
  width : K n a (fun x => bars (w x))
  start : Bit (fun i : Index w => n i.1) (fun i => pair (a i.1) (encode i.2))
    (fun i => decide ((D i.1).start i.2))
  first : Bit (fun i : Index w => n i.1) (fun i => pair (a i.1) (encode i.2))
    (fun i => decide ((D i.1).first i.2))
  second : Bit (fun i : Index w => n i.1) (fun i => pair (a i.1) (encode i.2))
    (fun i => decide ((D i.1).second i.2))
  edge : Bit (fun i : Ends w => n i.1)
    (fun i => pair (a i.1) (pair (encode i.2.1) (encode i.2.2)))
    (fun i => decide ((D i.1).edge i.2.1 i.2.2))

variable {n : X → Nat} {a : X → Word} {w : X → Nat}
  {j : Y → X} {f : Y → Word} {u v : (y : Y) → Fin (2^w (j y))}

theorem Bit.onIndex {test : (x : X) → Fin (2^w x) → Bool}
    (h : Bit (fun i : Index w => n i.1) (fun i => pair (a i.1) (encode i.2))
      (fun i => test i.1 i.2))
    (base : K (fun y => n (j y)) f (fun y => a (j y)))
    (one : K (fun y => n (j y)) f (fun y => encode (u y))) :
    Bit (fun y => n (j y)) f (fun y => test (j y) (u y)) :=
  (base.pair one).thenK (h.pull (fun y => ⟨j y,u y⟩))

theorem Bit.onEnds {test : (x : X) → Fin (2^w x) → Fin (2^w x) → Bool}
    (h : Bit (fun i : Ends w => n i.1)
      (fun i => pair (a i.1) (pair (encode i.2.1) (encode i.2.2)))
      (fun i => test i.1 i.2.1 i.2.2))
    (base : K (fun y => n (j y)) f (fun y => a (j y)))
    (one : K (fun y => n (j y)) f (fun y => encode (u y)))
    (two : K (fun y => n (j y)) f (fun y => encode (v y))) :
    Bit (fun y => n (j y)) f (fun y => test (j y) (u y) (v y)) :=
  (base.pair (one.pair two)).thenK (h.pull (fun y => ⟨j y,u y,v y⟩))

/-- A case split can equivalently be specified by two covering
    parameterizations. Each parameter in a branch must reproduce the
    original input, output and size exactly. -/
theorem K.cover {Z : Type} {ny : Y → Nat} {nz : Z → Nat}
    {sy ty : Y → Word} {sz tz : Z → Word} {b : X → Word} {q : X → Bool}
    (g : Bit n a q) (l : K ny sy ty) (r : K nz sz tz)
    (e : ∀ x, if q x then ∃ y, ny y=n x ∧ sy y=a x ∧ ty y=b x
      else ∃ z, nz z=n x ∧ sz z=a x ∧ tz z=b x) : K n a b := by
  apply K.byCases g
  · obtain ⟨p,t,h,w⟩ := l.fixed
    refine ⟨p,_,⟨t,h,fun _ => Nat.le_refl _⟩,?_⟩
    intro x
    have eq := e x.val
    rw [if_pos x.property] at eq
    obtain ⟨y,u,v,d⟩ := eq
    dsimp only
    rw [← u,← v,← d]
    exact w y
  · obtain ⟨p,t,h,w⟩ := r.fixed
    refine ⟨p,_,⟨t,h,fun _ => Nat.le_refl _⟩,?_⟩
    intro x
    have eq := e x.val
    rw [if_neg (by rw [x.property];decide)] at eq
    obtain ⟨z,u,v,d⟩ := eq
    dsimp only
    rw [← u,← v,← d]
    exact w z

end Foundations.Machine.Bounded
