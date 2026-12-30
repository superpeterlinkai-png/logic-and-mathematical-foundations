import ColumnPrintSyntax

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.TwoColumn.Print
open Machine.Poly Machine.PrintLower Wire Tableau
variable {c : Ctx} {r i : c.X → Nat}

def slots (A : Type) [Enum A] [DecidableEq A] {X : Type} (r : X → Nat) (x : X) :=
  (layout A (r x)).pos

variable (A : Type) [Enum A] [DecidableEq A]

theorem size_num (a : Num c r) : Num c (fun x => size A (r x)) :=
  ((Num.const c (1+2*count A)).add ((Num.const c 2).mul a)).add (.const c (count (View A)))

theorem width_num (a : Num c r) : Num c (fun x => (layout A (r x)).width) :=
  ((Num.const c 2).mul (size_num A a)).add (.const c 3)

theorem width_pred (a : Num c r) : Num c (fun x => (layout A (r x)).width-1) :=
  ((Num.const c 2).mul (size_num A a)).add (.const c 2)

theorem position (a : Num c r) (next : Bool) (j : ∀ x, Wire A (r x))
    (k : Num c (fun x => indexOf (j x))) :
    Out c (slots A r) (fun x => .atom (next,j x)) := by
  apply Out.atom
  have b := ((Num.const c 2).mul k).add (.const c 3)
  cases next
  · exact (Num.const c 0).add b
  · exact (width_num A a).add b

theorem dummy (a : Num c r) : Out c (slots A r) (fun _ => .atom default) :=
  position A a false (fun _ => .dummy) (.const c 0)

theorem address_bit (a : Num c r) (j : Num c i) (h : ∀ x, i x<r x) (next b : Bool) :
    Out c (slots A r) (fun x => .atom (addr next b (i x))) := by
  apply position A a next (fun x => idx b (i x))
  have base := Num.const c (1+2*count A)
  cases b
  · refine (base.add j).eq (fun x => ?_)
    dsimp only
    rw [idx,dif_pos (h x)]
    rfl
  · refine ((base.add a).add j).eq (fun x => ?_)
    dsimp only
    rw [idx,dif_pos (h x)]
    rfl

theorem at_index (a : Num c r) (next b : Bool) :
    Out (child c r) (fun z => slots A r z.1) (fun z => .atom (addr next b z.2.val)) :=
  address_bit A (a.up r) a.index (fun z => z.2.isLt) next b

/-- The bits of the input-cell number are read from its unary representation. -/
theorem address (a : Num c r) (p : ∀ x, 0<r x) (j : Num c i) (b : Bool) :
    Out c (slots A r) (fun x => TurnOrder.Challenge.Tape.addr (addr false b) (i x) (r x)) := by
  refine Out.accumulate a
    (fun x k => TurnOrder.Challenge.Tape.lit (.atom (addr false b k))
      (TurnOrder.Challenge.Tape.digit (i x) k))
    (fun x => TurnOrder.Challenge.Tape.addr (addr false b) (i x)) (fun _ _ => rfl) ?_ ?_
  · exact (address_bit A a (.const c 0) p false b).constE true
  · exact (at_index A a false b).litBit ((j.up r).digit a.index)

theorem carry (a : Num c r) (p : ∀ x, 0<r x) (j : Num c i) (l : ∀ x, i x≤r x) (b : Bool) :
    Out c (slots A r) (fun x => TurnOrder.Challenge.Tape.ones (addr false b) (i x)) := by
  refine Out.accumulate j (fun _ k => .atom (addr false b k))
    (fun _ => TurnOrder.Challenge.Tape.ones (addr false b)) (fun _ _ => rfl) ?_ ?_
  · exact (address_bit A a (.const c 0) p false b).constE true
  · exact address_bit A (a.up i) j.index (fun z => Nat.lt_of_lt_of_le z.2.isLt (l z.1)) false b

theorem zero (a : Num c r) (p : ∀ x, 0<r x) (b : Bool) :
    Out c (slots A r) (fun _ => Wire.zero b) := address A a p (.const c 0) b

theorem last (a : Num c r) (p : ∀ x, 0<r x) (b : Bool) :
    Out c (slots A r) (fun _ => Wire.last b) := carry A a p a (fun _ => Nat.le_refl _) b

theorem increment (a : Num c r) (p : ∀ x, 0<r x) (b : Bool) :
    Out (child c r) (fun z => slots A r z.1) (fun z => inc b z.2.val) :=
  ((at_index A a false b).iffE
    (carry A (a.up r) (fun z => p z.1) a.index (fun z => Nat.le_of_lt z.2.isLt) b)).neg

theorem eq_bits (a : Num c r) (f g : ∀ x, Nat → Form A (r x))
    (h : Out (child c r) (fun z => slots A r z.1) (fun z => f z.1 z.2.val))
    (k : Out (child c r) (fun z => slots A r z.1) (fun z => g z.1 z.2.val)) :
    Out c (slots A r) (fun x => eqBits (f x) (g x)) :=
  Out.finite a (fun x j => iffE (f x j.val) (g x j.val)) (h.iffE k) (dummy A a)

theorem same (a : Num c r) : Out c (slots A r) (fun _ => Wire.same) :=
  eq_bits A a (fun _ => item false) (fun _ => item true)
    (at_index A a false false) (at_index A a false true)

theorem before (a : Num c r) (p : ∀ x, 0<r x) (b : Bool) :
    Out c (slots A r) (fun _ => Wire.before b) :=
  (last A a p b).neg.both (eq_bits A a (fun _ => inc b) (fun _ => item (!b))
    (increment A a p b) (at_index A a false (!b)))

theorem countUp (a : Num c r) (p : ∀ x, 0<r x) :
    Out c (slots A r) (fun _ => Wire.countUp) :=
  eq_bits A a (fun _ => inc false) (fun _ j => .atom (addr true false j))
    (increment A a p false) (at_index A a true false)

theorem fixed (a : Num c r) : Out c (slots A r) (fun _ => Wire.fixed) :=
  eq_bits A a (fun _ => item true) (fun _ j => .atom (addr true true j))
    (at_index A a false true) (at_index A a true true)

end Foundations.TwoColumn.Print
