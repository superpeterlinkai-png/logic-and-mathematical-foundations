import ColumnPrintAddress

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.TwoColumn.Print
open Machine.Poly Machine.PrintLower Wire Tableau
variable {c : Ctx} {r : c.X → Nat} {A : Type} [Enum A] [DecidableEq A]

theorem select (D : Tape A) (a : Num c r) (b : Bool) (f : ∀ x, View A → Form A (r x))
    (e : ∀ u, Out c (slots A r) (fun x => f x u)) :
    Out c (slots A r) (fun x => D.select b (f x)) := by
  refine Out.table D.fallback f e Enum.vals (fun _ j => (b,.view j)) ?_
  intro j
  exact position A a b (fun _ => .view j)
    (((Num.const c (1+2*count A)).add ((Num.const c 2).mul a)).add (.const c j.val))

theorem test (A : Type) [Enum A] [DecidableEq A] (a : Num c r) (b : Bool) :
    Out c (slots A r) (fun _ => Tape.test b) := (dummy A a).constE b

theorem delta (D : Tape A) (a : Num c r) (p : ∀ x, 0<r x) (u z : View A) :
    Out c (slots A r) (fun _ => D.delta u z) := by
  have rhs (b : Bool) := (last A a p true).cond
    (test A a (decide (z.c = D.step b (if b then u.c else u.l) u.c D.blank)))
    (test A a (decide (z.c = D.step b (if b then u.c else u.l) u.c u.r)))
  exact (zero A a p true).cond (rhs true) (rhs false)

theorem move (D : Tape A) (a : Num c r) (p : ∀ x, 0<r x) (u z : View A) :
    Out c (slots A r) (fun _ => D.move u z) :=
  (last A a p false).cond (delta D a p u z) (test A a (decide (z=u)))

theorem signals (a : Num c r) (p : ∀ x, 0<r x) (u : View A) (v : A) :
    Out c (slots A r) (fun _ => Tape.signals u v) := by
  have left := (before A a p false).both (test A a (decide (u.l=v)))
  have right := (before A a p true).both (test A a (decide (u.r=v)))
  have offer := position A a false (fun _ => .offer v) (.const c (1+key v))
  have ask := position A a false (fun _ => .ask v) (.const c (1+count A+key v))
  exact (offer.neg.iffE ((same A a).both (test A a (decide (u.c=v))))).both
    (ask.iffE (left.orE right))

theorem run (D : Tape A) (a : Num c r) (p : ∀ x, 0<r x) :
    Out c (slots A r) (fun x => D.runRule (r x)) := by
  refine (countUp A a p).both ((fixed A a).both ?_)
  refine select D a false (fun _ u => D.select true (fun z =>
    .both (Tape.test (!(D.reject u.c))) (.both (D.move u z) (allE (Tape.signals u))))) ?_
  intro u
  refine select D a true (fun _ z =>
    .both (Tape.test (!(D.reject u.c))) (.both (D.move u z) (allE (Tape.signals u)))) ?_
  intro z
  exact (test A a (!(D.reject u.c))).both ((move D a p u z).both
    (Out.every (fun _ => Tape.signals u) (signals a p u) Enum.vals (dummy A a)))

/-- Offer and request slots precede the variable-width address fields.
    Only the distance to the following block depends on the radius. -/
theorem until_mark (a : Num c r) (v : A) :
    Num c (fun x => (layout A (r x)).width - (layout A (r x)).off (.offer v)) := by
  let d := (layout A 0).width - (layout A 0).off (.offer v)
  refine ((Num.const c d).add ((Num.const c 4).mul a)).eq (fun x => ?_)
  have k := key_lt v
  simp only [d,Layout.width,Layout.off,layout,size,indexOf]
  omega

theorem trigger (a : Num c r) (v : A) :
    @Out c (fun _ => Nat) (fun _ => id) (fun x => (layout A (r x)).trigger v) := by
  have m := until_mark a v
  have n := m.add (.const c 1)
  have g := Num.const c ((layout A 0).off (.ask v)-(layout A 0).off (.offer v))
  refine Out.both (Out.both (Out.atom _ ?_) (Out.atom _ ?_)) (Out.atom _ ?_)
  · exact m
  · exact n
  · exact g

theorem ask (A : Type) [Enum A] [DecidableEq A] (a : Num c r) :
    Raw c (fun x => Tape.askForm A (r x)) := by
  have e : @Out c (fun _ => Nat) (fun _ => id) (fun _ => .atom default) :=
    Out.atom _ (.const c 0)
  exact (Out.every (fun x v => .neg ((layout A (r x)).trigger v))
    (fun v => (trigger a v).neg) Enum.vals e).neg

end Foundations.TwoColumn.Print
