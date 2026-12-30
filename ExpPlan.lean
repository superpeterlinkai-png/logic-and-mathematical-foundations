import ExpFamily
import ColumnClock
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding Lasso Breakpoint.Clock
open Bridge (holds label bit R localTest)
abbrev RowF := Bridge.Row
abbrev RowSet := Bridge.Mask
abbrev Probe (f : BForm) := RowSet f → RowF f → Bool
abbrev tasks {f : BForm} (e s : Probe f) := (Bridge.tests e s).schedule f
variable {φ : X → BForm} {E S : (x:X) → Probe (φ x)}
  {j : Y → X} {d : Y → Word}
  {q r : (x:X) → RowF (φ x)} {U V : (x:X) → RowSet (φ x)}

def QueryOK (n : X → Nat) (a : X → Word) (φ : X → BForm)
    (p : (x:X) → Probe (φ x)) :=
  ∀ {Y : Type} (j:Y → X) {d : Y → Word}
    (U : (y:Y) → RowSet (φ (j y))) (q : (y:Y) → RowF (φ (j y))),
    LinkTo n a d j → K (fun y => n (j y)) d (fun y => Keys.vector (U y)) →
    K (fun y => n (j y)) d (fun y => Keys.vector (q y)) →
    Testable (fun y => n (j y)) d (fun y => p (j y) (U y) (q y)=true)

theorem QueryOK.atBase (h : QueryOK n a φ E) (u : LinkTo n a d j) :
    QueryOK (fun y => n (j y)) d (fun y => φ (j y)) (fun y => E (j y)) :=
  fun {_} i {_} t z v => h (fun w => j (i w)) t z (u.trans v)

structure Plan (n : X → Nat) (a : X → Word) (φ : X → BForm)
    (E S : (x:X) → Probe (φ x)) : Prop where
  input : Input n a φ
  leave : QueryOK n a φ E
  beginAt : QueryOK n a φ S

namespace Plan
theorem map (p : Plan n a φ E S) (u : LinkTo n a d j) :
    Plan (fun y => n (j y)) d (fun y => φ (j y)) (fun y => E (j y)) (fun y => S (j y)) :=
  ⟨p.input.map u,QueryOK.atBase p.leave u,QueryOK.atBase p.beginAt u⟩

theorem exiting (p : Plan n a φ E S)
    (h : K n a (fun x => Keys.vector (U x))) (g : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => E x (U x) (q x)=true) :=
  p.leave id U q ⟨K.source h.input⟩ h g

theorem first (p : Plan n a φ E S)
    (h : K n a (fun x => Keys.vector (U x))) (g : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => S x (U x) (q x)=true) :=
  p.beginAt id U q ⟨K.source h.input⟩ h g

variable {i k : (x:X) → Mark (tasks (E x) (S x))}
theorem marks (p : Plan n a φ E S) :
    Family n a (A:=fun x => Mark (tasks (E x) (S x)))
      (fun _ z => pair (Keys.vector z.1) (Front.bars z.2.val)) := by
  have l : Family n a (A:=fun x => Breakpoint.Clock.Index (tasks (E x) (S x)))
      (fun _ z => Front.bars z.val) :=
    p.input.text.slots (t:=fun x => Bridge.tests (E x) (S x))
  exact p.input.rows.product l

theorem green (p : Plan n a φ E S)
    (h : K n a (fun x => Front.bars (i x).2.val)) :
    Testable n a (fun x => Green (tasks (E x) (S x)) (i x).2) := by
  refine (h.equal (p.input.text.scheduleLength (t:=fun x => Bridge.tests (E x) (S x)))).iff ?_
  intro x
  exact ⟨fun e => by
    have l := congrArg List.length e
    simp only [Front.bars_len] at l
    exact l,fun e => congrArg Front.bars e⟩

theorem clock (p : Plan n a φ E S)
    (hi : K n a (fun x => pair (Keys.vector (i x).1) (Front.bars (i x).2.val)))
    (hk : K n a (fun x => Front.bars (k x).2.val)) :
    Testable n a (fun x => Step (tasks (E x) (S x)) (i x).1 (i x).2 (k x).2) :=
  (p.input.text.turn (exit:=E) (start:=S) (q:=fun x => (i x).1)
    (i:=fun x => (i x).2) (j:=fun x => (k x).2) hi.fst hi.snd hk).test.iff
      (fun _ => Tests.turn_iff ..)

end Plan

end Foundations.Machine.Bounded
