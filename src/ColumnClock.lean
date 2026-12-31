import ColumnClockTags

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Encoding Recall BitSyntax Breakpoint.Clock
variable {X Q : Type} {n : X → Nat} {a : X → Word} {f : X → BForm}
variable {t : ∀ x, Lasso.Tests (Bridge.Row (f x))}

theorem K.scheduleLength (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => Front.bars ((t x).schedule (f x)).length) :=
  (ClockScan.machine (ClockScan.tags h) (h.lit [])).length.eq
    (fun x => congrArg Front.bars (ClockScan.width (t x) (fun _ => false) (f x)))

/-- Include the final green position, also when there are no untils. -/
theorem K.slots (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => Sweep.pack
      (fun j : Index ((t x).schedule (f x)) => Front.bars j.val) Enum.vals) :=
  (h.scheduleLength (t:=t)).succBars.enumerate

theorem ClockScan.turn_eq (t : Lasso.Tests Q) (f : BForm) (q : Q)
    (i j : Index (t.schedule f)) :
    (if decide (i.val=(t.schedule f).length) then [decide (j.val=0)]
      else if (((t.slots f).map (fun g => g q)).get? i.val).getD false then
        [decide (j.val=i.val+1)] else [decide (j.val=i.val)]) = [t.turn f q i j] := by
  have l : (t.schedule f).length=(t.slots f).length := List.length_map _ _
  have r : i.val < (t.schedule f).length+1 := i.isLt
  by_cases e : i.val < (t.slots f).length
  · have w : i.val ≠ (t.schedule f).length := by omega
    simp only [decide_eq_false w,Bool.false_eq_true,if_false,List.get?_map,
      List.get?_eq_get e,Option.map_some,Option.getD_some,Lasso.Tests.turn,dif_pos e]
    change (if (t.slots f).get ⟨i.val,e⟩ q then [decide (j.val=i.val+1)] else [decide (j.val=i.val)]) = _
    cases (t.slots f).get ⟨i.val,e⟩ q <;> rfl
  · have w : i.val=(t.schedule f).length := by omega
    rw [Lasso.Tests.turn,dif_neg e,decide_eq_true w,if_pos rfl]

variable {exit start : ∀ x, Bridge.Mask (f x) → Bridge.Row (f x) → Bool}
variable {q : ∀ x, Bridge.Row (f x)}
variable {i j : ∀ x, Index ((Bridge.tests (exit x) (start x)).schedule (f x))}

theorem K.slotBits (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (hq : K n a (fun x => Keys.vector (q x))) :
    K n a (fun x => ((Bridge.tests (exit x) (start x)).slots (f x)).map (fun g => g (q x))) := by
  refine (ClockScan.machine (ClockScan.tags h) hq).eq (fun x => ?_)
  dsimp only
  rw [ClockScan.row_bits]
  exact ClockScan.values (Bridge.tests (exit x) (start x)) (q x) (f x)

theorem K.turn (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (hq : K n a (fun x => Keys.vector (q x)))
    (hi : K n a (fun x => Front.bars (i x).val))
    (hj : K n a (fun x => Front.bars (j x).val)) :
    Bit n a (fun x => (Bridge.tests (exit x) (start x)).turn (f x) (q x) (i x) (j x)) := by
  have done := hi.sameBars (h.scheduleLength (t:=fun x => Bridge.tests (exit x) (start x)))
  have current := (h.slotBits (exit:=exit) (start:=start) hq).nth hi
  have reset := hj.sameBars (v:=fun _ => 0) (h.lit [])
  exact (done.ite reset (current.ite (hj.sameBars hi.succBars) (hj.sameBars hi))).eq
    (fun x => ClockScan.turn_eq (Bridge.tests (exit x) (start x)) (f x) (q x) (i x) (j x))

end Foundations.Machine.Bounded
