import ColumnParseCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Agency BitSyntax Fragment
variable {X : Type} {n : X → Nat} {a b : X → Word}

/-- The column pass is called only after successful validation of an entire
    one-agent packet. The subtype witnesses are used to prove its behavior. -/
theorem K.fragment (h : K n a b) :
    Bit n a (fun x => decide (Packet (b x))) := by
  apply K.byCases (header h)
  · let Y := {x // one (b x)=true}
    have valid (y : Y) := (one_iff (b y.val)).mp y.property
    let f (y : Y) := Classical.choose (valid y)
    have e (y : Y) : b y.val = packet (f y) := Classical.choose_spec (valid y)
    have good := (h.pull (fun y : Y => y.val)).eq e
    refine K.eq (small (f:=f) good) (fun y => ?_)
    dsimp only
    rw [decide_packet,e,check_packet]
  · let Y := {x // one (b x)=false}
    refine ((h.pull (fun y : Y => y.val)).lit [false]).eq (fun y => ?_)
    have z : ¬ Packet (b y.val) := by
      rintro ⟨f,_,_,p⟩
      have g := (one_iff (b y.val)).mpr ⟨_,p⟩
      rw [y.property] at g
      contradiction
    dsimp only
    rw [decide_eq_false z]

theorem fragment : Bit List.length (fun x : Word => x) (fun x => decide (Packet x)) :=
  (K.source (a:=fun x : Word => x) (.id List.length)).fragment

end Foundations.Machine.Bounded
