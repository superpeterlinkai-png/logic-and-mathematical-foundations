import PrintCases
import FrontPolyDigits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

theorem address_ok (n : Nat) (a : Num c r) (b : Num c i) (p : ∀ x,0<r x) :
    Print c (fun x => Arena.unary (m:=1) (Tape.addr (Fixed.address n (r x)) (i x) (r x))) := by
  refine ExprOut.accumulate (atoms:=fun x => @Finite.play (r x+(n+1)) 1) a
    (fun x j => Tape.lit (.atom (Fixed.address n (r x) j)) (Tape.digit (i x) j))
    (fun x => Tape.constE (Fixed.address n (r x) 0) true)
    (fun x => Tape.addr (Fixed.address n (r x)) (i x)) (fun _ => rfl) (fun _ _ => rfl)
    (const_ok _ (zero_ok n p) true) ?_
  apply ExprOut.litBit _ ((b.up r).digit a.index)
  exact position_ok n a (fun _ => Nat.le_refl _)

theorem ones_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print c (fun x => Arena.unary (m:=1) (Tape.ones (Fixed.address n (r x)) (r x))) := by
  refine ExprOut.accumulate (atoms:=fun x => @Finite.play (r x+(n+1)) 1) a
    (fun x j => .atom (Fixed.address n (r x) j))
    (fun x => Tape.constE (Fixed.address n (r x) 0) true)
    (fun x => Tape.ones (Fixed.address n (r x))) (fun _ => rfl) (fun _ _ => rfl)
    (const_ok _ (zero_ok n p) true) ?_
  exact position_ok n a (fun _ => Nat.le_refl _)

end Foundations.Machine.PrintLower
