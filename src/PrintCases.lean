import PrintTables
import RetainPrintCode
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

theorem width_ok (n : Nat) (a : Num c r) : Num c (fun x => r x+(n+1)) :=
  a.add (.const c (n+1))

theorem fallback_ok (n : Nat) (a : Num c r) :
    Print c (fun x => .play (Fixed.fallback n (r x))) :=
  Print.play _ (a.add (.const c n))

theorem slot_ok (a : Num c r) (j : Fin n) :
    Print c (fun x => .play (Fixed.slot (r x) j)) := Print.play _ (a.add (.const c j.val))

theorem zero_ok (n : Nat) (p : ∀ x,0<r x) :
    Print c (fun x => .play (Fixed.address n (r x) 0)) := by
  apply Print.play
  exact (Num.const c 0).eq (fun x => by rw [Fixed.address,dif_pos (p x)];rfl)

theorem position_ok (n : Nat) (i' : Num c i) (l : ∀ x,i x≤r x) :
    Print (child c i) (fun z => .play (Fixed.address n (r z.1) z.2.val)) := by
  apply Print.play
  refine i'.index.eq (fun z => ?_)
  dsimp only
  rw [Fixed.address,dif_pos (Nat.lt_of_lt_of_le z.2.isLt (l z.1))]
  rfl

theorem initial_ok (a : Num c r) (v : Cases Bool n) :
    Print c (fun x => Arena.unary (m:=1) (Fixed.initial (r x) v)) := by
  apply table_ok (atoms:=fun x => @Finite.play (r x+(n+1)) 1)
    (fun x => Tape.constE (Fixed.fallback n (r x))) _ v (fun x => Fixed.slot (r x))
  · exact slot_ok a
  · intro b;exact const_ok _ (fallback_ok n a) b

end Foundations.Machine.PrintLower
