import SourceWord
import PrintAddress
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame Alternation TurnOrder TurnOrder.Challenge

namespace TapeWord
variable {c : Ctx} {n : Nat} {r i : c.X → Nat} {w : c.X → Word}
  {b : c.X → Bool} {u v : c.X → Cases Bool n}

theorem positive (a : Num c i) : Bit c (fun x => decide (0<i x)) := by
  apply (Can.nth a (Num.const c 0)).eq
  intro x
  dsimp only
  cases i x <;> simp [Front.bars]

theorem length_ok (h : Can c w) : Num c (fun x => lengthOf (w x)) := by
  have z := Num.length h
  refine Can.eq ((positive z).ite z (Num.const c 1)) (fun x => ?_)
  dsimp only
  unfold lengthOf
  split <;> rfl

def Piece (c : Ctx) (r : c.X → Nat) (u : c.X → Cases Bool n) :=
  Print c (fun x => Arena.unary (m:=1) (Fixed.initial (r x) (u x)))

theorem pieces (a : Bit c b) (h : Piece c r u) (l : Piece c r v) :
    Piece c r (fun x => if b x then u x else v x) := by
  refine Can.eq (a.ite (f:=fun x => key (Arena.unary (Fixed.initial (r x) (u x))))
    (g:=fun x => key (Arena.unary (Fixed.initial (r x) (v x)))) h l) (fun x => ?_)
  dsimp only
  cases b x <;> rfl

theorem select (a : Num c r) (z : Bit c b) (p : Cases Bool n × Cases Bool n) :
    Piece c r (fun x => selectBit p (b x)) :=
  pieces (u:=fun _ => p.2) (v:=fun _ => p.1) z (initial_ok a p.2) (initial_ok a p.1)

theorem cell_ok (F : Fixed n) (a : Num c r) (j : Num c i) (h : Can c w) :
    Piece c r (fun x => cell F (w x) (i x)) := by
  have d := h.nth j
  exact pieces (v:=fun _ => F.empty) (positive (Num.length h))
    (pieces (positive j) (select a d F.tail) (select a d F.head)) (initial_ok a F.empty)

theorem item_ok (F : Fixed n) (a : Num c r) (j : Num c i) (h : Can c w) (p : ∀ x,0<r x) :
    Can c (fun x => item n (r x) (i x) (cell F (w x) (i x))) :=
  clause_ok (address_ok n a j p) (cell_ok F a j h)

/-- 可以在任意已取得输入字的多项式上下文中打印，不要求输入字非空。 -/
theorem print (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) (h : Can c w) :
    Print c (fun x => Arena.unary (m:=1) (F.arena (r x) (w x)).initial) := by
  let l := fun x => lengthOf (w x)
  have e : Num c l := length_ok h
  have rows := Can.asc e (item_ok F (a.up l) e.index (h.up l) (fun z => p z.1))
  exact Can.eq (rows.cat (initial_ok a F.blank)) (fun x => (code F (r x) (w x)).symm)

end TapeWord

theorem word_ok {n : Nat} (F : Fixed n) {r : input.X → Nat} (a : Num input r) (p : ∀ x,0<r x) :
    Print input (fun x => Arena.unary (m:=1) (F.arena (r x) x).initial) :=
  TapeWord.print F a p Can.source

end Foundations.Machine.PrintLower
