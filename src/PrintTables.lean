import PrintFold
import RetainPrint
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

variable {A : Type} {B : c.X → Type} {f g h : ∀ x, Expr (B x)}
  {atoms : ∀ x, B x → Finite (k x) 1}

def ExprOut (c : Ctx) {k : c.X → Nat} {B : c.X → Type}
    (atoms : ∀ x, B x → Finite (k x) 1) (f : ∀ x, Expr (B x)) :=
  Print c (fun x => Expr.emit (atoms x) (f x))

theorem ExprOut.neg (a : ExprOut c atoms f) : ExprOut c atoms (fun x => .neg (f x)) :=
  Print.neg a

theorem ExprOut.both (a : ExprOut c atoms f) (b : ExprOut c atoms g) :
    ExprOut c atoms (fun x => .both (f x) (g x)) := Print.conj a b

theorem ExprOut.lit (a : ExprOut c atoms f) (t : Bool) :
    ExprOut c atoms (fun x => Tape.lit (f x) t) := by
  cases t
  · exact a.neg
  · exact a

theorem ExprOut.litBit (a : ExprOut c atoms f) {t : c.X → Bool} (e : Bit c t) :
    ExprOut c atoms (fun x => Tape.lit (f x) (t x)) := by
  refine Can.eq (e.ite (f:=fun x => key (Expr.emit (atoms x) (f x)))
    (g:=fun x => key (Expr.emit (atoms x) (.neg (f x)))) a a.neg) ?_
  intro x
  dsimp only
  cases t x <;> rfl

theorem ExprOut.cond (a : ExprOut c atoms f) (b : ExprOut c atoms g) (d : ExprOut c atoms h) :
    ExprOut c atoms (fun x => Tape.condE (f x) (g x) (h x)) :=
  (a.both b.neg).neg.both (a.neg.both d.neg).neg

theorem const_ok (j : ∀ x, B x) (a : Print c (fun x => atoms x (j x))) (v : Bool) :
    ExprOut c atoms (fun x => Tape.constE (j x) v) := by
  have p : ExprOut c atoms (fun x => .atom (j x)) := a
  exact (p.both p.neg).neg.lit v

theorem table_ok (body : ∀ x, A → Expr (B x)) (a : ∀ v, ExprOut c atoms (fun x => body x v))
    (u : Cases A n) (idx : ∀ x, Fin n → B x)
    (symbol : ∀ j, Print c (fun x => atoms x (idx x j))) :
    ExprOut c atoms (fun x => Cases.emit (body x) u (idx x)) := by
  induction u with
  | last v => exact a v
  | more v rest ih =>
    have p : ExprOut c atoms (fun x => .atom (idx x 0)) := symbol 0
    exact p.cond (a v) (ih (fun x j => idx x j.succ) (fun j => symbol j.succ))

theorem ExprOut.accumulate (a : Num c r)
    (body : ∀ x, Nat → Expr (B x)) (unit : ∀ x, Expr (B x))
    (w : ∀ x, Nat → Expr (B x))
    (start : ∀ x, w x 0=unit x)
    (step : ∀ x j, w x (j+1)=.both (w x j) (body x j))
    (base : ExprOut c atoms unit)
    (each : ExprOut (child c r) (fun z => atoms z.1) (fun z => body z.1 z.2.val)) :
    ExprOut c atoms (fun x => w x (r x)) := by
  apply prefix_fold (BitSyntax.unary 2 []) (fun x j => key ((w x j).emit (atoms x)))
    (fun x j => key ((body x j).emit (atoms x))) a _ each
  · intro x j _
    rw [step]
    exact key_conj _ _
  · exact Can.eq base (fun x => by dsimp only;rw [start])

end Foundations.Machine.PrintLower
