import PrintSyntax
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

open Fixed

def un (n r : Nat) := @Finite.play (r+(n+1)) 1

theorem cell_ok (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) (w : c.X → Word) :
    Print c (fun x => Arena.unary (m:=1) (F.arena (r x) (w x)).cell) := by
  apply table_ok (atoms:=fun x => un n (r x)) (fun x => checkCell n (r x)) _
    F.cells (fun x => slot (r x))
  · exact slot_ok a
  · intro u
    have y : ExprOut c (fun x => un n (r x))
        (fun x => Tape.addr (address n (r x)) 0 (r x)) := address_ok n a (.const c 0) p
    have z : ExprOut c (fun x => un n (r x))
        (fun x => Tape.ones (address n (r x)) (r x)) := ones_ok n a p
    exact (y.lit u.1).both ((z.lit u.2.1).both
      (const_ok (fun x => fallback n (r x)) (fallback_ok n a) u.2.2))

theorem target_ok (F : Fixed n) (a : Num c r) (w : c.X → Word) :
    Print c (fun x => Arena.unary (m:=1) (F.arena (r x) (w x)).target) := by
  apply table_ok (atoms:=fun x => un n (r x))
    (fun x => Tape.constE (fallback n (r x))) _ F.target (fun x => slot (r x))
  · exact slot_ok a
  · intro b;exact const_ok _ (fallback_ok n a) b

def lateral (n r : Nat) : Bits n r ⊕ Bits n r → Finite (r+(n+1)) 1 :=
  Arena.join play (fun j => next (play j))

theorem across_ok (F : Fixed n) (a : Num c r) (w : c.X → Word) :
    Print c (fun x => (F.arena (r x) (w x)).side) := by
  refine table_ok (atoms:=fun x => lateral n (r x))
    (fun x u => Cases.emit (Tape.constE (.inl (fallback n (r x)))) u
      (fun i => .inr (slot (r x) i))) ?_ F.across (fun x i => .inl (slot (r x) i))
    (fun j => slot_ok a j)
  intro u
  refine table_ok (atoms:=fun x => lateral n (r x))
    (fun x => Tape.constE (.inl (fallback n (r x)))) ?_ u
    (fun x i => .inr (slot (r x) i)) (fun j => Print.next (width_ok n a) (slot_ok a j))
  intro t
  exact const_ok (atoms:=fun x => lateral n (r x)) (fun x => .inl (fallback n (r x))) (fallback_ok n a) t

def cross (n r : Nat) : Bits n r ⊕ Bits n r ⊕ Fin 1 → Finite (r+(n+1)) 1 :=
  Arena.join play (Arena.join (fun j => Syntax.atEnd (address n r 0) (play j))
    (Arena.response (address n r) r))

theorem update_ok (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) (w : c.X → Word) :
    Print c (fun x => (F.arena (r x) (w x)).transfer (address n (r x)) (r x)) := by
  refine table_ok (atoms:=fun x => cross n (r x))
    (fun x u => Cases.emit (checkStep n (r x)) u
      (fun i => .inr (.inl (slot (r x) i)))) ?_ F.update (fun x i => .inl (slot (r x) i))
    (fun j => slot_ok a j)
  intro u
  refine table_ok (atoms:=fun x => cross n (r x))
    (fun x => checkStep n (r x)) ?_ u (fun x i => .inr (.inl (slot (r x) i)))
    (fun j => Print.atEnd (width_ok n a) (zero_ok n p) (slot_ok a j))
  intro t
  have y : ExprOut c (fun x => cross n (r x)) (fun _ => .atom (.inr (.inr 0))) :=
    response_ok n a p
  exact y.cond (const_ok (atoms:=fun x => cross n (r x)) (fun x => .inl (fallback n (r x))) (fallback_ok n a) t.1)
    (const_ok (atoms:=fun x => cross n (r x)) (fun x => .inl (fallback n (r x))) (fallback_ok n a) t.2)

end Foundations.Machine.PrintLower
