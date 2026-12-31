import PrintAddress
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

variable {f g : ∀ x, Finite (k x) 1} {j : ∀ x, Fin (k x)}

theorem Print.truth (u : Print c (fun x => .play (j x))) :
    Print c (fun x => Syntax.truth (j x)) := (u.conj u.neg).neg

theorem Print.imp (u : Print c f) (v : Print c g) :
    Print c (fun x => Syntax.imp (f x) (g x)) := (u.conj v.neg).neg

theorem Print.eqv (u : Print c f) (v : Print c g) :
    Print c (fun x => Syntax.eqv (f x) (g x)) := (u.imp v).conj (v.imp u)

theorem Print.event (u : Print c (fun x => .play (j x))) (v : Print c f) :
    Print c (fun x => Syntax.event (j x) (f x)) := u.truth.untilF v

theorem Print.always (u : Print c (fun x => .play (j x))) (v : Print c f) :
    Print c (fun x => Syntax.always (j x) (f x)) := (u.event v.neg).neg

theorem Print.last (a : Num c k) (u : Print c (fun x => .play (j x))) :
    Print c (fun x => Syntax.final (j x)) := (Print.next a u.truth).neg

theorem Print.atEnd (a : Num c k) (u : Print c (fun x => .play (j x))) (v : Print c f) :
    Print c (fun x => Syntax.atEnd (j x) (f x)) := u.event ((Print.last a u).conj v)

theorem Print.all (j : ∀ x, Fin (k x)) (w : ∀ x, Nat → Finite (k x) 1)
    (a : Num c r) (z : Print c (fun x => .play (j x)))
    (b : Print (child c r) (fun y => w y.1 y.2.val)) :
    Print c (fun x => Syntax.all (j x) (w x) (r x)) :=
  prefix_fold (BitSyntax.unary 2 []) (fun x n => key (Syntax.all (j x) (w x) n))
    (fun x i => key (w x i)) a z.truth b (fun _ _ _ => key_conj _ _)

theorem carry_ok (n : Nat) (b : Num c i) (p : ∀ x,0<r x) (l : ∀ x,i x≤r x) :
    Print c (fun x => Address.carryAt (m:=1) (Fixed.address n (r x)) (i x)) :=
  Print.all (fun x => Fixed.address n (r x) 0) (fun x j => .play (Fixed.address n (r x) j))
    b (zero_ok n p) (position_ok n b l)

theorem step_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print (child c r) (fun z => Address.step (m:=1) (Fixed.address n (r z.1)) z.2.val) := by
  have y := position_ok n a (fun _ => Nat.le_refl _)
  have d := carry_ok (c:=child c r) (r:=fun z => r z.1) n a.index (fun z => p z.1)
    (fun z => Nat.le_of_lt z.2.isLt)
  exact (Print.next ((width_ok n a).up r) y).eqv (y.eqv d).neg

theorem counter_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print c (fun x => Address.counter (m:=1) (Fixed.address n (r x)) (r x)) := by
  let t := fun x => Fixed.address n (r x)
  have z := zero_ok n p
  exact (Print.all (fun x => t x 0) (fun x i => .neg (.play (t x i))) a z
    (position_ok n a (fun _ => Nat.le_refl _)).neg).conj
    (z.always ((Print.next (width_ok n a) z.truth).imp
      (Print.all (fun x => t x 0) (fun x => Address.step (t x)) a z (step_ok n a p))))

theorem same_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print c (fun x => Address.same (m:=1) (Fixed.address n (r x)) (r x)) := by
  let t := fun x => Fixed.address n (r x)
  have z := zero_ok n p
  have y := position_ok n a (fun _ => Nat.le_refl _)
  exact Print.all (fun x => t x 0) (fun x i =>
    Syntax.eqv (play (t x i)) (Syntax.atEnd (t x 0) (play (t x i)))) a z
    (y.eqv (Print.atEnd ((width_ok n a).up r) (z.up r) y))

theorem previous_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print c (fun x => Address.previous (m:=1) (Fixed.address n (r x)) (r x)) := by
  have u := same_ok n a p
  have b := width_ok n a
  exact u.conj (Print.next b (u.neg.untilF (Print.last b (zero_ok n p))))

theorem response_ok (n : Nat) (a : Num c r) (p : ∀ x,0<r x) :
    Print c (fun x => Arena.response (Fixed.address n (r x)) (r x) (0 : Fin 1)) := by
  have u := carry_ok n a p (fun _ => Nat.le_refl _)
  exact u.neg.untilF (u.conj (Print.reply (width_ok n a)))

end Foundations.Machine.PrintLower
