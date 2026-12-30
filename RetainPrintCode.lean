import RetainPrint
import FrontPolyLoop

set_option autoImplicit false
namespace Foundations.Machine.PrintLower
open TraceGame Recall Encoding OneLetter Poly Blocks

def Raw (c : Ctx) (p : c.X → BForm) := Can c (fun x => raw (p x))
def Coded (c : Ctx) (p : c.X → BForm) := Can c (fun x => coded (p x))
def Emit (c : Ctx) {k : c.X → Nat} (f : ∀ x : c.X, Finite (k x) 2) :=
  Coded c (fun x => Blocks.code (f x))

variable {c : Ctx} {k : c.X → Nat} {p q : c.X → BForm}

theorem Raw.lit (c : Ctx) (p : BForm) : Raw c (fun _ => p) := Can.lit c (raw p)

theorem Raw.neg (a : Raw c p) : Raw c (fun x => .neg (p x)) :=
  (Can.lit c (BitSyntax.unary 1 [])).cat a

theorem Raw.conj (a : Raw c p) (b : Raw c q) : Raw c (fun x => .conj (p x) (q x)) :=
  Can.eq ((Can.lit c (BitSyntax.unary 2 [])).cat (Can.cat a b)) (fun _ => (raw_conj ..).symm)

theorem Raw.untilF (a : Raw c p) (b : Raw c q) : Raw c (fun x => .untilF (p x) (q x)) :=
  Can.eq ((Can.lit c (BitSyntax.unary 5 [])).cat (Can.cat a b)) (fun x =>
    Retain.key_until (embed (Fin 1) (p x)) (embed (Fin 1) (q x)))

theorem Raw.box (a : Raw c p) : Raw c (fun x => .box (p x)) :=
  (Can.lit c (BitSyntax.unary 3 (BitSyntax.put 0 []))).cat a

theorem Raw.implies (a : Raw c p) (b : Raw c q) : Raw c (fun x => Blocks.implies (p x) (q x)) :=
  (a.conj b.neg).neg

theorem Coded.lit (c : Ctx) (p : BForm) : Coded c (fun _ => p) := Can.lit c (coded p)

theorem Coded.raw (a : Coded c p) : Raw c (fun x => enc (Three.rename (p x))) := a

theorem Coded.neg (a : Coded c p) : Coded c (fun x => .neg (p x)) := a.raw.neg

theorem Coded.conj (a : Coded c p) (b : Coded c q) : Coded c (fun x => .conj (p x) (q x)) :=
  a.raw.conj b.raw

theorem Coded.implies (a : Coded c p) (b : Coded c q) :
    Coded c (fun x => Blocks.implies (p x) (q x)) := (a.conj b.neg).neg

theorem Coded.untilF (a : Coded c p) (b : Coded c q) :
    Coded c (fun x => .untilF (p x) (q x)) :=
  ((Raw.lit c tick).conj a.raw).untilF ((Raw.lit c tick).implies b.raw)

theorem coded_adv (n : Nat) (p : BForm) :
    coded (adv n p) = copies n (copies 12 (BitSyntax.unary 4 [])) ++ coded p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.append_assoc,← ih]
    rfl

theorem Coded.adv (a : Coded c p) (n : Num c k) : Coded c (fun x => Blocks.adv (k x) (p x)) :=
  Can.eq (((Can.lit c (copies 12 (BitSyntax.unary 4 []))).repeat n).cat a)
    (fun x => (coded_adv (k x) (p x)).symm)

variable {u v : ∀ x : c.X, Finite (k x) 2}

theorem Emit.coded (a : Emit c u) : Coded c (fun x => code (u x)) := a

theorem Emit.reply (j : Fin 2) (n : Num c k) : @Emit c k (fun _ => .reply j) :=
  (Coded.lit c (.atom (j.val+2))).adv n

theorem Emit.neg (a : Emit c u) : Emit c (fun x => .neg (u x)) := a.coded.neg

theorem Emit.conj (a : Emit c u) (b : Emit c v) : Emit c (fun x => .conj (u x) (v x)) :=
  a.coded.conj b.coded

theorem Emit.next (n : Num c k) (a : Emit c u) : Emit c (fun x => .next (u x)) :=
  ((Coded.lit c (.neg stop)).conj a.coded).adv (n.add (.const c 1))

theorem Emit.untilF (a : Emit c u) (b : Emit c v) :
    Emit c (fun x => .untilF (u x) (v x)) :=
  let s := Coded.lit c (.neg stop)
  let t := Coded.lit c (.atom 1)
  (s.conj (t.conj b.coded)).untilF (s.conj (t.implies a.coded))

variable {f g : ∀ x : c.X, Finite (k x) 1}

theorem Print.emit (a : Print c f) : Emit c (fun x => TurnOrder.Challenge.lift (f x)) := a

theorem Print.play (j : ∀ x : c.X, Fin (k x)) (a : Num c (fun x => (j x).val)) :
    Print c (fun x => .play (j x)) := (Coded.lit c (.atom 0)).adv (a.add (.const c 1))

theorem Print.reply (a : Num c k) : @Print c k (fun _ => .reply 0) := Emit.reply 1 a

theorem Print.next (a : Num c k) (h : Print c f) :
    Print c (fun x => .next (f x)) := h.emit.next a

theorem Print.untilF (h : Print c f) (l : Print c g) :
    Print c (fun x => .untilF (f x) (g x)) := h.emit.untilF l

end Foundations.Machine.PrintLower
