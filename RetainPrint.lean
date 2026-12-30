import FrontPoly
import RetainTemporal
import ThreeResult

set_option autoImplicit false
namespace Foundations.Machine.PrintLower
open TraceGame Recall Encoding OneLetter Poly

def raw (f : BForm) := Keys.key (embed (Fin 1) f)
def coded (f : BForm) := raw (enc (Three.rename f))
def key {n : Nat} (f : Finite n 1) := coded (Blocks.code (TurnOrder.Challenge.lift f))

def Print (c : Ctx) {k : c.X → Nat} (f : ∀ x : c.X, Finite (k x) 1) :=
  Can c (fun x => key (f x))

theorem raw_conj (f g : BForm) :
    raw (.conj f g) = BitSyntax.unary 2 [] ++ (raw f ++ raw g) := by
  rw [Retain.unary_concat,raw,raw,raw,Keys.key,Keys.key,Keys.key,Retain.write_concat]
  rfl

theorem key_neg {n : Nat} (f : Finite n 1) :
    key (.neg f) = BitSyntax.unary 1 [] ++ key f := rfl

theorem key_conj {n : Nat} (f g : Finite n 1) :
    key (.conj f g) = BitSyntax.unary 2 [] ++ (key f ++ key g) :=
  raw_conj (enc (Three.rename (Blocks.code (TurnOrder.Challenge.lift f))))
    (enc (Three.rename (Blocks.code (TurnOrder.Challenge.lift g))))

variable {c : Ctx} {k : c.X → Nat} {f g : ∀ x : c.X, Finite (k x) 1}

theorem Print.neg (h : Print c f) : Print c (fun x => .neg (f x)) :=
  Can.eq ((Can.lit c (BitSyntax.unary 1 [])).cat h) (fun _ => (key_neg _).symm)

theorem Print.conj (h : Print c f) (l : Print c g) : Print c (fun x => .conj (f x) (g x)) :=
  Can.eq ((Can.lit c (BitSyntax.unary 2 [])).cat (Can.cat h l)) (fun _ => (key_conj ..).symm)

theorem Print.up (n : c.X → Nat) (h : Print c f) : Print (child c n) (fun z => f z.1) :=
  Can.up n h

end Foundations.Machine.PrintLower
