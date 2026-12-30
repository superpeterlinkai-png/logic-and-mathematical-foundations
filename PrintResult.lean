import PrintArena
import SourceInitial
import RetainPrintBits
import FrontPolyMachine
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

theorem fmt (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) {w : c.X → Word} (u : Can c w) :
    Print c (fun x => (F.arena (r x) (w x)).format (Fixed.address n (r x)) (r x)) := by
  have z := zero_ok n p
  have b := carry_ok n a p (fun _ => Nat.le_refl _)
  have i := TapeWord.print F a p u
  have first := i.untilF (b.conj i)
  have prev := Print.next (width_ok n a) z.truth
  have law := z.always ((cell_ok F a p w).conj (b.neg.imp (prev.conj (across_ok F a w))))
  exact first.conj (law.conj (z.event (target_ok F a w)))

theorem audit_ok (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) (w : c.X → Word) :
    Print c (fun x => Address.audit (Fixed.address n (r x)) (r x)
      ((F.arena (r x) (w x)).transfer (Fixed.address n (r x)) (r x))) :=
  (zero_ok n p).always ((previous_ok n a p).imp (update_ok F a p w))

theorem fixed (F : Fixed n) (a : Num c r) (p : ∀ x,0<r x) {w : c.X → Word} (u : Can c w) :
    Can c (fun x => Three.bits (F.input (r x) (w x))) := by
  have z := test_emit (width_ok n a) ((counter_ok n a p).conj (fmt F a p u)) (audit_ok F a p w)
  exact output_bits (fun x => F.input (r x) (w x)) (width_ok n a) z

theorem width (a : Arithmetic) : Num input (fun x => a.width x) := by
  have u := Num.length Can.source
  refine ((u.arithmetic a).add u |>.add (.const input 2)).eq ?_
  intro x
  exact (Arithmetic.width_eq a x).symm

theorem printable (G : Generator) : Can input (fun x => (G.generate x).1) := by
  have e : ∀ x, 0<G.exponent.width x := by
    intro x;unfold Arithmetic.width;omega
  exact (fixed G.tables (width G.exponent) e Can.source).eq
    (fun x => (G.emitted x).1.symm)

theorem real_time (G : Generator) : Computes (fun x => (G.generate x).1) :=
  (printable G).machine

end Foundations.Machine.PrintLower
