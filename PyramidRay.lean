import PowerCone
import PyramidCopies

/-!
# A separated model with all binary codes on the outgoing edges

The high bit is the clock letter. The low p bits encode the remainder.
A low edge followed by zeros keeps the clock false for every later class.
-/
set_option autoImplicit false
namespace Foundations.Pyramid
open Recall Recall.BForm Blocks
open Spectrum (Ray R write before at_write after zero memory)
variable {p t j n : Nat}

abbrev Fork (p : Nat) := Ray (2^(p+1))

theorem branch_limit (p : Nat) : Branches (2^(p+1)) (R (2^(p+1))) := by
  intro t h
  refine ⟨fun x => ⟨x.val t,x.property.1 t⟩,fun x y e f d i l => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
  · exact congrArg Fin.val d
  exact (e i u).symm.trans (f i u)

theorem separated (p : Nat) (x y : Fork p) (q : ∀ t, R _ t x y) : x=y :=
  Subtype.eq (funext fun i => q (i+1) i (Nat.lt_succ_self _))

def draw (p : Nat) : Nat → Fork p → Nat
  | 0,_ => 0
  | t+1,x => x.val t

def values (p : Nat) : Val (Fork p) := fun j t x =>
  if j=p then 2^p≤draw p t x else ((draw p t x) % 2^p).testBit j=true

def stem (p : Nat) : Fork p := zero (Nat.pow_pos (by decide))

theorem show_value (p t : Nat) (x : Fork p) :
    LogCheck.Matches (values p) t x (draw p t x % 2^p) p :=
  fun j l => by simp [values,Nat.ne_of_lt l]

theorem same_draw (x y : Fork p) (u : R _ t x y) : draw p t x=draw p t y := by
  cases t with
  | zero => rfl
  | succ n => exact u n (Nat.lt_succ_self _)

theorem synced (p t : Nat) (x : Fork p) :
    dst (R _) (values p) (LogCheck.bits p) t x := by
  apply (LogCheck.sync ..).mpr
  intro i _ v y e
  simpa only [values,same_draw x y e] using v

theorem stem_zero (p t : Nat) : draw p t (stem p)=0 := by cases t <;> rfl

theorem stem_low (p t : Nat) : ¬values p p t (stem p) := by
  simpa [values,stem_zero] using (Nat.ne_of_gt (Nat.pow_pos (n:=p) (by decide : 0<2)))

theorem stem_tag (p t : Nat) : dst (R _) (values p) (LogCheck.tag 0 p) t (stem p) := by
  apply (LogCheck.tags ..).mpr
  simpa [stem_zero] using show_value p t (stem p)

theorem pick_low (x : Fork p) (a : ¬values p p t x) (q : j<2^p) :
    ∃ y, R _ t x y ∧ dst (R _) (values p) (LogCheck.tag j p) (t+1) y ∧
      ∀ u, t≤u → ∀ z, R _ u y z → ¬values p p u z := by
  have ok : j<2^(p+1) := by rw [Nat.pow_succ];omega
  let y := write x t j ok
  refine ⟨y,before x t _ ok,(LogCheck.tags ..).mpr ?_,?_⟩
  · simpa only [draw,y,at_write,Nat.mod_eq_of_lt q] using show_value p (t+1) y
  intro u d z e
  by_cases h : u=t
  · subst u
    have g := ((memory _).eqv _).trans (show R _ t x y from before x t _ ok) e
    simpa only [values,same_draw x z g] using a
  have k : draw p u z<2^p := by
    rw [←same_draw y z e]
    cases u with
    | zero => omega
    | succ u =>
      by_cases eq : u=t
      · subst u
        simpa only [draw,y,at_write] using q
      change (write x t j ok).val u<2^p
      rw [after _ _ _ _ (by omega)]
      exact Nat.pow_pos (by decide)
  simpa [values] using k

theorem pick_high (x : Fork p) (t : Nat) (q : j<2^p) :
    ∃ y, R _ t x y ∧ values p p (t+1) y ∧
      dst (R _) (values p) (LogCheck.tag j p) (t+1) y := by
  have ok : j+2^p<2^(p+1) := by rw [Nat.pow_succ];omega
  let y := write x t (j+2^p) ok
  refine ⟨y,before x t _ ok,?_,(LogCheck.tags ..).mpr ?_⟩
  · simp [values,draw,y,at_write];omega
  simpa only [draw,y,at_write,Nat.add_mod_right,Nat.mod_eq_of_lt q] using show_value p (t+1) y

end Foundations.Pyramid
