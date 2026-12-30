import BridgeGates
import Lasso
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso Breakpoint
attribute [local instance] Tableau.Enum.eqDec
variable {f : BForm} {I : Type}

/-- The finite local scans are paid even if an exit is never used. -/
def base (f : BForm) := 9 * frame (W f)
def reserve (f : BForm) := base f + bill (W f)
def budget (f : BForm) := reserve f + bill (W f)

def suffix (v : Mask f) (x : Row f) : Peak :=
  (tests (fun _ _ => false) (fun u q => (first v x u q).out)).run f (base f)

theorem suffix_correct (v : Mask f) (x : Row f) :
    (suffix v x).1=true ↔ Exit (holds v) x := by
  rw [suffix,Tests.correct]
  exact goal (fun _ _ => by simp) (first_iff v x)

theorem suffix_peak (v : Mask f) (x : Row f) : (suffix v x).2 ≤ reserve f :=
  Tests.peak _ _ _

/-- Check all external callbacks of Tests, including the recursive one. -/
theorem callbacks (v u : Mask f) (x q : Row f) :
    (valid v).trace.2 ≤ base f ∧ (move x q).trace.2 ≤ base f ∧
    (first v x u q).trace.2 ≤ base f ∧ (suffix v x).2 ≤ reserve f := by
  have a := (valid v).bound
  have b := (move x q).bound
  have c := (first v x u q).bound
  exact ⟨by unfold base;omega,by unfold base;omega,by unfold base;omega,suffix_peak v x⟩

def solve (f : BForm) : Peak :=
  (tests (f:=f) (fun v x => (suffix v x).1) (fun _ q => label q f)).run f (reserve f)

theorem solve_iff (f : BForm) : (solve f).1=true ↔ Accept f := by
  rw [solve,Tests.correct]
  exact goal suffix_correct (fun _ x => label_iff x f)

theorem solve_sound [DecidableEq I] [Tableau.Enum I] (i : I) (a : (solve f).1=true) :
    Tableau.Sat (embed I f) := sufficient i ((solve_iff f).mp a)

theorem solve_signed [DecidableEq I] [Tableau.Enum I] (i : I)
    (e : ∃ b, Polarity.inside b true f) :
    (solve f).1=true ↔ Tableau.Sat (embed I f) := (solve_iff f).trans (signed i e).symm

theorem solve_peak (f : BForm) : (solve f).2 ≤ budget f := Tests.peak _ _ _

theorem width_bound (f : BForm) : W f ≤ 2^(2*nodes f+2) := by
  have c : (Tableau.Enum.vals (A:=Col f)).length ≤ nodes f := by
    rw [← Layers.size]
    exact Tableau.Enum.select_length (fun a => a ∈ parts f) (parts f)
  have r : (Tableau.Enum.vals (A:=Row f)).length ≤ 2^nodes f := by
    rw [row_count]
    exact Nat.pow_le_pow_right (by decide) c
  have d := Nat.mul_le_mul (Nat.mul_le_mul_left 2 r) (exp (nodes f))
  have t : (Tableau.Enum.vals (A:=Row f)).length ≤ 2^nodes f*2^nodes f :=
    Nat.le_trans r (by rw [← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mul_assoc,Nat.mul_assoc] at d
  unfold W width
  rw [Nat.mul_assoc]
  rw [show 2*nodes f+2=nodes f+nodes f+2 by omega,Nat.pow_add,Nat.pow_add]
  omega

theorem bill_bound (w n : Nat) (e : w ≤ 2^n) :
    9*frame w+bill w+bill w ≤ 2^(n+n+11) := by
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show n≤n+n by omega)
  have u : 1 ≤ 2^(n+n) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (exp _)
  have g := Nat.le_trans e t
  have s : w*w ≤ 2^(n+n) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul e e
  unfold bill frame
  rw [Nat.pow_add _ (n+n) 11]
  simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
  rw [Nat.mul_comm w 6, Nat.mul_assoc 6 w w]
  omega

theorem exponential (f : BForm) : (solve f).2 ≤ 2^(4*nodes f+15) := by
  have h := bill_bound _ _ (width_bound f)
  rw [show 4*nodes f+15=2*nodes f+2+(2*nodes f+2)+11 by omega]
  exact Nat.le_trans (solve_peak f) h

theorem two_result [DecidableEq I] [Tableau.Enum I] (i : I)
    (e : (BinaryTree.scopes f).length ≤ 2) :
    ((solve f).1=true ↔ Tableau.Sat (embed I f)) ∧ (solve f).2 ≤ 2^(4*nodes f+15) :=
  ⟨solve_signed i (Polarity.unique_sign e true),exponential f⟩

end Foundations.Bridge
