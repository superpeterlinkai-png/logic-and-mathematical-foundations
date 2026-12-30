import SourceColsCommands
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Tableau Agency Sweep Front
variable {I : Type} {m : Nat}

theorem packed_length (f : Formula (Fin m)) (xs : List (Formula (Fin m)))
    (h : ∀ x, x ∈ xs → x ∈ parts f) :
    (pack Keys.key xs).length ≤ xs.length * (2*(Keys.key f).length + 1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have a := Keys.part_size _ _ (h x (.head _))
    have b := ih (fun p z => h p (.tail _ z))
    rw [pack,List.length_append,Fetch.width,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem budget (f : Formula (Fin m)) :
    44*(pack Keys.key (parts f)).length + 6*(parts f).length +
      6*(BitSyntax.packet f).length + 21 ≤ Keys.limit f ^ 10 := by
  let n := Keys.limit f
  have lo : 2 ≤ n := Nat.le_trans (TotalCost.large f) (Keys.cap_limit f)
  have a : (BitSyntax.packet f).length ≤ n := Keys.packet_limit f
  have b : (Keys.key f).length ≤ n := by
    apply Nat.le_trans _ a
    rw [BitSyntax.packet,BitSyntax.unary_length,Keys.key]
    omega
  have c : (parts f).length ≤ n := by
    apply Nat.le_trans _ b
    have u := (BitSyntax.bytes f [] (Nat.le_refl _)).1
    rw [List.length_nil,Nat.add_zero] at u
    exact u
  have l : (pack Keys.key (parts f)).length ≤ n*(2*n+1) :=
    Nat.le_trans (packed_length f (parts f) (fun _ e => e)) (Nat.mul_le_mul c (by omega))
  have r : n*(2*n+1) ≤ n*(3*n) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_left_comm n 3,← Nat.pow_two] at r
  have s : n ≤ n^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have w : 256*n^2 ≤ n^10 := by
    rw [show 10=8+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 8)
  exact Nat.le_trans (by omega) w

variable [DecidableEq I]

theorem stitBits_run (d : Data I) (k : I) (f : Formula (Fin m))
    (h : d k = pack Keys.key (parts f)) :
    Writes (stitBits k) d ((parts f).map isStit) (Keys.limit f ^ 10) := by
  apply Writes.weaken (flags_raw d k f h)
  rw [h]
  exact Nat.le_trans (by omega) (budget f)

theorem rowMarks_run (d : Data I) (k j : I) (f : Formula (Fin m))
    (h : d k = pack Keys.key (parts f)) (p : d j = BitSyntax.packet f) :
    Writes (rowMarks k j) d (marks (Bound.width f)) (Keys.limit f ^ 10) := by
  apply Writes.weaken (width_raw d k j f h p)
  rw [h,p]
  exact budget f

end Foundations.Machine.SourceCols
