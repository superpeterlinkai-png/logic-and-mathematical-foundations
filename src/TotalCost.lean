import SearchCost
import LocalCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TotalCost
open Agency Tableau Bound LocalCost Meter SearchCost

variable {I : Type} [DecidableEq I] [Enum I]
attribute [local instance] columnEnum Enum.eqDec

def machine (d : Holders I) (f : Formula I) (xs : List (Point d f)) :
    Graph (Point d f) (Col f) :=
  ⟨xs,Enum.vals,eqCheck,sameCheck,edgeCheck xs,passCheck,bitCheck⟩

theorem represents (d : Holders I) (f : Formula I) :
    (machine d f (points d f)).Represents (cells d f) (edge d f) pass
      (fun x => readBit x.val.2 f) :=
  ⟨points_cover,Enum.all,eqCheck_iff,sameCheck_iff,edgeCheck_iff _ points_cover,
    passCheck_iff,bitCheck_iff⟩

def program (d : Holders I) (f : Formula I) :=
  seq (pointList d f) fun xs => (machine d f xs).run

theorem correct (d : Holders I) (f : Formula I) : (program d f).1=true ↔ Sat f := by
  change (machine d f (pointList d f).1).run.1=true ↔ Sat f
  rw [pointList_eq,Graph.run_iff (represents d f)]
  change Accept d f (rounds d f) ↔ _
  rw [← run_iff]
  exact ⟨sound,complete d⟩

def tower (x : Nat) := 2 ^ (2 ^ x)
def span (f : Formula I) := 3 * (parts f).length + size I
def cap (f : Formula I) := tower (2 * span f + 1)

theorem mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem large (f : Formula I) : 2 ≤ cap f := by
  have lo : 2 ≤ tower 0 := by decide
  exact Nat.le_trans lo (mono (Nat.zero_le _))

theorem span_cap (f : Formula I) : span f ≤ cap f :=
  Nat.le_trans (two_pow _) (Nat.le_trans (two_pow _) (mono (by omega : span f ≤ 2*span f+1)))

theorem agents (f : Formula I) : size I ≤ cap f :=
  Nat.le_trans (by unfold span;omega) (span_cap f)

theorem cols (f : Formula I) : size (Col f) ≤ cap f :=
  Nat.le_trans (columns f) (Nat.le_trans (by unfold span;omega) (span_cap f))

theorem row_count (f : Formula I) : size (Row f) ≤ cap f :=
  Nat.le_trans (row_bound f) (Nat.le_trans (two_pow (2^span f))
    (mono (by omega : span f ≤ 2*span f+1)))

theorem table_pairs (f : Formula I) : 2 ^ size (Row f) * size (Row f) ≤ cap f := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (two_pow _))
  rw [← Nat.pow_add]
  refine Nat.le_trans ?_ (mono (by omega : span f + 1 ≤ 2*span f + 1))
  unfold tower
  rw [Nat.pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have r : size (Row f) ≤ 2 ^ span f := row_bound f
  omega

theorem profile_count (f : Formula I) : size (I → Row f) ≤ cap f := by
  rw [profiles]
  have w : width f ≤ span f := by
    have e := columns f
    have t := grand f
    unfold width span
    omega
  have a : size I ≤ span f := by unfold span;omega
  unfold cap tower
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans w (two_pow _)) (Nat.le_trans a (two_pow _)))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem budget (d : Holders I) (f : Formula I) :
    (machine d f (points d f)).Budget (cap f) := by
  have h := large f
  have hm := agents f
  have hc := cols f
  have hr := row_count f
  have hl : (points d f).length ≤ cap f := Nat.le_trans (vertices d f) (table_pairs f)
  have hp : 1 ≤ cap f ^ 16 := Nat.pow_pos (by omega)
  refine ⟨h,hl,hc,?_,?_,?_,?_,?_⟩
  · exact fun x y => Nat.le_trans (eqCheck_pow x y h hm hc hr)
      (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 16))
  · exact fun x y => Nat.le_trans (sameCheck_pow x y h hr)
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 16))
  · exact fun x y => edgeCheck_pow _ x y h hm hc hr hl
  · exact fun j x => Nat.le_trans (passCheck_le j x) hp
  · exact fun x => Nat.le_trans (bitCheck_le x) hp

theorem polynomial (d : Holders I) (f : Formula I) : Fits (cap f) 62 (program d f) := by
  have h := large f
  have bound : Fits (cap f) 20 (pointList d f) :=
    pointList_pow d f h (agents f) (cols f) (row_count f) (profile_count f) (table_pairs f)
  unfold program
  apply seq_le h (widen h (by decide : 20 ≤ 60) bound)
  rw [pointList_eq]
  exact Graph.run_bound (budget d f)

theorem absorb {k j : Nat} (a : Nat) (h : k ≤ 2^j) : tower a ^ k ≤ tower (a + j) := by
  unfold tower
  rw [← Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem double (d : Holders I) (f : Formula I) :
    (program d f).2 ≤ tower (2*span f + 7) :=
  Nat.le_trans (polynomial d f) (absorb _ (by decide : 62 ≤ 2^6))

theorem input (d : Holders I) (f : Formula I) {n : Nat}
    (h : (parts f).length + size I ≤ n) :
    ((program d f).1=true ↔ Sat f) ∧ (program d f).2 ≤ tower (6*n+7) :=
  ⟨correct d f,Nat.le_trans (double d f) (mono (by unfold span;omega))⟩

end Foundations.TotalCost
