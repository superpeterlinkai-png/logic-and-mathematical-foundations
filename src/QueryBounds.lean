import QueryGood
import FrontColumns
import SourceBudget
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

theorem program_power (b : Fields I) : (good b).power = 53 := rfl

theorem rows_fit (T : Table f) :
    (Sweep.pack Keys.row (Enum.vals.filter T)).length ≤ Keys.limit f ^ 3 := by
  have h := large_limit f
  have n := Nat.le_trans (TotalCost.row_count f) (Keys.cap_limit f)
  have w : Bound.width f ≤ Keys.limit f := by
    rw [Bound.rows] at n
    exact Nat.le_trans (Bound.two_pow _) n
  have shrink (xs : List (Row f)) : (xs.filter T).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.filter]
      split
      · exact Nat.succ_le_succ ih
      · exact ih.step
  have y := high h 1
  rw [Nat.pow_one] at y
  exact Nat.le_trans (Sweep.packed_size Keys.row _ (fun x => Nat.le_of_eq (Keys.row_length x)))
    (LocalCost.feed (k:=1+1) (Nat.le_trans (shrink _) n) (by omega))

theorem use_one {p : Retain.Test I} {q : Retain.Test (Option I)} {w : Word} {v : Bool}
    {r s : Nat} (g : Front.Writes p d w (N^r)) (u : Fast N s q (add d w) v) (h : 64 ≤ N) :
    Fast N (max r s + 1) (Front.bind p q) d v :=
  SourceMasks.Out.store g u h

def limit (f : Formula (Fin m)) := Keys.limit f ^ 100

theorem room (f : Formula (Fin m)) : 64 ≤ limit f := by
  have h := large_limit f
  have u := promote h (show 1 ≤ 100 by decide)
  rw [Nat.pow_one] at u
  exact Nat.le_trans h u

attribute [local instance] goodDec
theorem assembled (b : Fields I) (a : Holders (Fin m)) (T : Table f) (d : Data I)
    (rows : d b.rows=Sweep.pack Keys.row (Enum.vals.filter T))
    (cols : d b.cols=columns f)
    (act : d b.act=Sweep.pack (actMask f a) (BitSyntax.agentsList m))
    (ideal : d b.ideal=Sweep.pack (idealMask f) (BitSyntax.agentsList m))
    (st : d b.st=Sweep.pack (fun i => Masks.tag (.stit i)) (BitSyntax.agentsList m))
    (ot : d b.ot=Sweep.pack (fun i => Masks.tag (.ought i)) (BitSyntax.agentsList m))
    (ac : d b.actionPair=Sweep.pack (decorated (actMask f a) Mode.stit) (BitSyntax.agentsList m))
    (ic : d b.idealPair=Sweep.pack (decorated (idealMask f) Mode.ought) (BitSyntax.agentsList m))
    (l₁ : (d b.act).length≤limit f) (l₂ : (d b.ideal).length≤limit f)
    (l₃ : (d b.st).length≤limit f) (l₄ : (d b.ot).length≤limit f)
    (l₅ : (d b.actionPair).length≤limit f) (l₆ : (d b.idealPair).length≤limit f) :
    Fast (Keys.limit f) 5300 (good b).prog d (decide (Good a T)) := by
  have h := promote (large_limit f) (by decide : 3≤100)
  have l₇ : (d b.rows).length ≤ limit f := by rw [rows];exact Nat.le_trans (rows_fit T) h
  have l₈ : (d b.cols).length ≤ limit f := by rw [cols];exact Nat.le_trans (column_size f) h
  have z := good_run b a T d (limit f) (room f) rows cols act ideal st ot ac ic (by
    intro i e
    simp only [Fields.list,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  unfold Fast limit at z
  rw [program_power,← Nat.pow_mul] at z
  exact z

end Foundations.Machine.Query
