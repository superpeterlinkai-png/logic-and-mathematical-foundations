import FrontProducts
import FrontGrand
import SourceAgents
import MachineRows
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Front
open Agency Tableau Sweep Bound
open Retain (add high promote large_limit colKey)
attribute [local instance] columnEnum Enum.eqDec
variable {m : Nat} {I : Type} [DecidableEq I]

def grandKey {f : Formula (Fin m)} (j : Grand f) := colKey j.val

theorem col_inj {f : Formula (Fin m)} (x y : Col f) : colKey x=colKey y ↔ x=y := by
  unfold colKey
  rw [Keys.key_eq]
  exact ⟨Subtype.eq,fun e => e ▸ rfl⟩

theorem grand_inj {f : Formula (Fin m)} (x y : Grand f) : grandKey x=grandKey y ↔ x=y := by
  unfold grandKey
  rw [col_inj]
  exact ⟨Subtype.eq,fun e => e ▸ rfl⟩

theorem num_inj (x y : Fin m) : SourceCols.number x=SourceCols.number y ↔ x=y := by
  constructor
  · intro h
    have z := congrArg List.length h
    simp only [SourceCols.number,bars_len] at z
    exact Fin.ext z
  · intro e;rw [e]

theorem grand_filter (f : Formula (Fin m)) :
    pack colKey ((Enum.vals (A:=Col f)).filter (fun j => decide (top j.val=some .grand))) =
      pack grandKey (Enum.vals (A:=Grand f)) := by
  suffices ∀ l : List (Col f), pack colKey (l.filter (fun j => decide (top j.val=some .grand))) =
      pack grandKey (Enum.select (fun j => top j.val=some .grand) l) from this _
  intro l;induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases e : top j.val=some .grand <;> simp [List.filter,Enum.select,e,pack,grandKey,ih]

def grandList (k : I) := bind (columns k) (Query.collect none (grand none))

theorem grandList_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (grandList k) d (pack (grandKey (f:=f)) Enum.vals) (Keys.limit f ^ 13) := by
  have h := large_limit f
  let N := Keys.limit f ^ 3
  have a : Keys.limit f ≤ N := pow_le h 3 (by decide)
  have e : 64 ≤ N := Nat.le_trans h a
  have t : Writes (columns k) d (Retain.columns f) (Keys.limit f ^ 10) := columns_run d k f w
  let g := add d (Retain.columns f)
  have b : Writes (Query.collect none (grand none)) g
      (pack (grandKey (f:=f)) Enum.vals) (N ^ 4) := by
    rw [← grand_filter]
    apply Query.collect_run (r:=2) e none colKey Enum.vals _ (Retain.columns_eq f)
      (Retain.column_size f)
    intro x
    have z := grand_run (add g (colKey x)) none x.val rfl
    have s := Retain.column_key_small x
    have y : 64*N ≤ N^2 := by simpa using high e 1
    exact Retain.Eval.more z (by change 4*(colKey x).length+100 ≤ N^2;omega)
  have v := lift_bound (T:=Keys.limit f) (s:=3) (r:=4) b
  have r := t.chain v h
  rw [show max 10 (3*4)+1=13 by decide] at r
  unfold grandList
  exact r

theorem vector_count (f : Formula (Fin m)) (n : Nat) (a : n ≤ width f) :
    2^n ≤ Keys.limit f := by
  have z := TotalCost.row_count f
  rw [Bound.rows] at z
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) a) (Nat.le_trans z (Keys.cap_limit f))

def columnVectors (k : I) := bind (columns k) (Masks.all none)
def agentVectors (k : I) := bind (SourceCols.agents k) (Masks.all none)
def grandVectors (k : I) := bind (grandList k) (Masks.all none)

theorem columnVectors_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (columnVectors k) d (pack Keys.vector (Enum.vals (A:=Col f → Bool)))
      (Keys.limit f ^ 170) := by
  have z : Writes (columns k) d (Retain.columns f) (Keys.limit f ^ 10) := columns_run d k f w
  rw [Retain.columns_eq] at z
  exact (vector_run (T:=Keys.limit f) (minimum (BitSyntax.packet f)).1 (by decide : 1 ≤ 10)
    colKey col_inj z (vector_count f _ (by unfold width;omega))).raise (large_limit f) (by decide)

theorem agentVectors_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (agentVectors k) d (pack Keys.vector (Enum.vals (A:=Fin (m+1) → Bool)))
      (Keys.limit f ^ 170) := by
  have z := SourceCols.agents_run d k f w
  exact (vector_run (T:=Keys.limit f) (minimum (BitSyntax.packet f)).1 (by decide : 1 ≤ 10)
    (SourceCols.number (m:=m+1)) num_inj z
    (vector_count f _ (by unfold width;omega))).raise (large_limit f) (by decide)

theorem grandVectors_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (grandVectors k) d (pack Keys.vector (Enum.vals (A:=Grand f → Bool)))
      (Keys.limit f ^ 170) := by
  exact vector_run (T:=Keys.limit f) (minimum (BitSyntax.packet f)).1 (by decide : 1 ≤ 13)
    grandKey grand_inj (grandList_run d k f w) (vector_count f _ (by unfold width;omega))

def cores (k : I) := pair (columnVectors k) (agentVectors (some k))
def masks (k : I) := pair (grandVectors k) (grandVectors (some k))
def rows (k : I) := pair (cores k) (masks (some k))

theorem cores_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (cores k) d (pack (pairKey Keys.vector Keys.vector) (Enum.vals (A:=Core f)))
      (Keys.limit f ^ 517) :=
  by
    let g := add d (pack Keys.vector (Enum.vals (A:=Col f → Bool)))
    have r := pair_run (large_limit f) Keys.vector Keys.vector (columnVectors_run d k f w)
      (agentVectors_run g (some k) f w)
    rw [show 3*170+7=517 by decide] at r
    unfold cores
    exact r

theorem masks_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (masks k) d (pack (pairKey Keys.vector Keys.vector) (Enum.vals (A:=Mask f × Mask f)))
      (Keys.limit f ^ 517) :=
  by
    let g := add d (pack Keys.vector (Enum.vals (A:=Grand f → Bool)))
    have r := pair_run (large_limit f) Keys.vector Keys.vector (grandVectors_run d k f w)
      (grandVectors_run g (some k) f w)
    rw [show 3*170+7=517 by decide] at r
    unfold masks
    exact r

theorem rows_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (rows k) d (pack Keys.row (Enum.vals (A:=Row f))) (Keys.limit f ^ 1558) := by
  have eq : (Keys.row (f:=f)) =
      pairKey (pairKey Keys.vector Keys.vector) (pairKey Keys.vector Keys.vector) := by
    funext x
    simp only [Keys.row,pairKey,List.append_assoc]
  rw [eq]
  let g := add d (pack (pairKey Keys.vector Keys.vector) (Enum.vals (A:=Core f)))
  have r := pair_run (large_limit f) _ _ (cores_run d k f w) (masks_run g (some k) f w)
  rw [show 3*517+7=1558 by decide] at r
  unfold rows
  exact r

theorem rows_small (f : Formula (Fin m)) :
    (pack Keys.row (Enum.vals (A:=Row f))).length ≤ Keys.limit f ^ 4 :=
  Nat.le_trans (Rows.source_size f) (Nat.pow_le_pow_left (Keys.cap_limit f) 4)

theorem tables_run (d : Data I) (i : I) (f : Formula (Fin m))
    (e : d i=pack Keys.row (Enum.vals (A:=Row f))) :
    Writes (Masks.all i) d (pack Keys.vector (Enum.vals (A:=Table f))) (Keys.limit f ^ 52) := by
  have c := Preparation.table_count f
  rw [Bound.tables] at c
  have h := large_limit f
  have u : 2^size (Row f) ≤ Keys.limit f^4 :=
    Nat.le_trans c (Nat.le_trans (Keys.cap_limit f) (pow_le h 4 (by decide)))
  have z : (d i).length ≤ Keys.limit f ^ 4 := by rw [e];exact rows_small f
  exact lift_bound (T:=Keys.limit f) (s:=4) (r:=13)
    (Masks.vectors d i Keys.row Keys.row_eq e
      (pow_big (minimum (BitSyntax.packet f)).1 4 (by decide)) z u)

end Foundations.Machine.Front

