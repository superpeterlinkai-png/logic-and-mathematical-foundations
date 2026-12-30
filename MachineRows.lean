import MachineWiring
import MachineStable
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Rows
open Agency Tableau Tableau.LocalCost Tableau.LocalCost.Storage Tableau.Bound TotalCost
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} [DecidableEq I] [Enum I] {f : Formula I}

/-- One fixed fourteen-tape program. All lookups use the same table and
    the same workspace. Each row key is copied out of the input stream. -/
def program := Sweep.sieve Sweep.lookup

def test (t : PackedTable f) (x : Row f) : Meter.Bit := (unpack t x,1)
def selected (t : PackedTable f) := Meter.keep (test t) Enum.vals
def input (f : Formula I) := Sweep.pack Keys.row (Enum.vals (A := Row f))

theorem mem (t : PackedTable f) (x : Row f) : x ∈ (selected t).1 ↔ unpack t x=true := by
  rw [selected,Meter.keep_iff]
  exact ⟨And.right,fun h => ⟨Enum.all _,h⟩⟩

theorem valid (d : Holders I) (t : PackedTable f) (x : Row f) :
    (validPair d (unpack t,x)).1=true ↔
      (goodCheck d (unpack t)).1=true ∧ x ∈ (selected t).1 := by
  rw [validPair_iff,goodCheck_iff,mem]

def bound (t : PackedTable f) :=
  15*(input f).length + (8*(Keys.table t).length+5)*(selected t).2+7

def initial (t : PackedTable f) :=
  Sweep.loaded (Fetch.start (Keys.table t) []) Keys.row (Enum.vals (A := Row f)) [] 0

def final (t : PackedTable f) :=
  Sweep.loaded (Fetch.start (Keys.table t) []) Keys.row (Enum.vals (A := Row f))
    (selected t).1 0

theorem run (t : PackedTable f) : Within program (initial t) (final t) (bound t) := by
  have e := Sweep.lookup_test Keys.row Keys.row_eq (asKeys expand t.val)
    [] (test t) (fun _ => rfl)
  have h := Sweep.sieve_run (Fetch.start (Keys.table t) []) [] [] Keys.row e Enum.vals
  rw [List.length_nil,Nat.mul_zero,Nat.add_zero] at h
  exact h

theorem simulation (t : PackedTable f) :
    iter program.machine.step (2*bound t) (Stacks.lift (program.entry,initial t)) =
      Stacks.lift (program.exit,final t) := program.bounded (run t)

theorem source_size (f : Formula I) : (input f).length ≤ (cap f)^4 := by
  have a := row_count f
  have h := large f
  have z : width f ≤ cap f := by rw [rows] at a;exact Nat.le_trans (two_pow _) a
  have u := Sweep.packed_size Keys.row (Enum.vals (A := Row f))
    (fun x => Nat.le_of_eq (Keys.row_length x))
  exact Nat.le_trans u (feed a (combine h (feed h (base z)) (constCap 2 h (by decide))))

theorem time (t : PackedTable f) : 2*bound t ≤ (cap f)^16 := by
  have h := large f
  have s : 15*(input f).length ≤ (cap f)^8 := by
    rw [show 8=4+4 by decide,Nat.pow_add]
    exact Nat.mul_le_mul (constCap 4 h (by decide)) (source_size f)
  have a : 8*(Keys.table t).length+5 ≤ (cap f)^9 := by
    have z := Keys.table_time t;omega
  have m : (selected t).2 ≤ (cap f)^4 :=
    (Meter.scan_le (p:=test t) (k:=1) h (row_count f)
      (fun _ => constCap 1 h (by decide : 1 ≤ 2^1))).2.2
  have b : (8*(Keys.table t).length+5)*(selected t).2 ≤ (cap f)^13 := by
    rw [show 13=9+4 by decide,Nat.pow_add]
    exact Nat.mul_le_mul a m
  exact feed h (combine h (combine h (boost 13 h s (by decide)) b)
    (constCap 14 h (by decide)))

end Foundations.Machine.Rows
