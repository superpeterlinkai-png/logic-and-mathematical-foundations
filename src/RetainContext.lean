import RetainMeans
import SourceColsSpec
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Tableau.Bound Agency SourceCols
attribute [local instance] columnEnum Enum.eqDec readDec
variable {I : Type} {m : Nat} {f : Formula (Fin m)} {u : Holders (Fin m)}

def bound (f : Formula (Fin m)) := Keys.limit f ^ 5

theorem limit_bound (f : Formula (Fin m)) : Keys.limit f ≤ bound f := by
  have a := promote (large_limit f) (by decide : 1 ≤ 5)
  rw [Nat.pow_one] at a;exact a

theorem cap_bound (f : Formula (Fin m)) : TotalCost.cap f ≤ bound f :=
  Nat.le_trans (Keys.cap_limit f) (limit_bound f)

theorem large_bound (f : Formula (Fin m)) : 64 ≤ bound f :=
  Nat.le_trans (large_limit f) (limit_bound f)

theorem column_bound (f : Formula (Fin m)) : (columns f).length ≤ bound f :=
  Nat.le_trans (column_size f) (promote (large_limit f) (by decide : 3 ≤ 5))

theorem point_bound (x : Point u f) : (DTDS.point x).length ≤ bound f := by
  have r := TotalCost.row_count f
  have a : width f ≤ TotalCost.cap f := by
    rw [rows] at r;exact Nat.le_trans (two_pow _) r
  have g := large_limit f
  have k := Keys.cap_limit f
  rw [DTDS.length]
  have z : 64*Keys.limit f^1 ≤ Keys.limit f^2 := high g 1
  rw [Nat.pow_one] at z
  exact Nat.le_trans (by omega) (promote g (by decide : 2 ≤ 5))

theorem source_bound (u : Holders (Fin m)) (f : Formula (Fin m)) :
    (DTDS.list u f).length ≤ bound f :=
  Nat.le_trans (DTDS.points_small u f) (Nat.pow_le_pow_left (Keys.cap_limit f) 5)

theorem job_bound (j : Col f) : (colKey j).length ≤ bound f :=
  Nat.le_trans (column_key_small j) (limit_bound f)

theorem width_bound (f : Formula (Fin m)) : width f ≤ bound f := by
  have r := TotalCost.row_count f
  rw [rows] at r
  exact Nat.le_trans (two_pow _) (Nat.le_trans r (cap_bound f))

theorem marks_size (n : Nat) : (Sweep.marks n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sweep.marks,List.length_cons,ih]

theorem flags_bound (f : Formula (Fin m)) : ((parts f).map isStit).length ≤ bound f := by
  rw [List.length_map]
  exact Nat.le_trans (packed_count Keys.key _) (column_bound f)

theorem cheap {N c : Nat} (h : 64 ≤ N) (k : c ≤ 64*N) : c ≤ N^2 := by
  rw [Nat.pow_succ,Nat.pow_one]
  exact Nat.le_trans k (Nat.mul_le_mul_right N h)

structure Names (I : Type) where
  xs : I
  cols : I
  flags : I
  width : I

def Names.up (a : Names I) : Names (Option I) :=
  ⟨some a.xs,some a.cols,some a.flags,some a.width⟩

structure Has (u : Holders (Fin m)) (f : Formula (Fin m)) (a : Names I) (d : Data I) : Prop where
  xs : d a.xs = DTDS.list u f
  cols : d a.cols = columns f
  flags : d a.flags = (parts f).map isStit
  width : d a.width = Sweep.marks (Bound.width f)

variable {a : Names I} {d : Data I} {i j : I} {x : Point u f} {z : Col f}

theorem Has.up (h : Has u f a d) (w : Word) : Has u f a.up (add d w) :=
  ⟨h.xs,h.cols,h.flags,h.width⟩

theorem Has.cols_bound (h : Has u f a d) : (d a.cols).length ≤ bound f := by
  rw [h.cols];exact column_bound f

theorem Has.xs_bound (h : Has u f a d) : (d a.xs).length ≤ bound f := by
  rw [h.xs];exact source_bound u f

variable [DecidableEq I]

theorem Has.read (h : Has u f a d) (e : d i = DTDS.point x) (v : d j = colKey z) :
    Means (bound f) 2 (read a.cols i j) d (readBit x.val.2 z.val) := by
  let t := (Keys.vector x.val.2.1.2 ++ (Keys.vector x.val.2.2.1 ++
    Keys.vector x.val.2.2.2)) ++ Keys.vector x.val.1
  have w : d i = Keys.vector x.val.2.1.1 ++ t := by
    rw [e,DTDS.point,Keys.row,List.append_assoc]
  have c := read_bit d a.cols i j x.val.2 z.val t h.cols w v
  refine ⟨_,c.more (cheap (large_bound f) ?_),decide_eq_true_iff _⟩
  have g := large_bound f
  have l := h.cols_bound
  rw [e,v];have t₁ := point_bound x;have t₂ := job_bound z;omega

theorem Has.jobs {r : Nat} {t : Test (Option I)} {R : Col f → Prop}
    (h : Has u f a d)
    (b : ∀ z : Col f, Means (bound f) r t (add d (colKey z)) (R z)) :
    Means (bound f) (r+4) (all a.cols t) d (∀ z, R z) :=
  means_every (large_bound f) _ colKey _ Enum.all (h.cols.trans (columns_eq f)) h.cols_bound b

theorem Has.every {r : Nat} {t : Test (Option I)} {R : Point u f → Prop}
    (h : Has u f a d)
    (b : ∀ x : Point u f, Means (bound f) r t (add d (DTDS.point x)) (R x)) :
    Means (bound f) (r+4) (all a.xs t) d (∀ x, R x) :=
  means_every (large_bound f) _ DTDS.point (points u f) points_cover h.xs h.xs_bound b

theorem Has.some {r : Nat} {t : Test (Option I)} {R : Point u f → Prop}
    (h : Has u f a d)
    (b : ∀ x : Point u f, Means (bound f) r t (add d (DTDS.point x)) (R x)) :
    Means (bound f) (r+2) (any a.xs t) d (∃ x, R x) :=
  means_some (large_bound f) _ DTDS.point (points u f) points_cover h.xs h.xs_bound b

end Foundations.Machine.Retain
