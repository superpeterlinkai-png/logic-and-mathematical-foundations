import BitSyntax
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Preparation
open Agency Tableau Bound LocalCost LocalCost.Generation TotalCost Meter

variable {I A B : Type} [DecidableEq I] [Enum I]
attribute [local instance] columnEnum Enum.eqDec

def cross (x : Run (List A)) (y : Run (List B)) : Run (List (A × B)) :=
  seq x fun xs => seq y fun ys => productRun Prod.mk xs ys

def masks (A : Type) [Enum A] [DecidableEq A] :=
  assignRun (B:=Bool) (Enum.vals (A:=A))

def makeRows (f : Formula I) : Run (List (Row f)) :=
  cross (cross (masks (Col f)) (masks I)) (cross (masks (Grand f)) (masks (Grand f)))

def makePairs (f : Formula I) : Run (List (Table f × Row f)) :=
  seq (makeRows f) fun rs => seq (assignRun (B:=Bool) rs) fun ts =>
    productRun Prod.mk ts rs

def select (d : Holders I) (f : Formula I) :=
  measuredSelect (fun z : Table f × Row f => Good d z.1 ∧ z.1 z.2 = true)
    (validPair d) (validPair_iff d)

def test (d : Holders I) (f : Formula I) (zs : List (Table f × Row f)) :=
  seq (select d f zs) fun xs => (machine d f xs).run

def search (d : Holders I) (f : Formula I) :=
  seq (makePairs f) (test d f)

theorem masks_ok (A : Type) [Enum A] [DecidableEq A] :
    (masks A).1 = Enum.vals (A:=A → Bool) := by
  rw [masks,assignRun_exact];rfl

theorem cross_ok [Enum A] [Enum B] {x : Run (List A)} {y : Run (List B)}
    (hx : x.1 = Enum.vals) (hy : y.1 = Enum.vals) :
    (cross x y).1 = Enum.vals := by
  change (productRun Prod.mk x.1 y.1).1 = _
  rw [hx,hy,productRun_exact];rfl

theorem rows_ok (f : Formula I) : (makeRows f).1 = Enum.vals :=
  cross_ok (cross_ok (masks_ok _) (masks_ok _)) (cross_ok (masks_ok _) (masks_ok _))

theorem pairs_ok (f : Formula I) : (makePairs f).1 = Enum.vals := by
  simp only [makePairs,seq,rows_ok,assignRun_exact,productRun_exact]
  rfl

theorem search_eq (d : Holders I) (f : Formula I) :
    search d f = ((program d f).1,(makePairs f).2 + (program d f).2 + 1) := by
  unfold search seq
  rw [pairs_ok]
  rfl

theorem valid (d : Holders I) (f : Formula I) :
    (search d f).1 = true ↔ Sat f := by rw [search_eq]; exact correct d f

variable {n k : Nat}

theorem cost_cross {x : Run (List A)} {y : Run (List B)}
    (h : 2 ≤ n) (l : 4 ≤ k) (a : Fits n k x) (b : Fits n k y)
    (p : x.1.length ≤ n) (q : y.1.length ≤ n) : Fits n (k+4) (cross x y) := by
  unfold cross
  refine seq_le h (widen h (Nat.le_add_right k 2) a) (seq_le h b ?_)
  exact Nat.le_trans (productRun_pow _ _ _ h p q) (Nat.pow_le_pow_right (by omega) l)

theorem cost_masks (A : Type) [Enum A] [DecidableEq A] (h : 2 ≤ n)
    (a : size A ≤ n) (b : 2^size A ≤ n) :
    Fits n 6 (masks A) ∧ (masks A).1.length ≤ n := by
  rw [masks,assignRun_exact]
  exact ⟨charge_pow h (by decide : 1 ≤ 2) a b,by rw [Enum.assignments_length]; exact b⟩

theorem cost_rows (f : Formula I) : Fits (cap f) 14 (makeRows f) := by
  have h := large f
  have r := row_count f
  rw [rows] at r
  have small {a : Nat} (e : a ≤ width f) : 2^a ≤ cap f :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) e) r
  have c := cost_masks (Col f) h (cols f) (small (by unfold width;omega))
  have m := cost_masks I h (agents f) (small (by unfold width;omega))
  have g := cost_masks (Grand f) h (Nat.le_trans (grand f) (cols f))
    (small (by unfold width;omega))
  apply cost_cross h (by decide : 4 ≤ 10)
    (cost_cross h (by decide) c.1 m.1 c.2 m.2) (cost_cross h (by decide) g.1 g.1 g.2 g.2)
  · rw [cross_ok (masks_ok _) (masks_ok _)]
    change size ((Col f → Bool) × (I → Bool)) ≤ _
    rw [product,functions,functions,← Nat.pow_add]
    exact small (Nat.le_add_right _ _)
  · rw [cross_ok (masks_ok _) (masks_ok _)]
    change size ((Grand f → Bool) × (Grand f → Bool)) ≤ _
    rw [product,functions,← Nat.pow_add]
    exact small (Nat.le_add_left _ _)

theorem table_count (f : Formula I) : size (Table f) ≤ cap f := by
  rw [tables]
  have a : 1 ≤ size (Row f) := by rw [rows]; exact Nat.pow_pos (by decide)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ a) (table_pairs f)

theorem cost_pairs (f : Formula I) : Fits (cap f) 16 (makePairs f) := by
  have h := large f
  have ct := table_count f
  have r := row_count f
  unfold makePairs
  apply seq_le h (cost_rows f)
  rw [rows_ok]
  apply widen h (by decide : 8 ≤ 14)
  apply seq_le h
  · rw [assignRun_exact]
    rw [tables] at ct
    exact charge_pow h (by decide : 1 ≤ 2) r ct
  · rw [assignRun_exact]
    exact Nat.le_trans (productRun_pow _ _ _ h ct r)
      (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6))

theorem cost_search (d : Holders I) (f : Formula I) : Fits (cap f) 64 (search d f) := by
  have h := large f
  rw [search_eq]
  exact pair_le h (widen h (by decide : 16 ≤ 62) (cost_pairs f)) (polynomial d f)

theorem by_bits {m : Nat} (i : Fin m) (f : Formula (Fin m)) :
    ((search (holders i) f).1 = true ↔ Sat f) ∧
    (search (holders i) f).2 ≤ tower (6*(BitSyntax.packet f).length+7) := by
  have lo := (BitSyntax.bytes f [] (Nat.le_refl _)).1
  refine ⟨valid _ _,Nat.le_trans (cost_search _ _)
    (Nat.le_trans (absorb _ (by decide : 64 ≤ 2^6)) (mono ?_))⟩
  rw [BitSyntax.packet,BitSyntax.unary_length,span,BitSyntax.count]
  omega

end Foundations.Preparation
