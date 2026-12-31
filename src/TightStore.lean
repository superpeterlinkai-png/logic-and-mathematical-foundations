import ThreeDivide
set_option autoImplicit false

/-!
# One stem request and one local request

The working array starts with position zero for the distinguished history.
At a stem node it gains one position for that date's outer request. The
local request is inserted by the split itself. On a path first taking a
right edge at n, the working array has size n+2 after that edge. Only
the first n+1 positions are available as permanent names.
-/
namespace Foundations.Tight
open BinaryTree
open ThreeStore (line main_iff)
variable {H : Type} {x y : Path} {t i j : Nat}

noncomputable def cap (x : Path) : Nat → Nat
  | 0 => 1
  | n+1 => @ite Nat (through n line x) (Classical.propDecidable _) (cap x n+1) (cap x n)

theorem inc (x : Path) (n : Nat) : cap x n≤cap x (n+1) := by
  rw [cap];split <;> omega

theorem mono (x : Path) (a : i≤j) : cap x i≤cap x j := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ h => exact Nat.le_trans h (inc _ _)

theorem positive (x : Path) (n : Nat) : 0<cap x n := mono x (i:=0) (Nat.zero_le n)

theorem cap_eq (e : through t x y) : cap x (t+1)=cap y (t+1) := by
  induction t with
  | zero => rw [cap,cap.eq_2 y,propext (main_iff e)];rfl
  | succ n ih =>
    rw [cap,cap.eq_2 y (n+1),ih (prefix_mem.back _ _ _ e)]
    rw [propext (main_iff e)]

theorem small (x : Path) (n : Nat) : cap x n≤n+1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cap];split <;> omega

theorem prior (e : through t x y) : cap x t=cap y t := by
  cases t with
  | zero => rfl
  | succ t => exact cap_eq (prefix_mem.back _ _ _ e)

structure Task (H : Type) where
  start : H
  col : Nat → H → Bool
  ask : Nat → H → H
  first : Nat → H

variable (D : Task H)

noncomputable def pool (D : Task H) (n : Nat) (x : Path) (a : Nat → H) (j : Nat) :=
  if j<cap x n then a j else D.first n

structure Sound : Prop where
  inner : ∀ t a i, i≤t → D.col i (D.ask t a)=D.col i a
  l : ∀ t i, i≤t → D.col i (D.first t)=D.col i D.start

end Foundations.Tight
