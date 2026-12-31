import HigherAllocation
import PyramidStore
set_option autoImplicit false
namespace Foundations.PyramidStore
open Recall Classical
open QuadStore (divide Divide)
variable {width : Nat}
variable {H : Type} {x y : (Path width)} {t i j : Nat}

structure Task (width : Nat) (H : Type) where
  start : H
  col : Nat → H → Fin (width+1)
  ask : Nat → H → Nat → H
  top : Nat → Nat → H

variable (D : Task width H)

/-- At the stem there are width+1 new top-level positions. At every node
    add width local replies after all existing and top-level positions. -/
noncomputable def pool (D : Task width H) (n : Nat) (x : (Path width)) (a : Nat → H) (j : Nat) :=
  if j<cap x n then a j
  else if j<cap x (n+1) then D.top n (j-cap x n)
  else D.ask n (a 0) (j-cap x (n+1))

noncomputable def act (N : Nat) (a : Nat → H) (c : H → Fin (width+1)) : Fin (width+1) → Nat → H :=
  if e : 0<N then (divide (k:=width) N e a c).choose else fun _ => a

noncomputable def bank (D : Task width H) (x : (Path width)) : Nat → Nat → H
  | 0 => fun _ => D.start
  | n+1 =>
    let a := bank D x n
    act (cap x (n+1)) (pool D n x a) (D.col (n+1)) (x n)

noncomputable def out (D : Task width H) (x : (Path width)) (n : Nat) :=
  act (cap x (n+1)) (pool D n x (bank D x n)) (D.col (n+1))

theorem spec (x : (Path width)) (n : Nat) : Divide width (cap x (n+1)) (pool D n x (bank D x n))
    (D.col (n+1)) (out D x n) := by
  unfold out act
  rw [dif_pos (positive x (n+1))]
  exact (divide _ (positive ..) ..).choose_spec

theorem prior (e : through t x y) : cap x t=cap y t := by
  cases t with
  | zero => rfl
  | succ t => exact cap_eq ((prefix_mem width).back _ _ _ e)

theorem bank_eq (e : through t x y) : bank D x t=bank D y t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have z := (prefix_mem width).back _ _ _ e
    change out D x n (x n)=out D y n (y n)
    rw [e n (Nat.lt_succ_self _)]
    have u : pool D n x (bank D x n)=pool D n y (bank D y n) := by
      funext j; simp only [pool,prior z,cap_eq z,ih z]
    unfold out
    rw [u,cap_eq z]

theorem out_eq (e : through t x y) : out D x t=out D y t := by
  have u : pool D t x (bank D x t)=pool D t y (bank D y t) := by
    funext j;simp only [pool,prior e,cap_eq e,bank_eq D e]
  unfold out
  rw [u,cap_eq e]

theorem arrive (x : (Path width)) (t : Nat) (b : Fin (width+1)) :
    bank D (pad x t b) (t+1)=out D x t b := by
  change out D (pad x t b) t (pad x t b t)=_
  rw [bit,←out_eq D (before x t b)]

theorem zero (x : (Path width)) (n : Nat) (b : x n=0) :
    bank D x (n+1) 0=bank D x n 0 := by
  change out D x n (x n) 0=_
  rw [b,(spec D x n).zero]
  exact if_pos (positive x n)

theorem main (t : Nat) : bank D (line width) t 0=D.start := by
  induction t with
  | zero => rfl
  | succ n ih => exact (zero D (line width) n rfl).trans ih
end Foundations.PyramidStore
