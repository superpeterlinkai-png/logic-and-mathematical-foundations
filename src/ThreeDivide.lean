import ThreeStore
set_option autoImplicit false
namespace Foundations.ThreeStore
open Recall BinaryTree Classical
variable {H : Type} {x y : Path} {t i j : Nat}

/-- Index zero continues on the left. A retained name that goes right loses
    one slot number. Thus every name eventually follows only left edges. -/
structure Divide (N : Nat) (a : Nat → H) (b : H) (color : H → Bool)
    (f : Bool → Nat → H) : Prop where
  zero : f false 0=a 0
  homogeneous : ∀ d i, i<N → color (f d i)=color (f d 0)
  keep : ∀ j, j<N → f false j=a j ∨ ∃ k, k<j ∧ f true k=a j
  insert : ∃ d i, i<N ∧ f d i=b
  source : ∀ d i, i<N → f d i=b ∨ ∃ j, j<N ∧ f d i=a j

theorem divide (N : Nat) (n : 0<N) (a : Nat → H) (b : H) (c : H → Bool) :
    ∃ f, Divide N a b c f := by
  by_cases w : ∃ j, j<N ∧ c (a j) ≠ c (a 0)
  · obtain ⟨k,l,h⟩ := w
    let left := if c b=c (a 0) then b else a 0
    let right := if c b=c (a 0) then a k else b
    let f : Bool → Nat → H
      | false,i => if c (a i)=c (a 0) then a i else left
      | true,i => if i+1<N ∧ c (a (i+1))≠c (a 0) then a (i+1) else right
    have u (i : Nat) : c (f false i)=c (a 0) := by
      simp only [f,left]; split
      · assumption
      split <;> simp_all
    have p (i : Nat) : c (f true i)≠c (a 0) := by
      simp only [f,right];split
      · next e => exact e.2
      split <;> assumption
    refine ⟨f,by simp [f],?_,?_,?_,?_⟩
    · rintro (_|_) i _
      · exact (u i).trans (u 0).symm
      · have h₁ := p i
        have h₂ := p 0
        cases v : c (a 0) <;> cases z : c (f true i) <;> cases w : c (f true 0) <;> simp_all
    · intro j z
      by_cases d : c (a j)=c (a 0)
      · exact .inl (if_pos d)
      cases j with
      | zero => exact False.elim (d rfl)
      | succ j => exact .inr ⟨j,Nat.lt_succ_self _,if_pos ⟨z,d⟩⟩
    · by_cases d : c b=c (a 0)
      · exact ⟨false,k,l,by simp [f,h,left,d]⟩
      · exact ⟨true,N-1,by omega,by simp [f,right,d,show ¬N-1+1<N by omega]⟩
    · rintro (_|_) i z
      · simp only [f,left];split
        · exact .inr ⟨i,z,rfl⟩
        split
        · exact .inl rfl
        exact .inr ⟨0,n,rfl⟩
      · simp only [f,right];split
        · next e => exact .inr ⟨i+1,e.1,rfl⟩
        split
        · exact .inr ⟨k,l,rfl⟩
        exact .inl rfl
  · let f := fun (d : Bool) (i : Nat) => if d then b else a i
    refine ⟨f,rfl,?_,fun _ _ => .inl rfl,⟨true,0,n,rfl⟩,?_⟩
    · rintro (_|_) i l
      · exact Classical.byContradiction fun h => w ⟨i,l,h⟩
      · rfl
    · rintro (_|_) i l
      · exact .inr ⟨i,l,rfl⟩
      · exact .inl rfl

structure Task (H : Type) where
  start : H
  col : Nat → H → Bool
  ask : Nat → H → H
  first : Nat → H
  second : Nat → H

variable (D : Task H)

noncomputable def pool (D : Task H) (n : Nat) (x : Path) (a : Nat → H) (j : Nat) :=
  if j<cap x n then a j else if j=cap x n then D.first n else D.second n

noncomputable def act (N : Nat) (a : Nat → H) (b : H) (c : H → Bool) : Bool → Nat → H :=
  if e : 0<N then (divide N e a b c).choose else fun _ => a

noncomputable def bank (D : Task H) (x : Path) : Nat → Nat → H
  | 0 => fun _ => D.start
  | n+1 =>
    let a := bank D x n
    act (cap x (n+1)) (pool D n x a) (D.ask n (a 0)) (D.col (n+1)) (x n)

noncomputable def out (D : Task H) (x : Path) (n : Nat) :=
  act (cap x (n+1)) (pool D n x (bank D x n)) (D.ask n (bank D x n 0)) (D.col (n+1))

theorem spec (x : Path) (n : Nat) : Divide (cap x (n+1)) (pool D n x (bank D x n))
    (D.ask n (bank D x n 0)) (D.col (n+1)) (out D x n) :=
  by
    unfold out act
    rw [dif_pos (positive x (n+1))]
    exact (divide _ (positive ..) ..).choose_spec

theorem prior (e : through t x y) : cap x t=cap y t := by
  cases t with
  | zero => rfl
  | succ t => exact cap_eq (prefix_mem.back _ _ _ e)

theorem bank_eq (e : through t x y) : bank D x t=bank D y t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have z := prefix_mem.back _ _ _ e
    change out D x n (x n)=out D y n (y n)
    rw [e n (Nat.lt_succ_self _)]
    have u : pool D n x (bank D x n)=pool D n y (bank D y n) := by
      funext j; simp only [pool,prior z,ih z]
    unfold out
    rw [u,ih z,cap_eq z]

theorem out_eq (e : through t x y) : out D x t=out D y t := by
  have u : pool D t x (bank D x t)=pool D t y (bank D y t) := by
    funext j;simp only [pool,prior e,bank_eq D e]
  unfold out
  rw [u,bank_eq D e,cap_eq e]

theorem arrive (x : Path) (t : Nat) (b : Bool) :
    bank D (pad x t b) (t+1)=out D x t b := by
  change out D (pad x t b) t (pad x t b t)=_
  rw [bit,←out_eq D (before x t b)]

theorem zero (x : Path) (n : Nat) (b : x n=false) :
    bank D x (n+1) 0=bank D x n 0 := by
  change out D x n (x n) 0=_
  rw [b,(spec D x n).zero]
  exact if_pos (positive x n)

theorem main (t : Nat) : bank D line t 0=D.start := by
  induction t with
  | zero => rfl
  | succ n ih => exact (zero D line n rfl).trans ih
end Foundations.ThreeStore
