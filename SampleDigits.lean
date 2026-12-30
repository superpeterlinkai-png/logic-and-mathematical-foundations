import SampleWidth
set_option autoImplicit false

namespace Foundations.Sample
open Recall Layers Encoding Bridge
variable {A : Type} {f : BForm} {k t : Nat}

/-- 按列顺序读真值。重复子式仍占各自的一位。 -/
def digits (u : A → Bool) : List A → Nat
  | [] => 0
  | a::xs => if u a then 2^xs.length + digits u xs else digits u xs

theorem digits_lt (u : A → Bool) (xs : List A) : digits u xs < 2^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_succ _
  | cons a xs ih =>
    rw [digits,List.length_cons,Nat.pow_succ,Nat.mul_two]
    by_cases e : u a=true
    · rw [if_pos e]
      exact Nat.add_lt_add_left ih _
    · rw [if_neg e]
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right ..)

theorem digits_read (u v : A → Bool) (xs : List A) (e : digits u xs=digits v xs)
    (a : A) (d : a ∈ xs) : u a=v a := by
  induction xs with
  | nil => cases d
  | cons b xs ih =>
    have hl : digits u xs ≠ 2^xs.length+digits v xs :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (digits_lt u xs) (Nat.le_add_right ..))
    have hr : 2^xs.length+digits u xs ≠ digits v xs :=
      Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (digits_lt v xs) (Nat.le_add_right ..)))
    have z : u b=v b ∧ digits u xs=digits v xs := by
      rw [digits,digits] at e
      cases x : u b <;> cases y : v b <;> rw [x,y] at e
      · exact ⟨rfl,e⟩
      · exact False.elim (hl e)
      · exact False.elim (hr e)
      · exact ⟨rfl,Nat.add_left_cancel e⟩
    cases List.mem_cons.mp d with
    | inl h => exact h ▸ z.1
    | inr h => exact ih z.2 h

def rowNumber (q : Row f) : Fin (2^nodes f) :=
  ⟨digits (label q) (parts f),by rw [← Layers.size];exact digits_lt ..⟩

theorem rowNumber_inj (q r : Row f) (e : rowNumber q=rowNumber r) : q=r := by
  funext a
  have z := digits_read (label q) (label r) (parts f) (congrArg Fin.val e) a.val a.property
  apply Bool.eq_iff_iff.mpr
  have p := Bool.eq_iff_iff.mp z
  rw [label,label,decide_eq_true_eq,decide_eq_true_eq,Bridge.bit,Bridge.bit,dif_pos a.property,
    dif_pos a.property] at p
  exact p

/-- 第 i 段取 [i*k,(i+1)*k) 的编号。t=0 时没有可以放入该段的 i。 -/
def block (i : Fin t) (j : Fin k) : Fin (t*k) :=
  ⟨i.val*k+j.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt)⟩

theorem block_lt {i j : Fin t} (e : i.val<j.val) (a b : Fin k) :
    (block i a).val < (block j b).val := by
  have u := Nat.mul_le_mul_right k e
  change i.val.succ*k ≤ j.val*k at u
  rw [Nat.succ_mul] at u
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) (Nat.le_trans u (Nat.le_add_right ..))

theorem block_inj {i j : Fin t} {a b : Fin k} (h : block i a=block j b) : i=j ∧ a=b := by
  rcases Nat.lt_trichotomy i.val j.val with e|e|e
  · exact False.elim (Nat.ne_of_lt (block_lt e a b) (congrArg Fin.val h))
  · cases Fin.ext e
    exact ⟨rfl,Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  · exact False.elim (Nat.ne_of_lt (block_lt e b a) (congrArg Fin.val h.symm))

def number : Option (Fin t × Row f) → Fin (1+t*2^nodes f)
  | none => ⟨0,Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right ..)⟩
  | some (i,q) => ⟨(block i (rowNumber q)).val.succ,by
      rw [Nat.add_comm 1]
      exact Nat.succ_lt_succ (block i (rowNumber q)).isLt⟩

theorem number_inj (x y : Option (Fin t × Row f)) : number x=number y ↔ x=y := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have u := congrArg Fin.val h
  rcases x with _|⟨i,q⟩ <;> rcases y with _|⟨j,r⟩
  · rfl
  · exact False.elim (Nat.succ_ne_zero _ u.symm)
  · exact False.elim (Nat.succ_ne_zero _ u)
  · have h : block i (rowNumber q)=block j (rowNumber r) := Fin.ext (Nat.succ.inj u)
    exact congrArg some (Prod.ext (block_inj h).1 (rowNumber_inj q r (block_inj h).2))

end Foundations.Sample
