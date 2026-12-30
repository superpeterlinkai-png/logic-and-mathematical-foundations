import PyramidColors
import PowerTest
set_option autoImplicit false
namespace Foundations.PyramidStore
open Recall
variable {d : Nat}

def write (x : Name d) (t k : Nat) (l : k<d+1) : Name d :=
  ⟨pad x.bits t ⟨k,l⟩,0,⟨t+1,after _ _ _⟩,⟨0,positive ..⟩⟩

theorem earlier (x : Name d) (t k : Nat) (l : k<d+1) :
    U d t x (write x t k l) := before _ _ _

theorem at_write (x : Name d) (t k : Nat) (l : k<d+1) :
    ((write x t k l).bits t).val=k :=
  congrArg Fin.val (bit x.bits t ⟨k,l⟩)

theorem later (x : Name d) (t k : Nat) (l : k<d+1) {n : Nat} (b : t<n) :
    ((write x t k l).bits n).val=0 :=
  congrArg Fin.val (after x.bits t ⟨k,l⟩ n b)

def flags (d : Nat) : Val (Name d)
  | 0,0,_ => False
  | 0,t+1,x => 2≤(x.bits t).val
  | _,t,x => (x.bits t).val=1

theorem rich (l : 2≤d) :
    Nonempty (Power.Rich (U d) (base d) (flags d) d) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,fun t x => (x.bits t).val-1,?_,?_⟩
  · exact fun _ z => Nat.not_succ_le_zero _ z
  · intro x _
    obtain ⟨k,e⟩ := x.finite
    exact ⟨k,fun i b => show ¬2≤(x.bits i).val by rw [e i b];exact Nat.not_succ_le_zero 1⟩
  · intro x _ t y e
    change 2≤(x.bits t).val → 2≤(y.bits t).val
    rw [e t (Nat.lt_succ_self _)]
    exact id
  · intro x _ t
    refine ⟨_,earlier x t 2 (by omega),Nat.le_of_eq (at_write _ _ _ _).symm,?_⟩
    intro i d
    simp [flags,later _ _ _ _ d]
  · exact fun _ => Nat.zero_ne_one
  · intro x _ t
    refine ⟨_,earlier x t 1 (by omega),at_write _ _ _ _,?_⟩
    intro i d
    have q := Nat.lt_of_le_of_lt d (Nat.lt_succ_self _)
    cases Nat.eq_or_lt_of_le d with
    | inl e => subst i;simp [flags,at_write,later _ _ _ _ q]
    | inr e => simp [flags,later _ _ _ _ e,later _ _ _ _ q]
  · intro t x _ y e
    exact congrArg (fun k : Fin (d+1) => k.val-1) (e t (Nat.lt_succ_self _))
  intro t x _ k a b
  refine ⟨_,earlier x t (k+1) (by omega),?_,?_⟩
  · simp [flags,at_write];omega
  simp [at_write]


end Foundations.PyramidStore
