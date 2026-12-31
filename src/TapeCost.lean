import TapeCompiler
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TurnOrder.Challenge.Tape
open Expr Tableau
namespace Rule
variable {A P B : Type} {r : Nat} (M : Rule A P) [Enum A] [Enum P]

/-- The dependence on the machine is explicit in the length of its fixed
    tile alphabet. Neither the width nor the number of configurations occurs. -/
def bound (n r : Nat) : Nat :=
  let c := M.symbols.length
  let t := budget c 6
  (t + n*(t+20+6*r)) + budget c (22+6*r) + budget c t +
    budget c (budget c 22) + t + (r+(c+1)) + 1 + r + 1

theorem bound_expansion (n r : Nat) :
    M.bound n r = M.bound 0 0 + n*(budget M.symbols.length 6 + 20 + 6*r)
      + (8 + M.symbols.length*6)*r := by
  simp only [bound,budget,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_add,
    Nat.add_mul,Nat.mul_assoc]
  omega

theorem bound_mono {n m r s : Nat} (a : n ≤ m) (b : r ≤ s) : M.bound n r ≤ M.bound m s := by
  rw [bound_expansion,bound_expansion M m s]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul a (by omega)) _)
    (Nat.mul_le_mul_left _ b)

theorem lookup_size (idx : M.Bit r → B) (f : Tile A P → Expr B) {c : Nat}
    (h : ∀ t, (f t).weight ≤ c) :
    (M.lookup r idx f).weight ≤ budget M.symbols.length c :=
  table_size _ _ _ _ h

variable [DecidableEq A] [DecidableEq P]

theorem cell_size (r : Nat) (t : Tile A P) : (M.checkCell r t).weight ≤ 22+6*r := by
  have l := lit_size (addr (M.address r) 0 r) (Decidable.decide (t.prev = none))
  have h := lit_size (ones (M.address r) r) (Decidable.decide (t.after = none))
  have e := const_size (M.aux r) (Decidable.decide (M.Ends t))
  have l' := addr_size (M.address r) 0 r
  have h' := ones_size (M.address r) r
  rw [checkCell,weight,weight]
  omega

theorem step_size (r : Nat) (t u : Tile A P) : (M.checkStep r t u).weight ≤ 22 := by
  let a : M.Bit r ⊕ M.Bit r ⊕ Fin 1 := .inl (M.aux r)
  have p := const_size a (Decidable.decide (u.here = M.evolve t true))
  have q := const_size a (Decidable.decide (u.here = M.evolve t false))
  dsimp only [a] at p q
  rw [checkStep,cond_size,weight]
  omega

theorem length_bound (xs : List A) (r : Nat) :
    (M.input xs r).length ≤ M.bound xs.length r := by
  have i : (M.arena xs r).initial.weight ≤ budget M.symbols.length 6 +
      xs.length*(budget M.symbols.length 6 + 20 + 6*r) :=
    word_size _ _ _ _ _ _ (fun _ => M.lookup_size _ _ (fun _ => const_size _ _))
  have c : (M.arena xs r).cell.weight ≤ budget M.symbols.length (22+6*r) :=
    M.lookup_size _ _ (M.cell_size r)
  have h : (M.arena xs r).across.weight ≤ budget M.symbols.length (budget M.symbols.length 6) :=
    M.lookup_size _ _ (fun _ => M.lookup_size _ _ (fun _ => const_size _ _))
  have v : (M.arena xs r).update.weight ≤ budget M.symbols.length (budget M.symbols.length 22) :=
    M.lookup_size _ _ (fun _ => M.lookup_size _ _ (M.step_size r _))
  have g : (M.arena xs r).target.weight ≤ budget M.symbols.length 6 :=
    M.lookup_size _ _ (fun _ => const_size _ _)
  simp only [Input.length,input,Arena.weight,bound,k]
  omega

end Rule
end Foundations.TurnOrder.Challenge.Tape
