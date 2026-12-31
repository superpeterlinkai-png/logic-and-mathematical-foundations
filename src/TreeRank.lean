import UniversalityCheck

/-!
# A natural-number rank for eventually blank histories

Fold a finite prefix from its right end, coding the blank by zero.
Since pair 0 0 = 0, extending the prefix by blanks leaves the result
unchanged. No canonical choice of a last occupied site is needed.
-/
set_option autoImplicit false
namespace Foundations.TreeRank
open FoundationsCheck Recall
open Repair (pair)

def symbol : Option BForm → Nat
  | none => 0
  | some f => num f + 1

theorem symbol_inj (a b : Option BForm) (d : symbol a = symbol b) : a = b := by
  cases a <;> cases b
  · rfl
  · cases d
  · cases d
  · exact congrArg some (num_inj _ _ (Nat.succ.inj d))

def fold : Nat → Codes → Nat
  | 0,_ => 0
  | n+1,x => pair (symbol (x 0)) (fold n (fun j => x (j+1)))

theorem fold_zero (n : Nat) (x : Codes) (u : ∀ j, x j = none) : fold n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [fold,u,ih _ (fun j => u (j+1))]
    rfl

theorem fold_stable (n k : Nat) (x : Codes) (u : ∀ j, n ≤ j → x j = none) (l : n ≤ k) :
    fold n x = fold k x := by
  induction n generalizing k x with
  | zero => exact (fold_zero k x (fun j => u j (Nat.zero_le _))).symm
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ l)
    | succ k =>
      rw [fold,fold,ih k _ (fun j b => u (j+1) (Nat.succ_le_succ b)) (Nat.le_of_succ_le_succ l)]

theorem fold_recover (n : Nat) (x y : Codes) (d : fold n x = fold n y) :
    ∀ j, j < n → x j = y j := by
  induction n generalizing x y with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [fold,fold] at d
    obtain ⟨a,b⟩ := Repair.pair_injective d
    rintro (_|j) l
    · exact symbol_inj _ _ a
    · exact ih _ _ b j (Nat.lt_of_succ_lt_succ l)

noncomputable def rank (x : Tree) := fold x.property.choose x.val

theorem rank_inj (x y : Tree) (e : rank x = rank y) : x = y := by
  let n := max x.property.choose y.property.choose
  have a : x.property.choose ≤ n := Nat.le_max_left _ _
  have b : y.property.choose ≤ n := Nat.le_max_right _ _
  unfold rank at e
  rw [fold_stable _ _ _ x.property.choose_spec a,fold_stable _ _ _ y.property.choose_spec b] at e
  apply Subtype.eq
  funext j
  rcases Nat.lt_or_ge j n with l|l
  · exact fold_recover n _ _ e j l
  · exact (x.property.choose_spec j (Nat.le_trans a l)).trans
      (y.property.choose_spec j (Nat.le_trans b l)).symm

theorem rank_root : rank root = 0 := fold_zero _ _ (fun _ => rfl)

theorem least (P : Tree → Prop) (u : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → rank x ≤ rank y := by
  obtain ⟨x,d⟩ := u
  generalize e : rank x = n
  induction n using Nat.strongInductionOn generalizing x with
  | _ n ih =>
    by_cases b : ∃ y, P y ∧ rank y < n
    · obtain ⟨y,g,l⟩ := b
      exact ih (rank y) l y g rfl
    · exact ⟨x,d,fun y g => Nat.le_of_not_gt (fun l => b ⟨y,g,e ▸ l⟩)⟩

end Foundations.TreeRank
