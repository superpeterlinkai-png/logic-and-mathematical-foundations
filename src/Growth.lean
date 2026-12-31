/- Expressibility under a mass bound. X may bundle bags of different schemas. -/
set_option autoImplicit false
namespace Foundations.Growth

variable {X : Type} {mass : X → Nat} {x y : Nat → X}

inductive Plan (mass : X → Nat) : (Nat → X) → Prop where
  | input (x : Nat → X) (h : ∀ n, mass (x n) ≤ n) : Plan mass x
  | const (a : X) : Plan mass (fun _ => a)
  | unary {x : Nat → X} (p : Plan mass x) (f : X → X)
      (h : ∀ a, mass (f a) ≤ mass a) : Plan mass (fun n => f (x n))
  | binary {x y : Nat → X} (p : Plan mass x) (q : Plan mass y) (f : X → X → X)
      (h : ∀ a b, mass (f a b) ≤ mass a + mass b) :
      Plan mass (fun n => f (x n) (y n))

theorem subbag (p : Plan mass x) (q : Plan mass y) (s : X → X → X)
    (h : ∀ a b, mass (s a b) ≤ mass a) : Plan mass (fun n => s (x n) (y n)) :=
  .binary p q s fun a b => Nat.le_trans (h a b) (Nat.le_add_right _ _)

theorem linear (p : Plan mass x) : ∃ c, ∀ n, 0 < n → mass (x n) ≤ c*n := by
  induction p with
  | input a h => exact ⟨1, fun n _ => by simpa using h n⟩
  | const v =>
    refine ⟨mass v,fun n hn => ?_⟩
    simpa using Nat.mul_le_mul_left (mass v) (show 1 ≤ n from hn)
  | unary _ _ h ih =>
    obtain ⟨c,b⟩ := ih
    exact ⟨c,fun n hn => Nat.le_trans (h _) (b n hn)⟩
  | binary _ _ _ h ih jh =>
    obtain ⟨c,b⟩ := ih
    obtain ⟨d,e⟩ := jh
    refine ⟨c+d,fun n hn => ?_⟩
    rw [Nat.add_mul]
    exact Nat.le_trans (h _ _) (Nat.add_le_add (b n hn) (e n hn))

theorem failsAbove (p : Plan mass x) :
    ∃ c, ∀ n, c < n → mass (x n) < n*n := by
  obtain ⟨c,h⟩ := linear p
  refine ⟨c,fun n hn => ?_⟩
  have pos : 0 < n := by omega
  exact Nat.lt_of_le_of_lt (h n pos) (Nat.mul_lt_mul_of_pos_right hn pos)

theorem noProduct (p : Plan mass x) : ¬ ∀ n, mass (x n) = n*n := by
  obtain ⟨c,h⟩ := failsAbove p
  exact fun e => (Nat.ne_of_lt (h (c+1) (Nat.lt_succ_self c))) (e _)

/- A second obstruction: bounded right inputs are still insufficient for the
   scalar language using only addition, truncated subtraction, min and max. -/
inductive Term where
  | left | right | const (v : Nat)
  | add (p q : Term) | sub (p q : Term) | meet (p q : Term) | join (p q : Term)

def eval (a b : Nat) : Term → Nat
  | .left => a
  | .right => b
  | .const c => c
  | .add p q => eval a b p + eval a b q
  | .sub p q => eval a b p - eval a b q
  | .meet p q => min (eval a b p) (eval a b q)
  | .join p q => max (eval a b p) (eval a b q)

def uses : Term → Nat
  | .left | .const _ => 0
  | .right => 1
  | .add p q | .sub p q | .meet p q | .join p q => uses p + uses q

theorem perturb (p : Term) (a : Nat) :
    eval a 1 p ≤ eval a 0 p + uses p ∧ eval a 0 p ≤ eval a 1 p + uses p := by
  induction p <;> simp only [eval,uses] <;> omega

theorem noGate (p : Term) : ¬ ∀ a b, b ≤ 1 → eval a b p = a*b := by
  intro h
  have k := (perturb p (uses p + 1)).1
  rw [h _ 1 (by decide),h _ 0 (by decide),Nat.mul_one,Nat.mul_zero] at k
  omega

/-- If a threshold test is provided separately, k copies with distinct
    thresholds compute the product exactly for right counts up to k. -/
def gated (a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => gated a b k + (if k < b then a else 0)

theorem clipped (a b k : Nat) : gated a b k = a * min b k := by
  induction k with
  | zero => simp [gated]
  | succ k ih =>
    simp only [gated,ih]
    by_cases h : k < b
    · rw [if_pos h, Nat.min_eq_right (show k ≤ b by omega),
          Nat.min_eq_right (show k+1 ≤ b by omega), Nat.mul_succ]
    · rw [if_neg h, Nat.min_eq_left (show b ≤ k by omega),
          Nat.min_eq_left (show b ≤ k+1 by omega), Nat.add_zero]

theorem bounded (a b k : Nat) (h : b ≤ k) : gated a b k = a*b := by
  rw [clipped,Nat.min_eq_left h]

end Foundations.Growth
