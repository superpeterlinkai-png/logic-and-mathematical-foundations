import Alternation
import Tape
set_option autoImplicit false
namespace Foundations.Alternation
open TurnOrder.Challenge

/-! The low-order bits are at the left. Carries and borrows are finite scans. -/
def digit (n : Nat) : Nat → Bool
  | 0 => decide (n%2 = 1)
  | j+1 => digit (n/2) j

theorem digit_eq (n j : Nat) : digit n j = true ↔ Binary.bit n j := by
  induction j generalizing n with
  | zero => simp [digit,Binary.bit]
  | succ j ih => simp only [digit,Binary.bit,ih]

def block (n a k : Nat) (b : Bool) := ∀ j, a ≤ j → j < a+k → digit n j = b

theorem block_zero (n a : Nat) (b : Bool) : block n a 0 b := by
  intro j l h
  omega

theorem block_last (n k : Nat) (b : Bool) :
    block n 0 (k+1) b ↔ block n 0 k b ∧ digit n k = b := by
  constructor
  · exact fun h => ⟨fun j l u => h j l (by omega),h k (by omega) (by omega)⟩
  · rintro ⟨h,q⟩ j l u
    by_cases e : j=k
    · exact e ▸ q
    exact h j l (by omega)

theorem block_first (n a k : Nat) (b : Bool) :
    block n a (k+1) b ↔ digit n a = b ∧ block n (a+1) k b := by
  constructor
  · exact fun h => ⟨h a (by omega) (by omega),fun j l u => h j (by omega) (by omega)⟩
  · rintro ⟨q,h⟩ j l u
    by_cases e : j=a
    · exact e ▸ q
    exact h j (by omega) (by omega)

theorem block_all {n w j : Nat} (lt : n < 2^w) (b : j < w) :
    (block n 0 j false ∧ digit n j = false ∧ block n (j+1) (w-1-j) false) ↔ n=0 := by
  have iff : block n 0 w false ↔ n = 0 := by
    constructor
    · intro h
      have e := (Binary.same_iff n 0 w).mp (fun a ha => by
        have z := h a (Nat.zero_le _) (by omega)
        rw [← digit_eq,z]
        exact iff_of_false (by decide) (Binary.zero a))
      simpa [Nat.mod_eq_of_lt lt] using e
    · intro h
      intro a _ _
      rw [h]
      cases e : digit 0 a with
      | false => rfl
      | true => exact False.elim (Binary.zero a ((digit_eq ..).mp e))
  rw [← iff]
  constructor
  · rintro ⟨l,e,r⟩ a g u
    by_cases h : a<j
    · exact l a g (by omega)
    by_cases z : a=j
    · exact z ▸ e
    exact r a (by omega) (by omega)
  · exact fun h => ⟨fun a g u => h a g (by omega),h j (by omega) (by omega),
      fun a _ u => h a (by omega) (by omega)⟩

theorem up (n j : Nat) (c : Bool) (hc : c=true ↔ block n 0 j true) :
    Bool.xor (digit n j) c = digit (n+1) j := by
  have h : c=true ↔ Binary.carry n j := by
    rw [hc]
    exact ⟨fun g a l => (digit_eq ..).mp (g a (by omega) (by omega)),
      fun g a _ l => (digit_eq ..).mpr (g a (by omega))⟩
  apply Bool.eq_iff_iff.mpr
  rw [digit_eq,Binary.increment,← digit_eq,← h]
  cases digit n j <;> cases c <;> decide

theorem borrow (n j : Nat) : block (n+1) 0 j false ↔ block n 0 j true := by
  induction j with
  | zero => exact iff_of_true (block_zero _ _ _) (block_zero _ _ _)
  | succ j ih =>
    rw [block_last,block_last,ih]
    apply and_congr_right
    intro h
    rw [← up n j true (iff_of_true rfl h)]
    cases digit n j <;> decide

theorem down (n j : Nat) (c : Bool) (hc : c=true ↔ block (n+1) 0 j false) :
    Bool.xor (digit (n+1) j) c = digit n j := by
  rw [← up n j c (hc.trans (borrow ..))]
  cases digit n j <;> cases c <;> decide

theorem top_digit {j w : Nat} (h : j < w) : digit (2^w-1) j = true := by
  induction w generalizing j with
  | zero => omega
  | succ w ih =>
    have p := Nat.two_pow_pos w
    rw [Nat.pow_succ]
    cases j with
    | zero => rw [digit,decide_eq_true_eq];omega
    | succ j =>
      rw [digit,show (2^w*2-1)/2=2^w-1 by omega]
      exact ih (by omega)

theorem bottom_digit (j : Nat) : digit 0 j = false := by
  cases h : digit 0 j with
  | false => rfl
  | true => exact False.elim (Binary.zero _ ((digit_eq ..).mp h))

def adjust (bit allZero allOne zero : Bool) : Direction → Bool
  | .left => if zero then bit else Bool.xor bit allZero
  | .stay => bit
  | .right => Bool.xor bit allOne

theorem adjust_digit (n j : Nat) (z a b : Bool)
    (h : z=true ↔ n=0) (ha : a=true ↔ block n 0 j false)
    (hb : b=true ↔ block n 0 j true) (d : Direction) :
    adjust (digit n j) a b z d = digit (shift n d) j := by
  cases d with
  | stay => rfl
  | right => exact up _ _ b hb
  | left =>
    cases n with
    | zero => simp [adjust,shift,h]
    | succ n =>
      rw [adjust,if_neg (fun e => Nat.succ_ne_zero n (h.mp e))]
      exact down n j a ha

end Foundations.Alternation
