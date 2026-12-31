import Recall
set_option autoImplicit false
namespace Foundations.TraceGame
open Foundations.Recall

abbrev Stream (k : Nat) := Nat → Fin k → Prop

inductive Finite (k m : Nat) where
  | play (a : Fin k)
  | reply (a : Fin m)
  | neg (f : Finite k m)
  | conj (f g : Finite k m)
  | next (f : Finite k m)
  | untilF (guard goal : Finite k m)

variable {k m : Nat}
def read (y : Stream k) (e : Stream m) (last : Nat) : Finite k m → Nat → Prop
  | .play j, i => y i j
  | .reply j, i => e i j
  | .neg f, i => ¬ read y e last f i
  | .conj f g, i => read y e last f i ∧ read y e last g i
  | .next f, i => i < last ∧ read y e last f (i+1)
  | .untilF f g, i => ∃ n, i ≤ n ∧ n ≤ last ∧ read y e last g n ∧
        ∀ s, i ≤ s → s < n → read y e last f s

def Avoid (f : Finite k m) : Prop :=
  ∃ σ : Stream k → Stream m,
    (∀ y y' i, (∀ n, n ≤ i → ∀ j, y n j ↔ y' n j) → ∀ j, σ y i j ↔ σ y' i j) ∧
    ∀ y last, ¬read y (σ y) last f 0

def start (k i : Nat) : Nat := i*(k+1)

variable {H : Type}
def moves (k : Nat) (v : Val H) (h : H) : Stream k :=
  fun i j => v 0 (start k i + (j.val+1)) h
def replies (k m : Nat) (v : Val H) (h : H) : Stream m :=
  fun i j => v (j.val+2) (start k i + k) h

def First (k : Nat) (v : Val H) (h : H) (last : Nat) :=
  v 0 (start k (last+1)) h ∧ ∀ i, i ≤ last → ¬v 0 (start k i) h

-- Atom 0 is reused at each block boundary as the stop bit. Atom 1 is the clock.
structure Tree (f : Finite k m) (r : Slice H) (v : Val H) (root : H) : Prop where
  mem : Memory r
  initial : ∀ h, r 0 root h → ¬v 0 0 h
  clock : ∀ h, r 0 root h → ∀ t, v 1 t h ↔ ∃ i, t = start k i
  constBit : ∀ h, r 0 root h → ∀ t g, r t h g → (v 0 t h ↔ v 0 t g)
  constReply : ∀ h, r 0 root h → ∀ t g, r t h g → ∀ j : Fin m,
    (v (j.val+2) t h ↔ v (j.val+2) t g)
  branch : ∀ h, r 0 root h → ∀ t (b : Prop), ∃ g, r t h g ∧ (v 0 (t+1) g ↔ b)
  reject : ∀ h, r 0 root h → ∀ last, First k v h last →
    ¬read (moves k v h) (replies k m v h) last f 0

def HasTree (f : Finite k m) : Prop :=
  ∃ (H : Type) (r : Slice H) (v : Val H) (root : H), Tree f r v root

end Foundations.TraceGame
