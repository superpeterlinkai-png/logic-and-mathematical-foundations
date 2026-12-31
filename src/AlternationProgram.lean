import AlternationCheck
import TapeCost
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Alternation
open Tableau TurnOrder.Challenge

/-- Natural-coefficient polynomials, interpreted as functions. -/
inductive IsPoly : (Nat → Nat) → Prop where
  | const (a : Nat) : IsPoly (fun _ => a)
  | id : IsPoly (fun n => n)
  | add {p q : Nat → Nat} : IsPoly p → IsPoly q → IsPoly (fun n => p n + q n)
  | mul {p q : Nat → Nat} : IsPoly p → IsPoly q → IsPoly (fun n => p n * q n)

namespace IsPoly
variable {p q : Nat → Nat}

theorem comp (hp : IsPoly p) (hq : IsPoly q) : IsPoly (fun n => p (q n)) := by
  induction hp with
  | const a => exact .const a
  | id => exact hq
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

theorem mono (hp : IsPoly p) {i j : Nat} (h : i ≤ j) : p i ≤ p j := by
  induction hp with
  | const a => exact Nat.le_refl _
  | id => exact h
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

theorem input_bound : IsPoly Input.bound := by
  have t : IsPoly Input.specBound :=
    .add (.add (.add (.mul .id (.add (.const 15) (.mul (.const 4) .id))) (.const 127))
      (.mul (.const 87) .id)) (.mul .id (.add (.const 52) (.mul (.const 8) .id)))
  exact .add (.add (.add (.add (.mul t (.add .id (.const 25)))
    (.mul .id (.add .id (.const 3)))) (.mul (.add .id (.const 1)) (.const 20)))
    (.mul (.const 4) .id)) (.const 120)

theorem tape_bound {A P : Type} [Enum A] [Enum P] (M : Tape.Rule A P)
    (hp : IsPoly p) (hq : IsPoly q) : IsPoly (fun n => M.bound (p n) (q n)) := by
  conv => arg 1;ext n;rw [Tape.Rule.bound_expansion]
  exact .add (.add (.const (M.bound 0 0)) (.mul hp (.add
    (.const (Tape.budget M.symbols.length 6 + 20)) (.mul (.const 6) hq))))
    (.mul (.const (8 + M.symbols.length*6)) hq)

end IsPoly

def radius (p : Nat → Nat) (n : Nat) := p n + n + 2

theorem radius_poly {p : Nat → Nat} (h : IsPoly p) : IsPoly (radius p) :=
  .add (.add h .id) (.const 2)

theorem exp_room (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h => rw [Nat.pow_succ];omega

theorem room (p : Nat → Nat) (n : Nat) :
    n+1 ≤ 2^(radius p n) ∧
    TotalCost.tower (p n) + TotalCost.tower (p n) ≤ Control.horizon (radius p n) := by
  have h : 2^(p n) + 2 ≤ 2^(radius p n) := by
    have u : 2^(p n) ≤ 2^(p n+n) := Nat.pow_le_pow_right (by decide) (by omega)
    have v := Nat.two_pow_pos (p n)
    rw [radius,Nat.pow_succ,Nat.pow_succ]
    omega
  have z : 2^(2^(p n) + 2) ≤ 2^(2^(radius p n)) := Nat.pow_le_pow_right (by decide) h
  have a := Nat.two_pow_pos (2^(p n))
  rw [Nat.pow_succ,Nat.pow_succ] at z
  refine ⟨Nat.le_trans (exp_room n) (Nat.pow_le_pow_right (by decide) (by unfold radius;omega)),?_⟩
  unfold TotalCost.tower Control.horizon
  omega

variable {Q Γ : Type}
namespace Program
variable (M : Program Q Γ)

def emptyCell : Cell Q Γ := (M.blank,none)

def word : List Bool → List (Cell Q Γ)
  | [] => [(M.blank,some M.start)]
  | b::xs => (M.letter b,some M.start)::xs.map (fun c => (M.letter c,none))

theorem word_size (x : List Bool) : (M.word x).length ≤ x.length+1 := by
  cases x <;> simp [word] <;> omega

theorem word_read (x : List Bool) :
    read (M.word x) M.emptyCell = readCell (M.initial x) := by
  funext j
  cases x with
  | nil => cases j <;> simp [word,read,emptyCell,readCell,initial]
  | cons b xs =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [read,word,List.get?_cons_succ,List.get?_map,readCell,initial]
      cases xs.get? j <;> rfl

variable [Enum Q] [Enum Γ]

def checker (b : Bool) : Check (Cell Q Γ) where
  blank := M.emptyCell
  rule := M.rule
  target := fun a => decide (M.output a = some b)
  choices := Enum.vals
  complete := Enum.all

variable [DecidableEq Q] [DecidableEq Γ]

def scanner (b : Bool) := (M.checker b).control.compile

def seed (b : Bool) (x : List Bool) :=
  (M.word x).map (M.checker b).control.initialLane

def instanceFor (b : Bool) (x : List Bool) (r : Nat) :=
  (M.scanner b).input (M.seed b x) r

theorem seed_size (b : Bool) (x : List Bool) : (M.seed b x).length ≤ x.length+1 := by
  rw [seed,List.length_map]
  exact M.word_size x

theorem five (b : Bool) (x : List Bool) (r : Nat) (hx : x.length+1 ≤ 2^r) :
    (M.instanceFor b x r).Wins ↔
      M.output (evolution M.rule (readCell (M.initial x)) (Control.horizon r) 0) = some b := by
  have ok := Nat.le_trans (M.word_size x) hx
  have fits := Nat.le_trans (M.seed_size b x) hx
  rw [instanceFor,← Tape.Rule.rows _ _ _ fits]
  refine ((M.checker b).physical_iff (M.word x) ok).trans ?_
  change decide (M.output (evolution M.rule (read (M.word x) M.emptyCell)
    (Control.horizon r) 0) = some b) = true ↔ _
  rw [decide_eq_true_eq,word_read]

theorem instance_size (b : Bool) (x : List Bool) (r : Nat) :
    (M.instanceFor b x r).length ≤ (M.scanner b).bound (x.length+1) r := by
  exact Nat.le_trans ((M.scanner b).length_bound (M.seed b x) r)
    ((M.scanner b).bound_mono (M.seed_size b x) (Nat.le_refl _))

end Program

abbrev Language := List Bool → Bool

def Decides (M : Program Q Γ) (p : Nat → Nat) (L : Language) :=
  ∀ x, ∃ t, t ≤ TotalCost.tower (p x.length) ∧ M.answer (M.run x t).state = some (L x)

/-- A fixed, finite deterministic single-tape decider, with doubly exponential
    time bound on all inputs and either answer allowed. -/
def DoubleTime (L : Language) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), IsPoly p ∧ Decides M p L

namespace Program
variable (M : Program Q Γ) [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]
variable {p : Nat → Nat} {L : Language}

theorem rows_iff (h : Decides M p L) (b : Bool) (x : List Bool) :
    (M.instanceFor b x (radius p x.length)).Wins ↔ L x = b := by
  obtain ⟨t,lt,d⟩ := h x
  obtain ⟨fits,roomy⟩ := room p x.length
  rw [M.five b x _ fits,M.origin x t _ _ d (Nat.le_trans (Nat.add_le_add lt lt) roomy)]
  exact ⟨Option.some.inj,congrArg some⟩

end Program
end Foundations.Alternation
