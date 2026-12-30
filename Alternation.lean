import RowTree
set_option autoImplicit false

/-! Single-tape deterministic time, a local rule, and a fixed output address. -/
namespace Foundations.Alternation

inductive Direction where
  | left | stay | right
  deriving DecidableEq

def shift (j : Nat) : Direction → Nat
  | .left => j-1
  | .stay => j
  | .right => j+1

structure Program (Q Γ : Type) where
  start : Q
  blank : Γ
  letter : Bool → Γ
  answer : Q → Option Bool
  transition : Q → Γ → Q × Γ × Direction

structure Config (Q Γ : Type) where
  state : Q
  head : Nat
  tape : Nat → Γ

abbrev Cell (Q Γ : Type) := Γ × Option Q
variable {Q Γ : Type}

def readCell (c : Config Q Γ) (j : Nat) : Cell Q Γ :=
  (c.tape j, if c.head = j then some c.state else none)

/-- The Boolean argument indicates the left edge. At that edge the
    (unused) left argument is a copy of the centre. -/
abbrev Rule (A : Type) := Bool → A → A → A → A

def evolution {A : Type} (f : Rule A) (x : Nat → A) : Nat → Nat → A
  | 0 => x
  | t+1 => fun j => f (decide (j=0)) (evolution f x t (j-1))
      (evolution f x t j) (evolution f x t (j+1))

namespace Program

variable (M : Program Q Γ)

def initial (x : List Bool) : Config Q Γ :=
  ⟨M.start,0,fun i => ((x.get? i).map M.letter).getD M.blank⟩

/-- A decision is persistent. After a decision, only the head returns left. -/
def instruction (q : Q) (a : Γ) : Q × Γ × Direction :=
  match M.answer q with
  | none => M.transition q a
  | some _ => (q,a,.left)

def step (c : Config Q Γ) : Config Q Γ :=
  let d := M.instruction c.state (c.tape c.head)
  ⟨d.1,shift c.head d.2.2,fun j => if c.head = j then d.2.1 else c.tape j⟩

def run (x : List Bool) : Nat → Config Q Γ
  | 0 => M.initial x
  | t+1 => M.step (run x t)

def arriving (dir : Direction) (a : Cell Q Γ) : Option Q :=
  match a.2 with
  | none => none
  | some q =>
    let d := M.instruction q a.1
    if d.2.2 = dir then some d.1 else none

def rule : Rule (Cell Q Γ) := fun edge l c r =>
  match c.2 with
  | some q =>
    let d := M.instruction q c.1
    (d.2.1,if d.2.2 = .stay ∨ (edge = true ∧ d.2.2 = .left) then some d.1 else none)
  | none => (c.1,if edge then M.arriving .left r else
      (M.arriving .right l).orElse (fun _ => M.arriving .left r))

theorem local_step (c : Config Q Γ) (j : Nat) :
    M.rule (decide (j=0)) (readCell c (j-1)) (readCell c j) (readCell c (j+1)) =
      readCell (M.step c) j := by
  by_cases h : c.head = j
  · subst j
    simp only [step,rule,readCell,if_pos rfl,decide_eq_true_eq]
    cases (M.instruction c.state (c.tape c.head)).2.2 <;>
      simp [shift,show c.head+1 ≠ c.head by omega,show c.head-1 = c.head ↔ c.head = 0 by omega]
  · by_cases r : c.head = j+1
    · have l : c.head ≠ j-1 := by omega
      simp only [step,rule,readCell,arriving,if_neg h,if_neg l,if_pos r]
      rw [r]
      cases (M.instruction c.state (c.tape (j+1))).2.2 <;> simp [shift,Option.orElse,show j+1 ≠ j by omega,show j+1+1 ≠ j by omega]
    · by_cases l : c.head = j-1
      · have z : j ≠ 0 := by omega
        simp only [step,rule,readCell,arriving,if_neg h,if_neg r,if_pos l]
        rw [l]
        cases (M.instruction c.state (c.tape (j-1))).2.2 <;>
          simp [shift,Option.orElse,z,show j-1+1=j by omega,show j-1≠j by omega,show j-1-1≠j by omega]
      · have miss (d : Direction) : shift c.head d ≠ j := by
          cases d <;> simp only [shift] <;> omega
        simp [step,rule,readCell,arriving,h,r,l,miss,Option.orElse]

theorem evolution_eq (x : List Bool) (t j : Nat) :
    evolution M.rule (readCell (M.initial x)) t j = readCell (M.run x t) j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp only [evolution,ih,local_step,run]

theorem head_bound (x : List Bool) (t : Nat) : (M.run x t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [run]
    simp only [step]
    cases (M.instruction (M.run x t).state ((M.run x t).tape (M.run x t).head)).2.2 <;>
      simp only [shift] <;> omega

theorem returning (x : List Bool) (t s : Nat) (b : Bool)
    (h : M.answer (M.run x t).state = some b) :
    M.answer (M.run x (t+s)).state = some b ∧
    (M.run x (t+s)).head = (M.run x t).head - s := by
  induction s with
  | zero => exact ⟨h,rfl⟩
  | succ s ih =>
    rw [Nat.add_succ,run]
    simp only [step,instruction,ih.1,shift,ih.2,Nat.sub_sub]
    exact ⟨True.intro,True.intro⟩

def output (a : Cell Q Γ) : Option Bool := a.2.bind M.answer

theorem origin (x : List Bool) (t limit : Nat) (b : Bool)
    (h : M.answer (M.run x t).state = some b) (d : t+t ≤ limit) :
    M.output (evolution M.rule (readCell (M.initial x)) limit 0) = some b := by
  obtain ⟨q,p⟩ := M.returning x t (limit-t) b h
  rw [Nat.add_sub_of_le (by omega : t ≤ limit)] at q p
  have bound := M.head_bound x t
  have z : (M.run x limit).head = 0 := by omega
  rw [evolution_eq]
  simp [readCell,output,z,q]

end Program

end Foundations.Alternation
