import RetainUpper

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Single
open Tableau Alternation
variable {Q Γ I : Type} (M : Program Q Γ) {x : Word} {s t : Nat} {b d : Bool}

/-- The input alphabet has two letters, both distinct from blank. -/
def Separate : Prop :=
  M.letter false ≠ M.letter true ∧ ∀ b, M.letter b ≠ M.blank

/-- Ordinary halting convention. Once an answer exists, even the head is frozen. -/
def freeze (x : Word) : Nat → Config Q Γ
  | 0 => M.initial x
  | t+1 =>
    let c := freeze x t
    match M.answer c.state with
    | none => M.step c
    | some _ => c

def First (x : Word) (t : Nat) (b : Bool) : Prop :=
  M.answer (freeze M x t).state = some b ∧
    ∀ j, j<t → M.answer (freeze M x j).state = none

theorem before_answer {u : Nat} (h : ∀ j, j<u → M.answer (freeze M x j).state = none)
    (a : t ≤ u) : freeze M x t = M.run x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := h t a
    simp only [freeze,e]
    rw [Program.run,ih (by omega)]

theorem frozen (h : M.answer (freeze M x t).state = some b) (a : t ≤ s) :
    freeze M x s = freeze M x t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,freeze]
    change (match M.answer (freeze M x (t+n)).state with
      | none => M.step (freeze M x (t+n))
      | some _ => freeze M x (t+n)) = _
    rw [ih,h]

theorem unique_answer (a : M.answer (M.run x t).state = some b)
    (w : M.answer (M.run x s).state = some d) : b = d := by
  have l := (M.returning x t s b a).1
  have r := (M.returning x s t d w).1
  rw [Nat.add_comm] at r
  exact Option.some.inj (l.symm.trans r)

theorem first_run (a : First M x t b) :
    M.answer (M.run x t).state = some b := by
  rw [← before_answer M a.2 (Nat.le_refl _)]
  exact a.1

theorem first_unique (a : First M x t b) (w : First M x s d) : t = s ∧ b = d := by
  refine ⟨?_,unique_answer M (first_run M a) (first_run M w)⟩
  have le : t ≤ s := Nat.le_of_not_gt fun e => by
    have z := a.2 s e
    rw [w.1] at z
    contradiction
  have ge : s ≤ t := Nat.le_of_not_gt fun e => by
    have z := w.2 t e
    rw [a.1] at z
    contradiction
  exact Nat.le_antisymm le ge

theorem first_or_open (x : Word) (t : Nat) :
    (∃ s ≤ t, ∃ b, First M x s b) ∨
      (∀ j, j ≤ t → M.answer (freeze M x j).state = none) := by
  induction t with
  | zero =>
    cases e : M.answer (freeze M x 0).state with
    | none => exact .inr fun j le => by rw [Nat.eq_zero_of_le_zero le]; exact e
    | some b => exact .inl ⟨0,Nat.le_refl _,b,e,fun j h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ t ih =>
    rcases ih with ⟨s,le,h⟩|v
    · exact .inl ⟨s,Nat.le_succ_of_le le,h⟩
    cases e : M.answer (freeze M x (t+1)).state with
    | some b => exact .inl ⟨_,Nat.le_refl _,b,e,fun j h => v j (Nat.le_of_lt_succ h)⟩
    | none =>
      right
      intro j le
      by_cases z : j = t+1
      · rw [z];exact e
      · exact v j (by omega)

theorem earliest (a : M.answer (M.run x t).state = some b) :
    ∃ s ≤ t, First M x s b := by
  rcases first_or_open M x t with ⟨s,le,d,h⟩|v
  · have e := unique_answer M a (first_run M h)
    exact ⟨s,le,e.symm ▸ h⟩
  · have e := before_answer M (x:=x) (u:=t) (fun j h => v j (Nat.le_of_lt h)) (Nat.le_refl _)
    have z := v t (Nat.le_refl _)
    rw [e,a] at z
    contradiction

/-- An extra tag separates the two input symbols and the blank even if the
    original program identified some of them. It is ignored by transitions. -/
def tagged : Program Q (Γ × Option Bool) where
  start := M.start
  blank := (M.blank,none)
  letter b := (M.letter b,some b)
  answer := M.answer
  transition q a :=
    let z := M.transition q a.1
    (z.1,(z.2.1,none),z.2.2)

def forget (c : Config Q (Γ × Option Bool)) : Config Q Γ :=
  ⟨c.state,c.head,fun j => (c.tape j).1⟩

theorem tagged_separate : Separate (tagged M) := by
  constructor
  · intro e
    have z : some false = some true := congrArg Prod.snd e
    contradiction
  · intro b e
    have z : some b = none := congrArg Prod.snd e
    contradiction

theorem tag_step (c : Config Q (Γ × Option Bool)) :
    forget ((tagged M).step c) = M.step (forget c) := by
  cases h : M.answer c.state <;>
    simp [Program.step,Program.instruction,tagged,h,forget,apply_ite]

theorem tag_run (x : Word) (t : Nat) :
    forget ((tagged M).run x t) = M.run x t := by
  induction t with
  | zero =>
    have e (j : Nat) : (((x.get? j).map (tagged M).letter).getD (tagged M).blank).1 =
        ((x.get? j).map M.letter).getD M.blank := by
      cases x.get? j <;> rfl
    exact congrArg (Config.mk M.start 0) (funext e)
  | succ t ih => rw [Program.run,tag_step,ih,Program.run]

theorem tagged_run (a : M.answer (M.run x t).state = some b) :
    (tagged M).answer ((tagged M).run x t).state = some b := by
  rw [← tag_run M] at a
  exact a

def Standard (L : Language) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), Separate M ∧ IsPoly p ∧
      ∀ x, ∃ t ≤ TotalCost.tower (p x.length), First M x t (L x)

theorem standard_iff (L : Language) : Standard L ↔ DoubleTime L := by
  constructor
  · rintro ⟨Q,Γ,i,j,u,v,N,p,_,pol,runs⟩
    refine ⟨Q,Γ,i,j,u,v,N,p,pol,?_⟩
    intro y
    obtain ⟨s,h,z⟩ := runs y
    exact ⟨s,h,first_run N z⟩
  · rintro ⟨Q,Γ,i,j,u,v,N,p,pol,runs⟩
    refine ⟨Q,Γ × Option Bool,i,inferInstance,u,inferInstance,tagged N,p,
      tagged_separate N,pol,?_⟩
    intro y
    obtain ⟨s,h,z⟩ := runs y
    obtain ⟨a,le,e⟩ := earliest _ (tagged_run N z)
    exact ⟨a,Nat.le_trans le h,e⟩

theorem compiled_separate [Enum I] [DecidableEq I] [Enum Q]
    (P : Stacks I Q) (q : Q) (src out : I) : Separate (compile P q src out) := by
  constructor
  · intro e
    have z := congrFun (congrArg Prod.snd e) src
    simp [compile] at z
  · intro b e
    have z := congrFun (congrArg Prod.snd e) src
    simp [compile,noneAt] at z

theorem solver_standard : Separate solver ∧ IsPoly exponent ∧
    ∀ y, ∃ t ≤ TotalCost.tower (6*y.length+22), First solver y t (language y) := by
  refine ⟨compiled_separate ..,polynomial,?_⟩
  intro y
  obtain ⟨s,h,z⟩ := decides y
  obtain ⟨a,le,e⟩ := earliest _ z
  exact ⟨a,Nat.le_trans le h,e⟩

end Foundations.Machine.Single
