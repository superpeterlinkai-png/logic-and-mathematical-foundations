import TwoColumn
import AlternationProgram
set_option autoImplicit false
namespace Foundations.TwoColumn
open Alternation Tableau
variable {Q Γ : Type} {w : Nat}
variable (M : Program Q Γ) (x : List Bool)

def fromProgram : Tape (Cell Q Γ) where
  input := M.word x
  blank := M.emptyCell
  step := M.rule
  reject a := decide (M.output a=some false)

def Fits (w : Nat) := x.length≤w ∧ ∀ t, (M.run x t).head < w

theorem outside (h : Fits M x w) (t j : Nat) (z : w≤j) :
    readCell (M.run x t) j=M.emptyCell := by
  have p (s : Nat) : (M.run x s).head ≠ j := by have a := h.2 s;omega
  have a : (M.run x t).tape j=M.blank := by
    induction t with
    | zero =>
      have b := h.1
      simp [Program.run,Program.initial,List.get?_eq_none.mpr (show x.length≤j by omega)]
    | succ t ih => simp only [Program.run,Program.step,if_neg (p t),ih]
  simp [readCell,p t,a,Program.emptyCell]

theorem cells (h : Fits M x w) (t j : Nat) (a : j<w) :
    (fromProgram M x).cell w t j=readCell (M.run x t) j := by
  induction t generalizing j with
  | zero => exact congrFun (M.word_read x) j
  | succ t ih =>
    rw [Tape.cell]
    unfold Tape.update
    rw [Program.run,←Program.local_step]
    simp only [ih j a,ih (j-1) (by omega)]
    have b : (if j+1=w then (fromProgram M x).blank else
        (fromProgram M x).cell w t (j+1))=readCell (M.run x t) (j+1) := by
      split
      · exact (outside M x h t _ (by omega)).symm
      · exact ih _ (by omega)
    rw [b]
    split
    · subst j;rfl
    · rfl

theorem consistent {t s : Nat} {b d : Bool} (a : M.answer (M.run x t).state=some b)
    (c : M.answer (M.run x s).state=some d) : b=d := by
  have u := (M.returning x t s b a).1
  have v := (M.returning x s t d c).1
  rw [Nat.add_comm] at u
  exact Option.some.inj (u.symm.trans v)

theorem safe_iff (h : Fits M x w) {t : Nat} {b : Bool}
    (a : M.answer (M.run x t).state=some b) :
    (fromProgram M x).Safe w ↔ b=true := by
  constructor
  · intro z
    have d := z t _ (h.2 t)
    rw [cells M x h _ _ (h.2 t)] at d
    change decide (M.output _=some false)=false at d
    simp [Program.output,readCell,a] at d
    exact d
  · rintro rfl s j l
    rw [cells M x h _ _ l]
    change decide (M.output _=some false)=false
    apply decide_eq_false
    intro y
    unfold Program.output readCell at y
    split at y
    · exact Bool.noConfusion (consistent M x a (s:=s) (d:=false) y)
    · cases y

def DecidesInSpace (p : Nat → Nat) (L : Language) :=
  ∀ x, (∀ t, (M.run x t).head < 2^(p x.length)) ∧
    ∃ t, M.answer (M.run x t).state=some (L x)

def ExpSpace (L : Language) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), IsPoly p ∧ DecidesInSpace M p L

theorem space_iff {p : Nat → Nat} {L : Language} (d : DecidesInSpace M p L) :
    (fromProgram M x).Safe (2^(radius p x.length)) ↔ L x=true := by
  obtain ⟨e,t,z⟩ := d x
  have u : Fits M x (2^(radius p x.length)) := by
    refine ⟨Nat.le_trans (Nat.le_succ _) (room p x.length).1,fun n =>
      Nat.lt_of_lt_of_le (e n) (Nat.pow_le_pow_right (by decide) ?_)⟩
    unfold radius;omega
  exact safe_iff M x u z
end Foundations.TwoColumn
