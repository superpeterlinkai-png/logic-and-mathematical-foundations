import RetainHalt
import FrontPolyMachine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Single
open Tableau Alternation
variable {Q Γ I : Type} (M : Program Q Γ) {x y w : Word} {s t : Nat} {b : Bool}

/-- The entire output tape is correct at the very first answer. The bit
    naming the terminal state has no significance for a word-valued function. -/
def Printed (x y : Word) (t : Nat) :=
  (∃ b, First M x t b) ∧ (freeze M x t).tape = (M.initial y).tape

def Transduces (f : Word → Word) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), Separate M ∧ IsPoly p ∧
      ∀ x, ∃ t ≤ p x.length, Printed M x (f x) t

def AtOrigin (f : Word → Word) :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (p : Nat → Nat), Separate M ∧ IsPoly p ∧
      ∀ x, ∃ t ≤ p x.length, Printed M x (f x) t ∧ (freeze M x t).head = 0

theorem stable_tape (a : M.answer (M.run x s).state = some b) (h : s ≤ t) :
    (M.run x t).tape = (M.run x s).tape := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := (M.returning x s n b a).1
    rw [Nat.add_succ,Program.run,← ih]
    funext j
    by_cases r : (M.run x (s+n)).head = j
    · subst j
      simp [Program.step,Program.instruction,e]
    · simp only [Program.step,if_neg r]

theorem initial_injective (h : Separate M) (a : (M.initial y).tape = (M.initial w).tape) :
    y = w := by
  induction y generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b l => exact False.elim (h.2 b (congrFun a 0).symm)
  | cons b l ih =>
    cases w with
    | nil => exact False.elim (h.2 b (congrFun a 0))
    | cons d u =>
      have e : M.letter b = M.letter d := congrFun a 0
      have z : b = d := by
        cases b <;> cases d <;> first | rfl | exact False.elim (h.1 e) | exact False.elim (h.1 e.symm)
      subst d
      exact congrArg (List.cons b) (ih (funext fun i => congrFun a (i+1)))

theorem printed_unique (h : Separate M) (a : Printed M x y s) (z : Printed M x w t) :
    s=t ∧ y=w := by
  obtain ⟨⟨b,u⟩,r⟩ := a
  obtain ⟨⟨d,v⟩,l⟩ := z
  have e := (first_unique M u v).1
  subst t
  exact ⟨rfl,initial_injective M h (r.symm.trans l)⟩

theorem AtOrigin.transduces {f : Word → Word} (a : AtOrigin f) : Transduces f := by
  obtain ⟨Q,Γ,i,j,u,v,N,p,h,q,r⟩ := a
  refine ⟨Q,Γ,i,j,u,v,N,p,h,q,?_⟩
  intro z
  obtain ⟨s,l,b,_⟩ := r z
  exact ⟨s,l,b⟩

theorem transduces_iff (f : Word → Word) : Transduces f ↔ Poly.Computes f := by
  constructor
  · rintro ⟨Q,Γ,i,j,u,v,N,p,h,q,r⟩
    refine ⟨Q,Γ,i,j,u,v,N,_,.add q q,Ne.symm h.1,h.2,?_⟩
    intro z
    obtain ⟨s,l,⟨b,t⟩,w⟩ := r z
    have e := first_run N t
    obtain ⟨a,m⟩ := N.returning z s s b e
    rw [before_answer N t.2 (Nat.le_refl s)] at w
    refine ⟨s+s,Nat.add_le_add l l,?_,?_,?_⟩
    · rw [a];rfl
    · rw [m,Nat.sub_eq_zero_of_le (N.head_bound z s)]
    · exact (stable_tape N e (Nat.le_add_right _ _)).trans w
  · rintro ⟨Q,Γ,i,j,u,v,N,p,q,g,h,r⟩
    refine ⟨Q,Γ,i,j,u,v,N,p,⟨Ne.symm g,h⟩,q,?_⟩
    intro z
    obtain ⟨t,l,a,_,w⟩ := r z
    cases e : N.answer (N.run z t).state with
    | none => rw [e] at a;contradiction
    | some b =>
      obtain ⟨s,le,m⟩ := earliest N e
      refine ⟨s,Nat.le_trans le l,⟨b,m⟩,?_⟩
      rw [before_answer N m.2 (Nat.le_refl _),← stable_tape N (first_run N m) le,w]

theorem first_at (h : M.answer (M.run x t).state = none)
    (a : M.answer (M.run x (t+1)).state = some b) : First M x (t+1) b := by
  obtain ⟨s,l,u⟩ := earliest M a
  by_cases e : s=t+1
  · rw [← e]; exact u
  have r := (M.returning x s (t-s) b (first_run M u)).1
  rw [Nat.add_sub_of_le (by omega : s ≤ t),h] at r
  contradiction

section Tape
attribute [local instance] Enum.eqDec
variable [Enum I] [DecidableEq I] [Enum Q]
variable (P : Stacks I Q) (q₀ : Q) (src : I)
local notation "T" => compile P q₀ src src

theorem printed_time (x y : Word) (k : Nat) (q : Q)
    (h : iter P.step k (q₀,input src x) = (q,input src y))
    (z : P.halt q = true) :
    ∃ t ≤ (2*(x.length+k)+2)*k+1, Printed (T) x y t ∧ (freeze (T) x t).head = 0 := by
  have e : Fits (input src x) x.length := by
    intro i;unfold input;split <;> simp
  obtain ⟨t,r,b⟩ := steps P q₀ src src (q₀,input src x) x.length k e
  rw [h] at b
  have start : (T).run x t = encode q (input src y) := by
    rw [run_eq]; exact b
  have finish := Poly.Output.final_state P q₀ src q (input src y) z
  have a : First (T) x (t+1) (((input src y) src).head?.getD false) := by
    apply first_at
    · rw [start]; rfl
    · rw [Program.run,start,finish,first_col]
      rfl
  refine ⟨t+1,Nat.succ_le_succ r,⟨⟨_,a⟩,?_⟩,?_⟩ <;>
    rw [before_answer _ a.2 (Nat.le_refl _),Program.run,start,finish]
  · rw [initial];rfl

theorem print_program (p : Cmd I) {f : Word → Word} {q : Nat → Nat} (h : IsPoly q)
    (w : ∀ x, Within p (input src x) (input src (f x)) (q x.length)) :
    AtOrigin f := by
  refine ⟨_,_,inferInstance,inferInstance,stateEq p,inferInstance,
    compile p.stack p.entry src src,_,compiled_separate ..,
    .add (.mul (.add (.mul (.const 2) (.add .id h)) (.const 2)) h) (.const 1),?_⟩
  intro x
  obtain ⟨k,z,l⟩ := w x
  obtain ⟨t,le,b⟩ := printed_time p.stack p.entry src x (f x) k p.exit (p.correct z) rfl
  exact ⟨t,Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul (by omega) l) 1),b⟩

end Tape

theorem print_origin {f : Word → Word} (a : Poly.Can Poly.input f) : AtOrigin f := by
  obtain ⟨p,q,h,w⟩ := a
  letI := p.enum
  letI := p.dec
  letI : Enum Unit := ⟨[()],fun _ => .head _⟩
  exact print_program (Retain.Port.arg ()) (Poly.Output.program p)
    (.add (.add (.mul (.const 5) h) (.mul (.const 2) .id)) (.const 6))
    (fun x => Poly.Output.program_run p x (f x) (q x.length) (w x))

end Foundations.Machine.Single
