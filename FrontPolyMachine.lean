import FrontPoly
import RetainSingleRun
import RetainFinite
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Poly
open Alternation Tableau Front
open Retain (Port zero)

/-- A single fixed deterministic machine, polynomial time on all bit strings.
    The tape at termination is the ordinary input representation of the result,
    including every trailing blank. Both input symbols are distinct and nonblank. -/
def Computes (f : Word → Word) : Prop :=
  ∃ (Q Γ : Type) (_ : Enum Q) (_ : Enum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : Program Q Γ) (q : Nat → Nat), IsPoly q ∧ M.letter true ≠ M.letter false ∧
      (∀ b, M.letter b ≠ M.blank) ∧ ∀ x : Word, ∃ t ≤ q x.length,
        (M.answer (M.run x t).state).isSome = true ∧ (M.run x t).head = 0 ∧
          (M.run x t).tape = (M.initial (f x)).tape

namespace Output
variable {S : Type}
abbrev Pad (S : Type) := Area S Bool
abbrev Reg (S : Type) := Port Unit (Pad S)
local instance units : Enum Unit := ⟨[()],fun _ => .head _⟩

def clear : Cmd (Reg S) := .loop (fun v => (v (.arg ())).isSome)
  (.act fun _ i => match i with
    | .arg _ => .pop
    | _ => .keep)

def replace : Cmd (Reg S) := .loop (fun v => (v (.pad .rev)).isSome)
  (.act fun v i => match i with
    | .arg _ => Fetch.save (v (.pad .rev))
    | .pad .rev => .pop
    | _ => .keep)

def data (x y : Word) : Data (Reg S) := Retain.bank (fun _ => x) (room [] y) []

theorem cleared (x y : Word) : Exec (clear (S:=S)) (data x y) (data [] y) (2*x.length+1) := by
  induction x with
  | nil => exact .done rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply Fetch.act_eq;intro j;cases j <;> rfl

theorem replaced (x y : Word) :
    Exec (replace (S:=S)) (data x y) (data (y.reverse++x) []) (2*y.length+1) := by
  induction y generalizing x with
  | nil => exact .done rfl
  | cons b y ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,
      show 2*(y.length+1)+1=1+(2*y.length+1)+1 by omega]
    refine .more rfl ?_ (ih (b::x))
    apply Fetch.act_eq;intro j;cases j with
    | pad r => cases r <;> rfl
    | _ => rfl

def program (p : Retain.Test Unit) : Cmd (Reg p.Space) :=
  .seq (storeWire.link p.code) (.seq flipWord (.seq clear replace))

theorem start [DecidableEq S] (x : Word) :
    Single.input (Port.arg () : Reg S) x = Retain.bank (fun _ => x) zero [] := by
  funext i;cases i with
  | arg a => cases a;simp [Single.input,Retain.bank]
  | pad | out => simp [Single.input,Retain.bank,zero]

theorem endData [DecidableEq S] (x : Word) :
    Single.input (Port.arg () : Reg S) x = data x [] := by
  rw [start];funext i;cases i with
  | pad r => cases r <;> rfl
  | _ => rfl

theorem program_run (p : Retain.Test Unit) [DecidableEq p.Space] (x y : Word) (k : Nat)
    (h : Writes p (fun _ => x) y k) :
    Within (program p) (Single.input (.arg ()) x) (Single.input (.arg ()) y)
      (5*k+2*x.length+6) := by
  have a := stored (T:=Bool) h
  have b := flipped (S:=p.Space) (T:=Bool) (fun _ : Unit => x) y [] []
  have c := cleared (S:=p.Space) x y.reverse
  have d := replaced (S:=p.Space) [] y.reverse
  rw [List.append_nil] at b
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at d
  rw [start,endData]
  have l := h.length
  exact (a.seq (b.within.seq (c.within.seq d.within))).weaken (by omega)

section Tape
open Single
attribute [local instance] Enum.eqDec
variable {I Q : Type} [Enum I] [DecidableEq I] [Enum Q]
variable (P : Stacks I Q) (q₀ : Q) (src : I)
local notation "M" => compile P q₀ src src

theorem symbols : (M).letter true ≠ (M).letter false ∧ (∀ b, (M).letter b ≠ (M).blank) := by
  constructor
  · intro e
    have z := congrArg (fun t => t.2 src) e
    simp [compile] at z
  · intro b e
    have z := congrArg (fun t => t.2 src) e
    simp [compile,noneAt] at z

theorem final_state (q : Q) (d : Data I) (h : P.halt q = true) :
    (M).step (encode q d) =
      ⟨(q,.done,fun _ => Op.keep,col d 0),0,fun j => (false,col d j)⟩ := by
  have a : (M).instruction (ready q) (false,col d 0) =
      ((q,.done,fun _ => Op.keep,col d 0),(false,col d 0),Direction.stay) := by
    change (if P.halt q then _ else _) = _
    rw [if_pos h];rfl
  have e : (fun j => if 0=j then (false,col d 0) else (false,col d j)) =
      (fun j => (false,col d j)) := by
    funext i;cases i <;> rfl
  simp only [Program.step,encode,a,e]
  rfl

theorem time (x y : Word) (k : Nat) (q : Q)
    (h : iter P.step k (q₀,Single.input src x) = (q,Single.input src y))
    (z : P.halt q = true) :
    ∃ t ≤ (2*(x.length+k)+2)*k+1, ((M).answer ((M).run x t).state).isSome = true ∧
      ((M).run x t).head = 0 ∧ ((M).run x t).tape = ((M).initial y).tape := by
  have e : Fits (Single.input src x) x.length := by
    intro i;unfold Single.input;split <;> simp
  obtain ⟨t,r,b⟩ := steps P q₀ src src (q₀,Single.input src x) x.length k e
  rw [h] at b
  refine ⟨t+1,Nat.succ_le_succ r,?_⟩
  change iter (M).step t (encode q₀ (Single.input src x)) = encode q (Single.input src y) at b
  rw [Program.run,run_eq,b,final_state P q₀ src q _ z,initial]
  exact ⟨rfl,rfl,rfl⟩

theorem translate (p : Cmd I) {f : Word → Word} {q : Nat → Nat} (h : IsPoly q)
    (w : ∀ x, Within p (Single.input src x) (Single.input src (f x)) (q x.length)) :
    Computes f := by
  let u := compile p.stack p.entry src src
  have a := symbols p.stack p.entry src
  refine ⟨_,_,inferInstance,inferInstance,stateEq p,inferInstance,u,_,
    .add (.mul (.add (.mul (.const 2) (.add .id h)) (.const 2)) h) (.const 1),a.1,a.2,?_⟩
  intro x
  obtain ⟨k,z,l⟩ := w x
  obtain ⟨t,le,b⟩ := time p.stack p.entry src x (f x) k p.exit (p.correct z) rfl
  exact ⟨t,Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul (by omega) l) 1),b⟩

end Tape

theorem generates {f : Word → Word} (p : Retain.Test Unit) {q : Nat → Nat} (h : IsPoly q)
    (w : ∀ x, Writes p (fun _ => x) (f x) (q x.length)) : Computes f := by
  letI := p.enum
  letI := p.dec
  exact translate (Port.arg ()) (program p)
    (.add (.add (.mul (.const 5) h) (.mul (.const 2) .id)) (.const 6))
    (fun x => program_run p x (f x) (q x.length) (w x))

end Output

theorem Can.machine {f : Word → Word} (a : Can input f) : Computes f := by
  obtain ⟨p,_,h,w⟩ := a
  exact Output.generates p h w

end Foundations.Machine.Poly

