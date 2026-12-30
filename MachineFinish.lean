import MachineStable
set_option autoImplicit false

namespace Foundations.Machine.Sweep
open Tableau SearchCost
variable {I A J : Type}

def eraseSource : Cmd (Reg I) := .loop source (.act fun _ i => match i with
  | .src => .pop
  | _ => .keep)

def moveOld : Cmd (Reg I) := .loop (fun v => (v .old).isSome) (.act fun v i => match i with
  | .old => .pop
  | .hist => Fetch.save (v .old)
  | _ => .keep)

def output : Cmd (Reg I) := .act fun v i => match i with
  | .ans => .push (v .old).isSome
  | _ => .keep

def finish (r : Cmd (Reg I)) := Cmd.seq eraseSource (.seq moveOld
  (.seq (restore false) (.seq (sieve r) output)))

def solve (p r : Cmd (Reg I)) := Cmd.seq (rounds p) (finish r)

variable (u : Data I) (key : A → Word)

theorem erased (s l : Word) :
    Exec eraseSource (mem u [] l s [] [] [] [] []) (mem u [] l [] [] [] [] [] [])
      (2*s.length+1) := by
  induction s with
  | nil => exact .done rfl
  | cons x s ih =>
    rw [List.length_cons,show 2*s.length.succ+1=1+(2*s.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem moved (l h : Word) :
    Exec moveOld (mem u [] l [] h [] [] [] []) (mem u [] [] [] (l.reverse ++ h) [] [] [] [])
      (2*l.length+1) := by
  induction l generalizing h with
  | nil => exact .done rfl
  | cons x l ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*l.length.succ+1=1+(2*l.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::h))
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem some_eq (f : A → Meter.Bit) (v : List A) :
    (pack key (Meter.keep f v).1).head?.isSome = (Meter.someB f v).1 ∧
    (Meter.keep f v).2 = (Meter.someB f v).2 := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons x v ih =>
    cases e : (f x).1 <;>
      simp [Meter.keep,Meter.someB,Meter.either,e,ih.1,ih.2,pack,Fetch.nonempty]

def result (r : A → Meter.Bit) (v : List A) : Data (Reg I) :=
  mem u [] (pack key (Meter.keep r v).1) (pack key v) [] [] [] [] [(Meter.someB r v).1]

theorem output_run (f : A → Meter.Bit) (v : List A) :
    Exec output (loaded u key v (Meter.keep f v).1 0) (result u key f v) 1 := by
  apply Fetch.act_eq
  intro i
  cases i <;> first | rfl | exact congrArg (fun b => [b]) (some_eq key f v).1

theorem finish_run {r : Cmd (Reg I)} {f : A → Meter.Bit}
    (hr : Tests u key r [] f 1) (xs v : List A) :
    Within (finish r) (loaded u key xs v 0) (result u key f v)
      (2*(pack key xs).length + 19*(pack key v).length + (Meter.someB f v).2 + 15) := by
  have h := erased u (pack key xs) (pack key v)
  have a := moved u (pack key v) []
  have b := restored u [] [] [] (pack key v).reverse [] false
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,if_false,
    Bool.false_eq_true] at a b
  obtain ⟨n,e,l⟩ := sieve_run u [] [] key hr v
  rw [(some_eq key f v).2,List.length_nil,Nat.one_mul] at l
  exact ⟨_,.seq h (.seq a (.seq b (.seq e (output_run u key f v)))),by omega⟩

def total (L F : Nat) := charge L F + 21*L + 16

variable {p r : Cmd (Reg I)} {F : Nat} (g : Graph A J)

theorem decide_run (hp : Implements u key p g.xs (retain g) F)
    (hr : Tests u key r [] g.root 1) :
    Within (solve p r) (loaded u key g.xs [] 0)
      (result u key g.root (g.survivors g.xs.length).1)
      (total (pack key g.xs).length F * g.run.2) := by
  obtain ⟨n,e,b⟩ := run_rounds u key hp
  obtain ⟨m,h,l⟩ := finish_run u key hr g.xs (g.survivors g.xs.length).1
  have s := stage_length key g.xs (retain g) g.xs.length
  rw [stages_eq] at b s
  have x : charge (pack key g.xs).length F ≤ total (pack key g.xs).length F :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have y : 21*(pack key g.xs).length+16 ≤ total (pack key g.xs).length F := by
    unfold total;omega
  have a := Nat.mul_le_mul_right (g.survivors g.xs.length).2 x
  have z := Nat.mul_le_mul_right (Meter.someB g.root (g.survivors g.xs.length).1).2
    (show 1 ≤ total (pack key g.xs).length F by omega)
  rw [Nat.one_mul] at z
  refine ⟨_,.seq e h,?_⟩
  rw [Graph.run,Meter.seq]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

variable [Enum I] [DecidableEq I]

theorem decision (hp : Implements u key p g.xs (retain g) F)
    (hr : Tests u key r [] g.root 1) :
    let P := solve p r
    let steps := 2*(total (pack key g.xs).length F * g.run.2)
    let z := iter P.machine.step steps (Stacks.lift (P.entry,loaded u key g.xs [] 0))
    P.machine.halt z.1 = true ∧ z.2 .ans 0 = some g.run.1 := by
  have h := (solve p r).bounded (decide_run u key g hp hr)
  dsimp only
  rw [h]
  exact ⟨rfl,rfl⟩

end Foundations.Machine.Sweep
