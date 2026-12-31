import MachineLink
import MachineFlood
import MachineWiring

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Retain
open Tableau
variable {I J S T : Type}

inductive Port (I S : Type) where
  | arg (i : I)
  | pad (s : S)
  | out
  deriving DecidableEq

instance ports [Enum I] [Enum S] : Enum (Port I S) where
  vals := .out :: (Enum.vals.map Port.arg ++ Enum.vals.map Port.pad)
  all i := by
    cases i with
    | out => exact .head _
    | arg i => exact .tail _ (List.mem_append_of_mem_left _
        (List.mem_map.mpr ⟨i,Enum.all i,rfl⟩))
    | pad s => exact .tail _ (List.mem_append_of_mem_right _
        (List.mem_map.mpr ⟨s,Enum.all s,rfl⟩))

def union (a : Enum S) (b : Enum T) : Enum (Sum S T) where
  vals := a.vals.map Sum.inl ++ b.vals.map Sum.inr
  all i := by
    cases i with
    | inl s => exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨s,a.all s,rfl⟩)
    | inr t => exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨t,b.all t,rfl⟩)

def bank (d : Data I) (s : Data S) (a : Word) : Data (Port I S)
  | .arg i => d i
  | .pad i => s i
  | .out => a

def zero : Data S := fun _ => []

def add (d : Data I) (x : Word) : Data (Option I)
  | none => x
  | some i => d i

def mix (s : Data S) (t : Data T) : Data (Sum S T)
  | .inl i => s i
  | .inr i => t i

structure Test (I : Type) where
  Space : Type
  enum : Enum Space
  dec : DecidableEq Space
  code : Cmd (Port I Space)

def Eval (p : Test I) (d : Data I) (b : Bool) (n : Nat) :=
  Within p.code (bank d zero []) (bank d zero [b]) n

variable {p q : Test I} {d : Data I} {x y : Bool} {m n : Nat}

theorem Eval.more (h : Eval p d x m) (l : m ≤ n) : Eval p d x n :=
  Within.weaken h l

def left : Wiring (Port I S) (Port I (Sum S T)) where
  read i := match i with
    | .arg j => .arg j
    | .pad s => .pad (.inl s)
    | .out => .out
  write i := match i with
    | .arg j => some (.arg j)
    | .pad (.inl s) => some (.pad s)
    | .pad (.inr _) => none
    | .out => some .out
  law i := by cases i <;> rfl

def right : Wiring (Port I T) (Port I (Sum S T)) where
  read i := match i with
    | .arg j => .arg j
    | .pad t => .pad (.inr t)
    | .out => .out
  write i := match i with
    | .arg j => some (.arg j)
    | .pad (.inl _) => none
    | .pad (.inr t) => some (.pad t)
    | .out => some .out
  law i := by cases i <;> rfl

theorem left_run {p : Cmd (Port I S)} {a b : Word}
    (h : Within p (bank d zero a) (bank d zero b) n) :
    Within ((left (T:=T)).link p) (bank d zero a) (bank d zero b) n := by
  have e (c : Word) : (left (T:=T)).embed zero (bank d (zero (S:=S)) c) =
      bank d zero c := by
    funext i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl
  rw [← e a,← e b]
  exact Wiring.bounded _ _ h

theorem right_run {p : Cmd (Port I T)} {a b : Word}
    (h : Within p (bank d zero a) (bank d zero b) n) :
    Within ((right (S:=S)).link p) (bank d zero a) (bank d zero b) n := by
  have e (c : Word) : (right (S:=S)).embed zero (bank d (zero (S:=T)) c) =
      bank d zero c := by
    funext i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl
  rw [← e a,← e b]
  exact Wiring.bounded _ _ h

def pop : Cmd (Port I S) := .act fun _ i => match i with
  | .out => .pop
  | _ => .keep

def put (x : Bool) : Cmd (Port I S) := .act fun _ i => match i with
  | .out => .push x
  | _ => .keep

theorem popped (d : Data I) (x : Bool) :
    Exec (pop (S:=S)) (bank d zero [x]) (bank d zero []) 1 := by
  apply Fetch.act_eq;intro i;cases i <;> rfl

theorem written (d : Data I) (x : Bool) :
    Exec (put (S:=S) x) (bank d zero []) (bank d zero [x]) 1 := by
  apply Fetch.act_eq;intro i;cases i <;> rfl

def gate (k : Bool) (p q : Test I) : Test I :=
  letI := p.dec
  letI := q.dec
  ⟨Sum p.Space q.Space,union p.enum q.enum,inferInstance,
    .seq (left.link p.code) (.branch (fun v => decide (v .out = some k))
      (.act fun _ _ => .keep) (.seq pop (right.link q.code)))⟩

def neg (p : Test I) : Test I :=
  ⟨p.Space,p.enum,p.dec,.seq p.code (.branch (fun v => decide (v .out = some true))
    (.seq pop (put false)) (.seq pop (put true)))⟩

theorem Eval.gate_run (a : Eval p d x m) (b : Eval q d y n) (k : Bool) :
    Eval (gate k p q) d (if x=k then k else y) (m+n+4) := by
  obtain ⟨i,h,le⟩ := left_run (T:=q.Space) a
  obtain ⟨j,g,lt⟩ := right_run (S:=p.Space) b
  by_cases e : x=k
  · subst x;rw [if_pos rfl]
    refine ⟨_,.seq h (.yes ?_ (.act _ _)),by omega⟩
    exact decide_eq_true rfl
  · rw [if_neg e]
    refine ⟨_,.seq h (.no ?_ (.seq (popped d x) g)),by omega⟩
    exact decide_eq_false (fun z => e (Option.some.inj z))

theorem Eval.and_run (a : Eval p d x m) (b : Eval q d y n) :
    Eval (gate false p q) d (x && y) (m+n+4) := by
  have h := a.gate_run b false
  cases x <;> exact h

theorem Eval.or_run (a : Eval p d x m) (b : Eval q d y n) :
    Eval (gate true p q) d (x || y) (m+n+4) := by
  have h := a.gate_run b true
  cases x <;> exact h

theorem Eval.neg_run (a : Eval p d x m) : Eval (neg p) d (!x) (m+5) := by
  obtain ⟨i,h,le⟩ := a
  cases x with
  | true => exact ⟨_,.seq h (.yes rfl (.seq (popped d true) (written d false))),by omega⟩
  | false => exact ⟨_,.seq h (.no rfl (.seq (popped d false) (written d true))),by omega⟩

end Foundations.Machine.Retain
