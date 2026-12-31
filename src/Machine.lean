import Tableau
set_option autoImplicit false

namespace Foundations.Machine
open Tableau
variable {I Q A : Type}

abbrev Word := List Bool
abbrev Cell := Option Bool
abbrev Tape := Int → Cell
abbrev View (I : Type) := I → Cell
abbrev Data (I : Type) := I → Word
abbrev Bank (I : Type) := I → Tape

inductive Move where
  | left | stay | right
  deriving DecidableEq

abbrev Action := Cell × Move

/-- Coordinates are relative to the head. Cell zero is written before the move. -/
def move (a : Action) (t : Tape) : Tape := fun i =>
  let j := match a.2 with
    | .left => i - 1
    | .stay => i
    | .right => i + 1
  if j = 0 then a.1 else t j

/-- A deterministic transition sees just the finite tuple of scanned symbols.
    A terminal control is absorbing, independently of the tape contents. -/
structure TM (I Q : Type) [Enum I] [Enum Q] where
  halt : Q → Bool
  delta : Q → View I → Q × (I → Action)

def TM.step [Enum I] [Enum Q] (M : TM I Q) (x : Q × Bank I) : Q × Bank I :=
  if M.halt x.1 then x else
  let r := M.delta x.1 (fun i => x.2 i 0)
  (r.1,fun i => move (r.2 i) (x.2 i))

def iter (f : A → A) : Nat → A → A
  | 0,x => x
  | n+1,x => iter f n (f x)

theorem iter_add (f : A → A) (n m : Nat) (x : A) :
    iter f (n+m) x = iter f m (iter f n x) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,iter,iter,ih]

theorem iter_fixed (f : A → A) (x : A) (h : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,h,ih]

def word (s : Word) : Tape := fun i => if i < 0 then none else s.get? i.toNat
def bank (d : Data I) : Bank I := fun i => word (d i)
def view (d : Data I) : View I := fun i => (d i).head?

theorem head (s : Word) : word s 0 = s.head? := by cases s <;> rfl

inductive Op where
  | keep | pop | push (b : Bool)
  deriving DecidableEq

def edit : Op → Word → Word
  | .keep,w => w
  | .pop,[] => []
  | .pop,_::xs => xs
  | .push b,w => b::w

def update (u : I → Op) (d : Data I) : Data I := fun i => edit (u i) (d i)

def first : Op → Cell → Action
  | .keep,b => (b,.stay)
  | .pop,_ => (none,.right)
  | .push _,b => (b,.left)

def pending : Op → Cell
  | .push b => some b
  | _ => none

def second : Cell → Cell → Action
  | none,b => (b,.stay)
  | some a,_ => (some a,.stay)

theorem stay (t : Tape) : move (t 0,.stay) t = t := by
  funext i
  change (if i = 0 then t 0 else t i) = t i
  split <;> simp [*]

theorem pop (s : Word) : move (none,.right) (word s) = word (edit .pop s) := by
  funext i
  change (if i+1 = 0 then none else word s (i+1)) = word (edit .pop s) i
  by_cases z : i < 0
  · by_cases e : i+1 = 0
    · rw [if_pos e,word,if_pos z]
    · rw [if_neg e,word,if_pos (by omega : i+1 < 0),word,if_pos z]
  · rw [if_neg (by omega : i+1 ≠ 0),word,if_neg (by omega : ¬ i+1 < 0),word,if_neg z,
      Int.toNat_add (by omega : 0 ≤ i) (by decide : (0:Int) ≤ 1)]
    cases s <;> rfl

theorem push (s : Word) (b : Bool) :
    move (some b,.stay) (move (word s 0,.left) (word s)) = word (b::s) := by
  funext i
  change (if i = 0 then some b else if i-1 = 0 then word s 0 else word s (i-1)) =
    word (b::s) i
  by_cases z : i = 0
  · subst i;rfl
  rw [if_neg z,show (if i-1 = 0 then word s 0 else word s (i-1)) = word s (i-1) by
    split <;> simp [*]]
  by_cases e : i < 0
  · rw [word,if_pos (by omega : i-1 < 0),word,if_pos e]
  · rw [word,if_neg (by omega : ¬ i-1 < 0),word,if_neg e,
      show i.toNat = (i-1).toNat + 1 by
        have m := Int.toNat_add (by omega : 0 ≤ i-1) (by decide : (0:Int) ≤ 1)
        rw [show i-1+1 = i by omega] at m
        exact m]
    rfl

theorem two_moves (a : Op) (s : Word) :
    let t := move (first a (word s 0)) (word s)
    move (second (pending a) (t 0)) t = word (edit a s) := by
  cases a with
  | keep => exact (stay _).trans (stay _)
  | pop => exact (stay _).trans (pop s)
  | push b => exact push s b

instance optional [Enum A] : Enum (Option A) where
  vals := none::Enum.vals.map some
  all a := by
    cases a with
    | none => exact .head _
    | some x => exact .tail _ (List.mem_map.mpr ⟨x,Enum.all x,rfl⟩)

structure Stacks (I Q : Type) [Enum I] [Enum Q] where
  halt : Q → Bool
  delta : Q → View I → Q × (I → Op)

namespace Stacks
variable [Enum I] [Enum Q] (P : Stacks I Q)

def step (x : Q × Data I) : Q × Data I :=
  if P.halt x.1 then x else
  let r := P.delta x.1 (view x.2)
  (r.1, update r.2 x.2)

abbrev Control (I Q : Type) := Q × Option (View I)

def lift (x : Q × Data I) : Control I Q × Bank I := ((x.1,none), bank x.2)

variable [DecidableEq I]

def compile : TM I (Control I Q) where
  halt := fun x => match x.2 with
    | none => P.halt x.1
    | some _ => false
  delta := fun x v => match x.2 with
    | none =>
      let r := P.delta x.1 v
      ((r.1,some (fun i => pending (r.2 i))),fun i => first (r.2 i) (v i))
    | some u => ((x.1,none),fun i => second (u i) (v i))

theorem tick (x : Q × Data I) :
    P.compile.step (P.compile.step (lift x)) = lift (P.step x) := by
  obtain ⟨q,d⟩ := x
  have h : (fun i => bank d i 0) = view d := funext fun _ => head _
  cases e : P.halt q with
  | true => simp only [step,TM.step,lift,compile,e,if_true]
  | false =>
    simp only [step,TM.step,lift,compile,e,Bool.false_eq_true,if_false,h]
    congr 1
    funext i
    have z := two_moves ((P.delta q (view d)).2 i) (d i)
    dsimp only at z
    rw [head (d i)] at z
    exact z

theorem simulation (n : Nat) (x : Q × Data I) :
    iter P.compile.step (2*n) (lift x) = lift (iter P.step n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add,iter,iter,iter,tick,ih,iter]

end Stacks
end Foundations.Machine
