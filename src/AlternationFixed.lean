import AlternationArithmetic
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Alternation
open TurnOrder.Challenge Tape Tableau

/-- A table has n tested entries plus a default. Row and column labels
    are ordinary data, with no predicate or machine callback stored. -/
inductive Cases (A : Type) : Nat → Type where
  | last (v : A) : Cases A 0
  | more {n} (v : A) (rest : Cases A n) : Cases A (n+1)

variable {A B C : Type} {n r : Nat}
namespace Cases

def make (d : B) (f : B → A) : (xs : List B) → Cases A xs.length
  | [] => .last (f d)
  | b::xs => .more (f b) (make d f xs)

def emit (f : A → Expr C) : {i : Nat} → Cases A i → (Fin i → C) → Expr C
  | _,.last v,_ => f v
  | _,.more v rest,idx =>
    condE (.atom (idx ⟨0,Nat.zero_lt_succ _⟩)) (f v) (emit f rest (fun i => idx i.succ))

theorem emit_make (d : B) (f : B → A) (g : A → Expr C) (xs : List B)
    (idx : Fin xs.length → C) :
    emit g (make d f xs) idx = table d (fun b => g (f b)) xs idx := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [make,emit,table,ih]

end Cases

theorem word_map (idx : Nat → C) (d : B) (f : B → A) (g : A → Expr C) (xs : List B)
    (m : Nat) :
    Tape.word idx r (f d) g m (xs.map f) =
      Tape.word idx r d (fun b => g (f b)) m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,Tape.word,Tape.word,ih]

def selectBit (p : A × A) (b : Bool) := if b then p.2 else p.1

def storeBits (f : Bool → A) := (f false,f true)

theorem select_store (f : Bool → A) (b : Bool) : selectBit (storeBits f) b=f b := by
  cases b <;> rfl

theorem select_store_fun (f : Bool → A) : selectBit (storeBits f)=f := funext (select_store f)

structure Fixed (n : Nat) where
  blank : Cases Bool n
  empty : Cases Bool n
  head : Cases Bool n × Cases Bool n
  tail : Cases Bool n × Cases Bool n
  cells : Cases (Bool × Bool × Bool) n
  across : Cases (Cases Bool n) n
  update : Cases (Cases (Bool × Bool) n) n
  target : Cases Bool n

namespace Fixed

abbrev Bits (n r : Nat) := Fin (r+(n+1))
def fallback (n r : Nat) : Bits n r := Fin.natAdd r (Fin.last _)
def position (n : Nat) (j : Fin r) : Bits n r := j.castAdd _
def address (n r i : Nat) : Bits n r :=
  if h : i<r then position n ⟨i,h⟩ else fallback n r

def slot (r : Nat) (i : Fin n) : Bits n r := Fin.natAdd r i.castSucc

def initial (r : Nat) (u : Cases Bool n) : Expr (Bits n r) :=
  Cases.emit (constE (fallback n r)) u (slot r)

def checkCell (n r : Nat) (u : Bool × Bool × Bool) : Expr (Bits n r) :=
  .both (lit (addr (address n r) 0 r) u.1)
    (.both (lit (ones (address n r) r) u.2.1) (constE (fallback n r) u.2.2))

def checkStep (n r : Nat) (u : Bool × Bool) : Expr (Bits n r ⊕ Bits n r ⊕ Fin 1) :=
  condE (.atom (.inr (.inr 0)))
    (constE (.inl (fallback n r)) u.1)
    (constE (.inl (fallback n r)) u.2)

variable (F : Fixed n)

def data : List Bool → List (Cases Bool n)
  | [] => [F.empty]
  | b::xs => selectBit F.head b :: xs.map (selectBit F.tail)

def arena (r : Nat) (x : List Bool) : Arena (r+(n+1)) 1 where
  initial := Tape.word (address n r) r F.blank (initial r) 0 (F.data x)
  cell := Cases.emit (checkCell n r) F.cells (slot r)
  across := Cases.emit
    (fun u => Cases.emit (constE (.inl (fallback n r))) u (fun i => .inr (slot r i)))
    F.across (fun i => .inl (slot r i))
  update := Cases.emit
    (fun u => Cases.emit (checkStep n r) u (fun i => .inr (.inl (slot r i))))
    F.update (fun i => .inl (slot r i))
  target := Cases.emit (constE (fallback n r)) F.target (slot r)

def input (r : Nat) (x : List Bool) : Input (r+(n+1)) 1 r where
  arena := F.arena r x
  filler := fallback n r
  address := position n

end Fixed

namespace Program
variable {Q Γ : Type} (M : Program Q Γ) [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]

abbrev count := (M.scanner false).symbols.length

abbrev Mark := Lane (M.checker false).State (Cell Q Γ)

def storeInitial (a : M.Mark) : Cases Bool M.count :=
  Cases.make (M.scanner false).vacant (fun t => decide (t.here=a)) (M.scanner false).symbols

def freeze : Fixed M.count :=
  let S := M.scanner false
  let make := (M.checker false).control.initialLane
  ⟨M.storeInitial S.blank,M.storeInitial (make (M.blank,some M.start)),
    storeBits (fun b => M.storeInitial (make (M.letter b,some M.start))),
    storeBits (fun b => M.storeInitial (make (M.letter b,none))),
    Cases.make S.vacant (fun t =>
      (decide (t.prev=none),decide (t.after=none),decide (S.Ends t))) S.symbols,
    Cases.make S.vacant (fun t =>
      Cases.make S.vacant (fun u => decide (S.Side t u)) S.symbols) S.symbols,
    Cases.make S.vacant (fun t =>
      Cases.make S.vacant (fun u =>
        (decide (u.here=S.evolve t true),decide (u.here=S.evolve t false))) S.symbols) S.symbols,
    Cases.make S.vacant (fun t => S.final t.total) S.symbols⟩

theorem frozen_data (x : List Bool) :
    M.freeze.data x = (M.seed false x).map M.storeInitial := by
  cases x with
  | nil => rfl
  | cons b xs =>
    simp only [Fixed.data,freeze,select_store_fun,seed,word,List.map_cons,List.map_map]
    rfl

theorem frozen_initial (x : List Bool) (r : Nat) :
    (M.freeze.arena r x).initial = (M.instanceFor false x r).arena.initial := by
  simp only [Fixed.arena,frozen_data]
  change Tape.word _ _ (M.storeInitial (M.scanner false).blank) _ _ _ = _
  rw [word_map]
  have eq : (fun a => Fixed.initial r (M.storeInitial a)) = (M.scanner false).checkInitial r := by
    funext a
    rw [Fixed.initial,storeInitial,Cases.emit_make]
    rfl
  rw [eq]
  rfl

theorem frozen (x : List Bool) (r : Nat) :
    M.freeze.input r x = M.instanceFor false x r := by
  have h := M.frozen_initial x r
  simp only [Fixed.input,Fixed.arena,instanceFor,Tape.Rule.input,Tape.Rule.arena] at h ⊢
  rw [h]
  simp only [freeze,Cases.emit_make]
  rfl

end Program
end Foundations.Alternation
