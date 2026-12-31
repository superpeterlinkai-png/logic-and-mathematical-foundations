import ColumnPrintRules

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.TwoColumn.Print
open Machine Machine.Poly Machine.PrintLower Alternation Wire Tableau
open TurnOrder.Challenge (Expr)
variable {c : Ctx} {r i : c.X → Nat} {w : c.X → Word} {T A Q Γ : Type}

/-- In prefix order, the else branch of condE occurs once at the end. -/
theorem raw_cond (pos : T → Nat) (p q z : Expr T) :
    raw (emit pos (TurnOrder.Challenge.Tape.condE p q z)) =
      TapeWord.clause (raw (emit pos p)) (raw (emit pos q)) ++ raw (emit pos z) := by
  have neg (g : Recall.BForm) : raw (.neg g) = BitSyntax.unary 1 [] ++ raw g := rfl
  simp only [TurnOrder.Challenge.Tape.condE,emit,neg,raw_conj,TapeWord.clause,List.append_assoc]

def entry (pos : T → Nat) (addr : Nat → T) (n : Nat) (f : A → Expr T) (j : Nat) (v : A) :=
  TapeWord.clause (raw (emit pos (TurnOrder.Challenge.Tape.addr addr j n))) (raw (emit pos (f v)))

theorem raw_word (pos : T → Nat) (addr : Nat → T) (n : Nat) (blank : A) (f : A → Expr T)
    (xs : List A) (g : Nat → A) (j : Nat)
    (h : ∀ i, i<xs.length → xs.get? i=some (g (j+i))) :
    raw (emit pos (TurnOrder.Challenge.Tape.word addr n blank f j xs)) =
      Front.concat (fun i : Fin xs.length => entry pos addr n f (j+i.val) (g (j+i.val)))
        (ascList xs.length) ++ raw (emit pos (f blank)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons u xs ih =>
    have e : u=g j := Option.some.inj (h 0 (Nat.succ_pos _))
    have d (i : Nat) (l : i<xs.length) : xs.get? i=some (g (j+1+i)) := by
      rw [show j+1+i=j+(i+1) by omega]
      exact h (i+1) (Nat.succ_lt_succ l)
    rw [TurnOrder.Challenge.Tape.word,raw_cond,ih (j+1) d,e,List.length_cons]
    rw [TapeWord.first (fun i => entry pos addr n f (j+i) (g (j+i))),List.append_assoc]
    simp only [Nat.add_zero,show ∀ i, j+1+i=j+(i+1) from fun i => by omega]
    rfl

variable (M : Program Q Γ)

/-- At an empty input the only explicitly listed cell carries the initial
    head on a blank. Other inputs put that head on their first letter. -/
def initialCell (x : Word) (j : Nat) : Cell Q Γ :=
  if decide (0<x.length) then
    if decide (0<j) then (M.letter ((x.get? j).getD false),none)
    else (M.letter ((x.get? j).getD false),some M.start)
  else (M.blank,some M.start)

theorem word_length (x : Word) : (M.word x).length=TapeWord.lengthOf x := by
  cases x <;> simp [Program.word,TapeWord.lengthOf]

theorem word_cell (x : Word) (j : Nat) (h : j<(M.word x).length) :
    (M.word x).get? j = some (initialCell M x j) := by
  cases x with
  | nil =>
    have e : j=0 := by change j<1 at h;omega
    subst j
    rfl
  | cons b x =>
    cases j with
    | zero => simp [Program.word,initialCell]
    | succ j =>
      have v : j<x.length := by
        rw [Program.word,List.length_cons,List.length_map] at h
        omega
      simp only [initialCell,List.length_cons,decide_eq_true_eq,Nat.succ_pos,if_true]
      change (x.map (fun d => ((M.letter d,none) : Cell Q Γ))).get? j =
        some (M.letter ((x.get? j).getD false),none)
      rw [List.get?_map,List.get?_eq_get v]
      rfl

theorem raw_input (x : Word) (pos : T → Nat) (addr : Nat → T) (n : Nat)
    (f : Cell Q Γ → Expr T) :
    raw (emit pos (TurnOrder.Challenge.Tape.word addr n M.emptyCell f 0 (M.word x))) =
      Front.concat (fun i : Fin (TapeWord.lengthOf x) =>
        entry pos addr n f i.val (initialCell M x i.val)) (ascList (TapeWord.lengthOf x)) ++
          raw (emit pos (f M.emptyCell)) := by
  have h := raw_word pos addr n M.emptyCell f (M.word x) (initialCell M x) 0
    (fun j l => by rw [Nat.zero_add];exact word_cell M x j l)
  rw [word_length] at h
  simp only [Nat.zero_add] at h
  exact h

variable [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]

theorem cell_test (a : Num c r) (j : Num c i) (h : Can c w) (v : Cell Q Γ) :
    Out c (slots (Cell Q Γ) r) (fun x => Tape.test (decide (v=initialCell M (w x) (i x)))) := by
  let f (y : Cell Q Γ) := fun x : c.X => Tape.test (A:=Cell Q Γ) (r:=r x) (decide (v=y))
  have bit (s : Option Q) :
      Out c (slots (Cell Q Γ) r)
        (fun x => f (M.letter (((w x).get? (i x)).getD false),s) x) := by
    have e := Out.ite (f:=f (M.letter true,s)) (g:=f (M.letter false,s)) (h.nth j)
      (test _ a _) (test _ a _)
    refine Can.eq e (fun x => ?_)
    dsimp only
    cases ((w x).get? (i x)).getD false <;> rfl
  have e := Out.ite (g:=f (M.blank,some M.start)) (TapeWord.positive (Num.length h))
    (Out.ite (TapeWord.positive j) (bit none) (bit (some M.start))) (test _ a _)
  refine Can.eq e (fun x => ?_)
  dsimp only [initialCell]
  cases decide (0<(w x).length) <;> cases decide (0<i x) <;> rfl

theorem initial_word (a : Num c r) (p : ∀ x, 0<r x) (h : Can c w) (v : Cell Q Γ) :
    Out c (slots (Cell Q Γ) r) (fun x =>
      TurnOrder.Challenge.Tape.word (addr false true) (r x) M.emptyCell
        (fun u => Tape.test (decide (v=u))) 0 (M.word (w x))) := by
  let l := fun x => TapeWord.lengthOf (w x)
  have k : Num c l := TapeWord.length_ok h
  have e := address (Cell Q Γ) (a.up l) (fun z => p z.1) k.index true
  have d := cell_test M (a.up l) k.index (h.up l) v
  have rows := Can.asc k (TapeWord.clause_ok e d)
  refine Can.eq (rows.cat (test (Cell Q Γ) a (decide (v=M.emptyCell)))) (fun x => ?_)
  exact (raw_input M (w x) (slots (Cell Q Γ) r x) (addr false true) (r x)
    (fun u => Tape.test (decide (v=u)))).symm

theorem init (a : Num c r) (p : ∀ x, 0<r x) (h : Can c w) :
    Out c (slots (Cell Q Γ) r) (fun x => (fromProgram M (w x)).init (r x)) := by
  refine (zero (Cell Q Γ) a p false).both ?_
  exact select (fromProgram M []) a false (fun x v =>
    TurnOrder.Challenge.Tape.word (addr false true) (r x) M.emptyCell
      (fun u => Tape.test (decide (v.c=u))) 0 (M.word (w x)))
    (fun v => initial_word M a p h v.c)

end Foundations.TwoColumn.Print
