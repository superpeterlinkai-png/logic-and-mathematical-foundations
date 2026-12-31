import TwoColumnSharp
import PrintResult

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.PrintLower
open Recall Blocks Poly
variable {c : Ctx} {p : c.X → BForm} {n : c.X → Nat}

/-- Plain one-letter output uses one next tag per tick. -/
theorem raw_adv (k : Nat) (f : BForm) :
    raw (adv k f) = copies k (BitSyntax.unary 4 []) ++ raw f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,List.append_assoc,← ih]
    rfl

theorem Raw.adv (a : Raw c p) (u : Num c n) : Raw c (fun x => Blocks.adv (n x) (p x)) :=
  Can.eq (((Can.lit c (BitSyntax.unary 4 [])).repeat u).cat a)
    (fun x => (raw_adv (n x) (p x)).symm)

theorem Raw.always (a : Raw c p) : Raw c (fun x => Blocks.always (p x)) :=
  (a.neg.untilF (Raw.lit c truth)).neg

theorem raw_all (k : Nat) (f : Fin k → BForm) :
    raw (allFin k f) = Front.concat (fun i => BitSyntax.unary 2 [] ++ raw (f i))
      (BitSyntax.agentsList k) ++ raw truth := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [allFin,raw_conj,BitSyntax.agentsList,Front.concat,concat_map,ih]
    simp only [List.append_assoc]

theorem Raw.all (u : Num c n) (f : ∀ x, Fin (n x) → BForm)
    (a : Raw (child c n) (fun z => f z.1 z.2)) :
    Raw c (fun x => allFin (n x) (f x)) :=
  Can.eq ((Can.desc u ((Can.lit _ (BitSyntax.unary 2 [])).cat a)).cat
    (Can.lit _ (raw truth))) (fun x => (raw_all (n x) (f x)).symm)

end Foundations.Machine.PrintLower

namespace Foundations.TwoColumn.Print
open Machine Machine.Poly Machine.PrintLower TurnOrder.Challenge
variable {c : Ctx} {n : c.X → Nat} {A : Type}
variable {T : c.X → Type} {pos : ∀ x, T x → Nat} {f g h : ∀ x, Expr (T x)}

/-- The variable alphabet is addressed directly in the one-letter formula. -/
def Out (c : Ctx) {T : c.X → Type} (pos : ∀ x, T x → Nat) (f : ∀ x, Expr (T x)) :=
  Raw c (fun x => emit (pos x) (f x))

theorem Out.atom (j : ∀ x, T x) (a : Num c (fun x => pos x (j x))) :
    Out c pos (fun x => .atom (j x)) := (Raw.lit c (.atom 0)).adv a

theorem Out.neg (a : Out c pos f) : Out c pos (fun x => .neg (f x)) := Raw.neg a

theorem Out.both (a : Out c pos f) (b : Out c pos g) :
    Out c pos (fun x => .both (f x) (g x)) := Raw.conj a b

theorem Out.iffE (a : Out c pos f) (b : Out c pos g) :
    Out c pos (fun x => TwoColumn.iffE (f x) (g x)) :=
  (a.both b.neg).neg.both (b.both a.neg).neg

theorem Out.orE (a : Out c pos f) (b : Out c pos g) :
    Out c pos (fun x => TwoColumn.orE (f x) (g x)) := (a.neg.both b.neg).neg

theorem Out.cond (a : Out c pos f) (b : Out c pos g) (d : Out c pos h) :
    Out c pos (fun x => TurnOrder.Challenge.Tape.condE (f x) (g x) (h x)) :=
  (a.both b.neg).neg.both (a.neg.both d.neg).neg

theorem Out.ite {b : c.X → Bool} (e : Bit c b) (a : Out c pos f) (d : Out c pos g) :
    Out c pos (fun x => if b x then f x else g x) := by
  refine Can.eq (e.ite (f:=fun x => raw (emit (pos x) (f x)))
    (g:=fun x => raw (emit (pos x) (g x))) a d) ?_
  intro x
  dsimp only
  cases b x <;> rfl

theorem Out.litBit (a : Out c pos f) {b : c.X → Bool} (e : Bit c b) :
    Out c pos (fun x => TurnOrder.Challenge.Tape.lit (f x) (b x)) := a.ite e a.neg

theorem Out.constE {j : ∀ x, T x} (a : Out c pos (fun x => .atom (j x))) (b : Bool) :
    Out c pos (fun x => TurnOrder.Challenge.Tape.constE (j x) b) :=
  (a.both a.neg).neg.litBit (.const c b)

theorem Out.table (d : A) (body : ∀ x, A → Expr (T x))
    (a : ∀ u, Out c pos (fun x => body x u)) (xs : List A)
    (idx : ∀ x, Fin xs.length → T x)
    (symbol : ∀ j, Out c pos (fun x => .atom (idx x j))) :
    Out c pos (fun x => TurnOrder.Challenge.Tape.table d (body x) xs (idx x)) := by
  induction xs with
  | nil => exact a d
  | cons u xs ih =>
    exact (symbol ⟨0,Nat.succ_pos _⟩).cond (a u)
      (ih (fun x j => idx x j.succ) (fun j => symbol j.succ))

theorem Out.every [∀ x, Inhabited (T x)] (body : ∀ x, A → Expr (T x))
    (a : ∀ u, Out c pos (fun x => body x u)) (xs : List A)
    (d : Out c pos (fun _ => .atom default)) :
    Out c pos (fun x => TwoColumn.every (body x) xs) := by
  induction xs with
  | nil => exact d.constE true
  | cons u _ ih => exact (a u).both ih

theorem raw_every {U V : Type} [Inhabited V] (p : V → Nat) (body : U → Expr V) (xs : List U) :
    raw (emit p (every body xs)) =
      Front.concat (fun j => BitSyntax.unary 2 [] ++ raw (emit p (body j))) xs ++
        raw (emit p (TurnOrder.Challenge.Tape.constE default true)) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [every,emit,raw_conj,ih,Front.concat]
    simp only [List.append_assoc]

/-- The enumeration in allE is descending and ends in a constant test. -/
theorem Out.finite [∀ x, Inhabited (T x)] (u : Num c n)
    (body : ∀ x, Fin (n x) → Expr (T x))
    (a : Out (child c n) (fun z => pos z.1) (fun z => body z.1 z.2))
    (d : Out c pos (fun _ => .atom default)) :
    Out c pos (fun x => allE (body x)) :=
  Can.eq ((Can.desc u ((Can.lit _ (BitSyntax.unary 2 [])).cat a)).cat (d.constE true))
    (fun x => (raw_every (pos x) (body x) (BitSyntax.agentsList (n x))).symm)

/-- A left-associated tree has a row of conjunction tags, then the base,
    then its entries in ascending order. -/
theorem Out.accumulate (u : Num c n)
    (body : ∀ x, Nat → Expr (T x)) (w : ∀ x, Nat → Expr (T x))
    (step : ∀ x j, w x (j+1)=.both (w x j) (body x j))
    (base : Out c pos (fun x => w x 0))
    (each : Out (child c n) (fun z => pos z.1) (fun z => body z.1 z.2.val)) :
    Out c pos (fun x => w x (n x)) := by
  refine prefix_fold (BitSyntax.unary 2 []) (fun x j => raw (emit (pos x) (w x j)))
    (fun x j => raw (emit (pos x) (body x j))) u base each ?_
  intro x j _
  dsimp only
  rw [step,emit,raw_conj]

end Foundations.TwoColumn.Print
