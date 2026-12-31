import TapeCost
set_option autoImplicit false
namespace Foundations.TurnOrder.Challenge.Tape.Tests

/-- The only operation is to fill the next row with the chosen bit. -/
def gate (all : Bool) : Rule Bool Bool where
  blank := false
  beginLeft := false
  beginRight := false
  pushLeft := Bool.or
  pushRight := Bool.or
  final := id
  universal := fun _ => all
  next := fun _ _ _ _ _ b => b

theorem some_wins : ((gate false).input [] 0).Wins := by
  apply ((gate false).rows_any [] 0).mp
  exact .someBranch rfl true (.done rfl)

theorem all_loses : ¬ ((gate true).input [] 0).Wins := by
  let T := (gate true).game [] 0
  have no (s : Row Bool 0) (a : T.Accept s) (h : s = T.start) : False := by
    induction a with
    | done g =>
      rw [h] at g
      exact Bool.false_ne_true g
    | someBranch e _ _ _ => exact (Ne.symm Bool.false_ne_true) e
    | bothBranches _ _ ih => exact ih false rfl
  exact fun g => no _ (((gate true).rows_any [] 0).mpr g) rfl

/-- Only the terminal scan value is forged. It passes the goal but cannot
    be the encoding of a legal row, even at address width zero. -/
def forged : Tile Bool Bool := ⟨none,false,none,false,false,true,false⟩

def zero : Fin (2^0) := ⟨0,Nat.two_pow_pos _⟩

def fraud : Grid.Line ((gate false).k 0) 0 := fun j => (gate false).put j forged

theorem fabricated_total :
    ((gate false).arena [] 0).Goal fraud ∧
    ¬ ((gate false).arena [] 0).Legal ((gate false).address 0) fraud := by
  constructor
  · refine ⟨zero,?_⟩
    simp only [Rule.arena,Rule.lookup_eval,Rule.terminal,const_eval,id_eq]
    change (gate false).final ((gate false).get ((gate false).put zero forged)).total = true
    rw [Rule.get_put]
    rfl
  · intro h
    have p := (((gate false).legal_iff [] _).mp h).2 zero
    simp only [Rule.tiles,fraud,Rule.get_put] at p
    exact (Ne.symm Bool.false_ne_true) ((p.1.2.2.2 rfl).2)

/-- Every individual tile can pass its own tests with a different choice. -/
def splitRow : Row (Tile Bool Bool) 1 := fun i =>
  (gate false).decorate (fun _ => false) (i.val == 1) i

theorem incompatible_choices :
    (∀ j, (gate false).Cell j (splitRow j)) ∧
    ¬ (gate false).Normal splitRow ∧
    ¬ ∃ b, ∀ j, (gate false).evolve (splitRow j) false =
      (gate false).step (centers splitRow) b j := by
  let i : Fin (2^1) := ⟨0,by decide⟩
  let k : Fin (2^1) := ⟨1,by decide⟩
  refine ⟨fun j => ((gate false).normal_write (r:=1) (fun _ => false) (j.val == 1) j).1,?_,?_⟩
  · intro h
    exact Bool.false_ne_true (((h i).2 k rfl).2.2.2.2.2)
  · rintro ⟨b,h⟩
    have p : false = b := h i
    have q : true = b := h k
    exact Bool.false_ne_true (p.trans q.symm)

/-- Scrolling a truncated row no longer agrees with scrolling the word. -/
theorem scroll_overflow :
    (right ((gate false).start [false,true] 0) zero).getD false ≠
      (([false,true] : List Bool).get? 1).getD false :=
  Bool.false_ne_true

end Foundations.TurnOrder.Challenge.Tape.Tests
