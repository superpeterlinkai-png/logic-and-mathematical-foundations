import TapeSyntax
import TapeRows
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TurnOrder.Challenge.Tape
open Expr Tableau Grid Arena
namespace Rule
variable {A P B : Type} {r : Nat} (M : Rule A P)

def vacant : Tile A P :=
  ⟨none,M.blank,none,M.beginLeft,M.beginRight,M.beginLeft,false⟩

variable [Enum A] [Enum P]

def symbols (_M : Rule A P) : List (Tile A P) := Enum.vals
def k (r : Nat) := r + (M.symbols.length + 1)
abbrev Bit (r : Nat) := Fin (M.k r)
def aux (r : Nat) : M.Bit r := Fin.natAdd r (Fin.last _)
def position (j : Fin r) : M.Bit r := j.castAdd _
def address (r n : Nat) : M.Bit r :=
  if h : n < r then M.position ⟨n,h⟩ else M.aux r
def slot (r : Nat) (i : Fin M.symbols.length) : M.Bit r := Fin.natAdd r i.castSucc

def put (j : Fin (2^r)) (t : Tile A P) : M.Bit r → Prop :=
  Fin.addCases (motive := fun _ => Prop) (fun b => Binary.bit j.val b.val)
    (Fin.lastCases (motive := fun _ => Prop) False (fun i => M.symbols.get i = t))

noncomputable def get (v : M.Bit r → Prop) : Tile A P :=
  readTable M.vacant M.symbols (fun i => v (M.slot r i))

theorem get_put (j : Fin (2^r)) (t : Tile A P) : M.get (M.put j t) = t := by
  simp only [get,put,slot,Fin.addCases_right,Fin.lastCases_castSucc]
  exact read_code _ (Enum.all _)

theorem put_address (j : Fin (2^r)) (t : Tile A P) (b : Nat) (h : b < r) :
    M.put j t (M.address r b) ↔ Binary.bit j.val b := by
  rw [address,dif_pos h,position,put,Fin.addCases_left]

def lookup (r : Nat) (idx : M.Bit r → B) (f : Tile A P → Expr B) : Expr B :=
  table M.vacant f M.symbols (fun i => idx (M.slot r i))

theorem lookup_eval (idx : M.Bit r → B) (f : Tile A P → Expr B) (v : B → Prop) :
    (M.lookup r idx f).eval v ↔ (f (M.get (fun i => v (idx i)))).eval v :=
  table_eval _ _ _ _ _

def terminal (r : Nat) (t : Tile A P) : Expr (M.Bit r) :=
  constE (M.aux r) (M.final t.total)

variable [DecidableEq A] [DecidableEq P]

instance endsDec (t : Tile A P) : Decidable (M.Ends t) := by unfold Ends; infer_instance
instance sideDec (t u : Tile A P) : Decidable (M.Side t u) := by unfold Side; infer_instance

def checkCell (r : Nat) (t : Tile A P) : Expr (M.Bit r) :=
  .both (lit (addr (M.address r) 0 r) (Decidable.decide (t.prev = none)))
    (.both (lit (ones (M.address r) r) (Decidable.decide (t.after = none)))
      (constE (M.aux r) (Decidable.decide (M.Ends t))))

def checkInitial (r : Nat) (a : A) : Expr (M.Bit r) :=
  M.lookup r id (fun t => constE (M.aux r) (Decidable.decide (t.here = a)))

def checkSide (r : Nat) (t u : Tile A P) : Expr (M.Bit r ⊕ M.Bit r) :=
  constE (.inl (M.aux r)) (Decidable.decide (M.Side t u))

def checkStep (r : Nat) (t u : Tile A P) : Expr (M.Bit r ⊕ M.Bit r ⊕ Fin 1) :=
  condE (.atom (.inr (.inr 0)))
    (constE (.inl (M.aux r)) (Decidable.decide (u.here = M.evolve t true)))
    (constE (.inl (M.aux r)) (Decidable.decide (u.here = M.evolve t false)))

def arena (xs : List A) (r : Nat) : Arena (M.k r) 1 where
  initial := word (M.address r) r M.blank (M.checkInitial r) 0 xs
  cell := M.lookup r id (M.checkCell r)
  across := M.lookup r Sum.inl (fun t => M.lookup r Sum.inr (M.checkSide r t))
  update := M.lookup r Sum.inl (fun t => M.lookup r (fun i => .inr (.inl i)) (M.checkStep r t))
  target := M.lookup r id (M.terminal r)

def input (xs : List A) (r : Nat) : Input (M.k r) 1 r where
  arena := M.arena xs r
  filler := M.aux r
  address := M.position

theorem check_cell (j : Fin (2^r)) (v : M.Bit r → Prop) (t : Tile A P)
    (h : ∀ b, b < r → (v (M.address r b) ↔ Binary.bit j.val b)) :
    (M.checkCell r t).eval v ↔ M.Cell j t := by
  have g := ones_eval v (M.address r) j.val h
  rw [Nat.mod_eq_of_lt j.isLt] at g
  rw [checkCell,eval,eval,lit_eval,lit_eval,g,const_eval,addr_eval _ _ _ _ h,
    Nat.mod_eq_of_lt j.isLt,Nat.zero_mod,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact Iff.rfl

theorem check_initial (a : A) (v : M.Bit r → Prop) :
    (M.checkInitial r a).eval v ↔ (M.get v).here = a := by
  rw [checkInitial,lookup_eval,const_eval,decide_eq_true_eq]
  exact Iff.rfl

theorem check_side (t u : Tile A P) (v w : M.Bit r → Prop) :
    (M.checkSide r t u).eval (join v w) ↔ M.Side t u := by
  rw [checkSide,const_eval,decide_eq_true_eq]

theorem check_step (t u : Tile A P) (v w : M.Bit r → Prop) (b : Fin 1 → Prop) :
    (M.checkStep r t u).eval (join v (join w b)) ↔
      u.here = M.evolve t (Alternating.bit b) := by
  simp only [checkStep,cond_eval,eval,join,const_eval,decide_eq_true_eq,Alternating.bit]
  by_cases e : b 0 <;> simp [e]

noncomputable def tiles (z : Line (M.k r) r) : Row (Tile A P) r := fun i => M.get (z i)
noncomputable def state (z : Line (M.k r) r) := centers (M.tiles z)
noncomputable def action (z : Line (M.k r) r) := Alternating.choose (branch (M.tiles z))
noncomputable def write (s : Row A r) (b : Fin 1 → Prop) : Line (M.k r) r :=
  fun j => M.put j (M.decorate s (Alternating.bit b) j)

theorem read_write (s : Row A r) (b : Fin 1 → Prop) :
    M.tiles (M.write s b) = M.decorate s (Alternating.bit b) := by
  funext j
  exact M.get_put _ _

theorem decode (s : Row A r) (b : Fin 1 → Prop) : M.state (M.write s b) = s := by
  rw [state,read_write]
  rfl

theorem act (s : Row A r) (b : Fin 1 → Prop) : M.action (M.write s b) = b := by
  rw [action,read_write]
  funext i
  have e : i = 0 := Fin.ext (by omega)
  rw [e]
  apply propext
  change Alternating.bit b = true ↔ b 0
  simp [Alternating.bit]

variable (xs : List A)
theorem legal_iff (z : Line (M.k r) r) :
    (M.arena xs r).Legal (M.address r) z ↔
      (∀ j b, b < r → (z j (M.address r b) ↔ Binary.bit j.val b)) ∧ M.Normal (M.tiles z) := by
  have side (i j : Fin (2^r)) : (M.arena xs r).across.eval (join (z i) (z j)) ↔
      M.Side (M.tiles z i) (M.tiles z j) := by
    simp only [arena,lookup_eval]
    exact M.check_side _ _ _ _
  have cell (j : Fin (2^r)) (h : ∀ b, b < r → (z j (M.address r b) ↔ Binary.bit j.val b)) :
      (M.arena xs r).cell.eval (z j) ↔ M.Cell j (M.tiles z j) := by
    simp only [arena,lookup_eval]
    exact M.check_cell _ _ _ h
  constructor
  · intro g
    exact ⟨fun j => (g j).1,fun j =>
      ⟨(cell j (g j).1).mp (g j).2.1,fun i e => (side j i).mp ((g j).2.2 i e)⟩⟩
  · rintro ⟨a,g⟩ j
    exact ⟨a j,(cell j (a j)).mpr (g j).1,fun i e => (side j i).mpr ((g j).2 i e)⟩

theorem legal (s : Row A r) (b : Fin 1 → Prop) :
    (M.arena xs r).Legal (M.address r) (M.write s b) := by
  apply (M.legal_iff xs _).mpr
  rw [read_write]
  exact ⟨fun j => M.put_address j _,M.normal_write _ _⟩

theorem initial_any (z : Line (M.k r) r)
    (h : (M.arena xs r).Legal (M.address r) z) :
    (M.arena xs r).Initial z ↔ M.state z = M.start xs r := by
  have p (j : Fin (2^r)) : (M.arena xs r).initial.eval (z j) ↔ M.state z j = M.start xs r j := by
    have f := word_eval (z j) (M.address r) M.blank (M.checkInitial r) 0 j.val xs
      (h j).1 (Nat.zero_le _) j.isLt
    rw [Nat.sub_zero,check_initial] at f
    exact f
  exact ⟨fun g => funext fun j => (p j).mp (g j),fun g j => (p j).mpr (congrFun g j)⟩

theorem initial (_fits : xs.length ≤ 2^r) (z : Line (M.k r) r)
    (h : (M.arena xs r).Legal (M.address r) z) :
    (M.arena xs r).Initial z ↔ M.state z = M.start xs r :=
  M.initial_any xs z h

theorem goal (z : Line (M.k r) r) (h : (M.arena xs r).Legal (M.address r) z) :
    (M.arena xs r).Goal z ↔ (M.game xs r).final (M.state z) := by
  have p (j : Fin (2^r)) : (M.arena xs r).target.eval (z j) ↔
      (M.game xs r).final (M.state z) := by
    simp only [arena,lookup_eval,terminal,const_eval]
    change M.final (M.tiles z j).total = true ↔ M.final (M.prefix (M.state z) (2^r)) = true
    rw [total_eq ((M.legal_iff xs z).mp h).2]
    exact Iff.rfl
  exact ⟨fun ⟨j,g⟩ => (p j).mp g,fun g => ⟨⟨0,Nat.two_pow_pos _⟩,(p _).mpr g⟩⟩

theorem move (x z : Line (M.k r) r) (b : Fin 1 → Prop)
    (h : (M.arena xs r).Legal (M.address r) x) :
    (M.arena xs r).Move x z b ↔ M.state z = (M.game xs r).machine.step (M.state x) (M.action x) b := by
  have p (j : Fin (2^r)) : (M.arena xs r).update.eval (join (x j) (join (z j) b)) ↔
      M.state z j = (M.game xs r).machine.step (M.state x) (M.action x) b j := by
    simp only [arena,lookup_eval]
    refine (M.check_step (M.tiles x j) (M.tiles z j) (x j) (z j) b).trans ?_
    rw [evolves ((M.legal_iff xs x).mp h).2]
    simp only [Alternating.machine,action,Alternating.bit_choose]
    exact Iff.rfl
  exact ⟨fun g => funext fun j => (p j).mp (g j),fun g j => (p j).mpr (congrFun g j)⟩

noncomputable def present (r : Nat) :
    Presentation (M.game xs r).machine (M.input xs r) where
  state := M.state
  action := M.action
  write := M.write
  legal := M.legal xs
  decode := M.decode
  act := M.act
  initial := M.initial_any xs
  goal := M.goal xs
  move := fun x z u h _ => M.move xs x z u h

theorem rows_any (r : Nat) :
    (M.game xs r).Accept (M.start xs r) ↔ (M.input xs r).Wins :=
  (M.game xs r).rows (M.present xs r)

noncomputable def presentation (r : Nat) (_fits : xs.length ≤ 2^r) :
    Presentation (M.game xs r).machine (M.input xs r) :=
  M.present xs r

theorem rows (r : Nat) (fits : xs.length ≤ 2^r) :
    (M.game xs r).Accept (M.start xs r) ↔ (M.input xs r).Wins :=
  (M.game xs r).rows (M.presentation xs r fits)

end Rule
end Foundations.TurnOrder.Challenge.Tape
