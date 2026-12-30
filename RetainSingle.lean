import MachineCmd
import AlternationProgram
set_option autoImplicit false
namespace Foundations.Machine.Single
open Tableau Alternation
variable {I Q : Type}

inductive Phase where
  | start | right | left | done
  deriving DecidableEq

instance phases : Enum Phase :=
  ⟨[.start,.right,.left,.done],fun p => by cases p <;> simp⟩

instance ops : Enum Op :=
  ⟨[.keep,.pop,.push false,.push true],by
    intro a;cases a with
    | push b => cases b <;> simp
    | _ => simp⟩

instance opDefault : Inhabited Op := ⟨.keep⟩
attribute [local instance] Enum.eqDec

abbrev Changes (I : Type) := I → Op
abbrev State (I Q : Type) := Q × Phase × Changes I × View I
abbrev Symbol (I : Type) := Bool × View I
abbrev Whole (I Q : Type) := Config (State I Q) (Symbol I)

def noneAt : View I := fun _ => none

def ready (q : Q) : State I Q := (q,.start,fun _ => .keep,noneAt)

def col (d : Data I) (k : Nat) : View I := fun i => (d i).get? k

def Fits (d : Data I) (n : Nat) := ∀ i, (d i).length ≤ n

theorem empty_iff (d : Data I) (n : Nat) : col d n = noneAt ↔ Fits d n :=
  ⟨fun e i => List.get?_eq_none.mp (congrFun e i),fun h => funext fun i => List.get?_len_le (h i)⟩

theorem Fits.larger {d : Data I} {n k : Nat} (h : Fits d n) (le : n ≤ k) : Fits d k :=
  fun i => Nat.le_trans (h i) le

theorem Fits.edited {d : Data I} {n : Nat} (h : Fits d n) (r : Changes I) :
    Fits (update r d) (n+1) := by
  intro i
  have e := h i
  unfold update
  cases r i <;> cases l : d i <;> rw [l] at e <;> simp [edit] at * <;> omega

theorem first_col (d : Data I) : col d 0 = view d := by
  funext i;unfold col view;cases d i <;> rfl

/-- On the rightward pass, pushes copy the preceding cell into this column.
    At zero the preceding column is replaced by the symbols to push. -/
def front (r : Changes I) (prev now : View I) : View I := fun i => match r i with
  | .push _ => prev i
  | _ => now i

/-- Pops copy the succeeding column on the return pass. -/
def rear (r : Changes I) (next now : View I) : View I := fun i => match r i with
  | .pop => next i
  | _ => now i

def before (d : Data I) (r : Changes I) : Nat → View I
  | 0 => fun i => pending (r i)
  | k+1 => col d k

def partialCol (d : Data I) (r : Changes I) (k : Nat) :=
  front r (before d r k) (col d k)

theorem blank_after {d : Data I} {k : Nat} (h : Fits d k) (r : Changes I) :
    partialCol d r (k+1) = noneAt := by
  change front r (col d k) (col d (k+1)) = _
  rw [(empty_iff ..).mpr h,(empty_iff ..).mpr (h.larger (Nat.le_succ k))]
  funext i;unfold front;cases r i <;> rfl

theorem column_update (d : Data I) (r : Changes I) (k : Nat) :
    rear r (partialCol d r (k+1)) (partialCol d r k) = col (update r d) k := by
  funext i
  cases k <;> simp only [rear,partialCol,front,before,update,col] <;>
    cases r i <;> cases d i <;> rfl

def written (d : Data I) (r : Changes I) (k : Nat) : Symbol I :=
  (decide (k=0),partialCol d r k)

def rightTape (d : Data I) (r : Changes I) (j k : Nat) : Symbol I :=
  if k<j then written d r k else (false,col d k)

def leftTape (d : Data I) (r : Changes I) (j k : Nat) : Symbol I :=
  if k≤j then written d r k else (false,col (update r d) k)

def encode (q : Q) (d : Data I) : Whole I Q :=
  ⟨ready q,0,fun k => (false,col d k)⟩

def inward (q : Q) (d : Data I) (r : Changes I) (j : Nat) : Whole I Q :=
  ⟨(q,.left,r,partialCol d r (j+1)),j,leftTape d r j⟩

def outward (q : Q) (d : Data I) (r : Changes I) (j : Nat) : Whole I Q :=
  ⟨(q,.right,r,before d r j),j,rightTape d r j⟩

def result (out : I) (s : State I Q) : Option Bool :=
  match s.2.1 with
  | .done => some ((s.2.2.2 out).getD false)
  | _ => none

variable [Enum I] [DecidableEq I] [Enum Q]

def send (q : Q) (r : Changes I) (prev : View I) (first : Bool) (x : View I) :
    State I Q × Symbol I × Direction :=
  let s := (first,front r prev x)
  if x = noneAt then ((q,.left,r,noneAt),s,.stay) else ((q,.right,r,x),s,.right)

def receive (q : Q) (r : Changes I) (next : View I) (x : Symbol I) :
    State I Q × Symbol I × Direction :=
  let s := (false,rear r next x.2)
  if x.1 then (ready q,s,.stay) else ((q,.left,r,x.2),s,.left)

def transition (P : Stacks I Q) (s : State I Q) (x : Symbol I) :
    State I Q × Symbol I × Direction :=
  match s.2.1 with
  | .start =>
    if P.halt s.1 then ((s.1,.done,s.2.2.1,x.2),x,.stay)
    else
      let z := P.delta s.1 x.2
      send z.1 z.2 (fun i => pending (z.2 i)) true x.2
  | .right => send s.1 s.2.2.1 s.2.2.2 false x.2
  | .left => receive s.1 s.2.2.1 s.2.2.2 x
  | .done => (s,x,.stay)

def compile (P : Stacks I Q) (q₀ : Q) (src out : I) : Program (State I Q) (Symbol I) where
  start := ready q₀
  blank := (false,noneAt)
  letter b := (false,fun i => if i=src then some b else none)
  answer := result out
  transition := transition P

end Foundations.Machine.Single
