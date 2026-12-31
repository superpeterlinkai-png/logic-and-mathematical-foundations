import MachineSize
set_option autoImplicit false

namespace Foundations.Machine
open Tableau LocalCost.Storage
variable {A I Q : Type}

/-- Materialise one finite tuple for evaluation in Lean. The transition
    count continues to be defined by TM.step. -/
def snapshot [Enum I] (f : I → A) :=
  Enum.vals.map (fun i => (i,f i))

theorem snapshot_eq [Enum I] [DecidableEq I] [Inhabited A] (f : I → A) :
    decode (snapshot f) = f := by
  funext i
  have aux : ∀ l : List I, i ∈ l → decode (l.map (fun j => (j,f j))) i = f i := by
    intro l
    induction l with
    | nil => intro e;cases e
    | cons j l ih =>
      intro e
      rw [List.map_cons,decode]
      split
      · rename_i h;rw [h]
      · rename_i h;exact ih ((List.mem_cons.mp e).resolve_left h)
  exact aux _ (Enum.all i)

variable [Enum I] [DecidableEq I] [Enum Q] (P : Stacks I Q)

abbrev Cache (I Q : Type) := Q × List (I × Word)

def freeze (x : Q × Data I) : Cache I Q := (x.1,snapshot x.2)

def thaw (x : Cache I Q) : Q × Data I := (x.1,decode x.2)

def advance (x : Cache I Q) : Cache I Q := freeze (P.step (thaw x))

theorem thaw_freeze (x : Q × Data I) : thaw (freeze x) = x := by
  simp only [freeze,thaw,snapshot_eq]

theorem advance_eq (n : Nat) (x : Q × Data I) :
    iter (advance P) n (freeze x) = freeze (iter P.step n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter,advance,thaw_freeze,ih,iter]

def evaluate (n : Nat) (x : Q × Data I) :=
  Stacks.lift (thaw (iter (advance P) n (freeze x)))

theorem evaluate_eq (n : Nat) (x : Q × Data I) :
    evaluate P n x = iter P.compile.step (2*n) (Stacks.lift x) := by
  rw [evaluate,advance_eq,thaw_freeze,Stacks.simulation]

end Foundations.Machine
