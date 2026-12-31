import RowTree
set_option autoImplicit false
namespace Foundations.TurnOrder.Challenge.Tape

/-- P is a fixed finite set of scan states. The two passes never read the
    other pass. The total left pass selects the mode of the whole transition. -/
structure Rule (A P : Type) where
  blank : A
  beginLeft : P
  beginRight : P
  pushLeft : P → A → P
  pushRight : A → P → P
  final : P → Bool
  universal : P → Bool
  next : P → Option A → A → Option A → P → Bool → A

abbrev Row (A : Type) (r : Nat) := Fin (2^r) → A
variable {A P : Type} {r : Nat}

def left (s : Row A r) (j : Fin (2^r)) : Option A :=
  if h : 0 < j.val then some (s ⟨j.val-1,by omega⟩) else none

def right (s : Row A r) (j : Fin (2^r)) : Option A :=
  if h : j.val+1 < 2^r then some (s ⟨j.val+1,h⟩) else none

namespace Rule
variable (M : Rule A P)

def «prefix» (s : Row A r) : Nat → P
  | 0 => M.beginLeft
  | n+1 => M.pushLeft («prefix» s n) (s (Grid.col r n))

def suffix (s : Row A r) : Nat → P
  | 0 => M.beginRight
  | n+1 => M.pushRight (s (Grid.col r (2^r-1-n))) (suffix s n)

def start (xs : List A) (r : Nat) : Row A r :=
  fun j => (xs.get? j.val).getD M.blank

def step (s : Row A r) (b : Bool) : Row A r :=
  fun j => M.next (M.prefix s j.val) (left s j) (s j) (right s j)
    (M.suffix s (2^r-1-j.val)) b

def game (xs : List A) (r : Nat) : Alternating (Row A r) where
  start := M.start xs r
  final := fun s => M.final (M.prefix s (2^r)) = true
  universal := fun s => M.universal (M.prefix s (2^r))
  next := M.step

end Rule
end Foundations.TurnOrder.Challenge.Tape

namespace Foundations.TurnOrder.Challenge.Tape
open Tableau
instance optionEnum {A : Type} [Enum A] : Enum (Option A) where
  vals := none :: Enum.vals.map some
  all := by
    intro a
    cases a with
    | none => exact .head _
    | some a => exact .tail _ (List.mem_map.mpr ⟨a,Enum.all a,rfl⟩)
end Foundations.TurnOrder.Challenge.Tape
