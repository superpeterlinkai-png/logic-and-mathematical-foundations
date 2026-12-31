import RetainSingle
set_option autoImplicit false
namespace Foundations.Machine.Single
open Tableau Alternation
attribute [local instance] Enum.eqDec
variable {I Q : Type}

def action (j : Nat) (t : Nat → Symbol I) (a : State I Q × Symbol I × Direction) :
    Whole I Q := ⟨a.1,shift j a.2.2,fun i => if j=i then a.2.1 else t i⟩

theorem right_cells (d : Data I) (r : Changes I) (j : Nat) :
    (fun k => if j=k then written d r j else rightTape d r j k) = rightTape d r (j+1) := by
  funext k
  by_cases e : j=k
  · subst k;rw [if_pos rfl,rightTape,if_pos (Nat.lt_succ_self _)]
  · simp only [if_neg e,rightTape,show k<j+1 ↔ k<j by omega]

theorem turn_cells {d : Data I} {j : Nat} (r : Changes I) (h : Fits d j) :
    rightTape d r (j+1) = leftTape d r j := by
  funext k
  rw [rightTape,leftTape]
  by_cases e : k≤j
  · rw [if_pos e,if_pos (by omega : k<j+1)]
  · rw [if_neg e,if_neg (by omega : ¬k<j+1),
      (empty_iff ..).mpr (h.larger (by omega : j ≤ k)),
      (empty_iff ..).mpr ((h.edited r).larger (by omega : j+1 ≤ k))]

theorem left_cells (d : Data I) (r : Changes I) (j : Nat) :
    (fun k => if j+1=k then (false,col (update r d) (j+1)) else leftTape d r (j+1) k) =
      leftTape d r j := by
  funext k
  by_cases e : j+1=k
  · subst k;rw [if_pos rfl,leftTape,if_neg (by omega : ¬j+1≤j)]
  · simp only [if_neg e,leftTape,show k≤j+1 ↔ k≤j by omega]

theorem final_cells (d : Data I) (r : Changes I) :
    (fun k => if 0=k then (false,col (update r d) 0) else leftTape d r 0 k) =
      (fun k => (false,col (update r d) k)) := by
  funext k;cases k with
  | zero => rfl
  | succ k => rw [if_neg (by omega : 0≠k+1),leftTape,if_neg (by omega : ¬k+1≤0)]

variable [Enum I] [DecidableEq I]

def forwardStep (q : Q) (d : Data I) (r : Changes I) (j : Nat) :=
  action j (rightTape d r j) (send q r (before d r j) (decide (j=0)) (col d j))

theorem forward_eq (q : Q) (d : Data I) (r : Changes I) (j : Nat) :
    forwardStep q d r j =
      if col d j=noneAt then inward q d r j else outward q d r (j+1) := by
  unfold forwardStep send
  dsimp only
  by_cases e : col d j=noneAt
  · rw [if_pos e,if_pos e]
    have h := (empty_iff ..).mp e
    unfold inward
    rw [blank_after h]
    exact congrArg (Config.mk _ _) ((right_cells d r j).trans (turn_cells r h))
  · rw [if_neg e,if_neg e]
    exact congrArg (Config.mk _ _) (right_cells d r j)

variable [Enum Q] (P : Stacks I Q) (q₀ : Q) (src out : I)
local notation "M" => compile P q₀ src out

theorem initial_step (q : Q) (d : Data I) (e : P.halt q = false) :
    let z := P.delta q (col d 0)
    (M).step (encode q d) = forwardStep z.1 d z.2 0 := by
  intro z
  change action 0 (fun k => (false,col d k))
    (if P.halt q then ((q,Phase.done,fun _ => Op.keep,col d 0),(false,col d 0),Direction.stay)
      else send z.1 z.2 (fun i => pending (z.2 i)) true (col d 0)) = _
  rw [e];rfl

theorem right_step (q : Q) (d : Data I) (r : Changes I) (j : Nat) (pos : 0<j) :
    (M).step (outward q d r j) = forwardStep q d r j := by
  change action j (rightTape d r j)
    (send q r (before d r j) false (rightTape d r j j).2) = _
  have h : rightTape d r j j = (false,col d j) := if_neg (Nat.lt_irrefl _)
  rw [h,forwardStep,decide_eq_false (by omega : ¬j=0)]

theorem inward_step (q : Q) (d : Data I) (r : Changes I) (j : Nat) :
    (M).step (inward q d r (j+1)) = inward q d r j := by
  let k := j+1
  change action k (leftTape d r k) (receive q r (partialCol d r (k+1)) (leftTape d r k k)) = _
  have h : leftTape d r k k = written d r k := if_pos (Nat.le_refl k)
  rw [h,receive]
  dsimp only [written,k]
  rw [decide_eq_false (by omega : ¬j+1=0),column_update]
  exact congrArg (Config.mk _ _) (left_cells d r j)

theorem final_step (q : Q) (d : Data I) (r : Changes I) :
    (M).step (inward q d r 0) = encode q (update r d) := by
  change action 0 (leftTape d r 0) (receive q r (partialCol d r (0+1)) (leftTape d r 0 0)) = _
  have h : leftTape d r 0 0 = written d r 0 := if_pos (Nat.le_refl _)
  rw [h,receive]
  dsimp only [written]
  rw [column_update]
  exact congrArg (Config.mk _ _) (final_cells d r)

end Foundations.Machine.Single
