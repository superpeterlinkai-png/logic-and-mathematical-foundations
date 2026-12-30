import CellSearchLocal

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.Savitch
open Breakpoint Bits Stack Front
variable {k : Nat}

/-- Delimit only the fields of the current frame. The saved stack is an
    unescaped suffix, so another push costs O(k), independent of its depth. -/
def frameWord (right : Bool) (d u v z rest : Word) :=
  right::pair d (pair u (pair v (pair z rest)))

def pending : List (Wait k) → Word
  | [] => []
  | r::l => frameWord r.right (bars r.depth.val) (encode r.x) (encode r.y) (encode r.z) (pending l)

/-- A nonzero count i+1 is represented by a presence bit followed by
    the candidate with index i. The empty string means exhausted. -/
def indexCode : Fin (2^k+1) → Word
  | ⟨0,_⟩ => []
  | ⟨i+1,h⟩ => true::encode (w:=k) ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem indexCode_size (i : Fin (2^k+1)) : (indexCode i).length ≤ k+1 := by
  rcases i with ⟨i,h⟩
  cases i <;> simp [indexCode,Bits.length]

theorem indexCode_top (k : Nat) : indexCode (Fin.last (2^k)) = true::bars k := by
  have e : Fin.last (2^k) = (⟨value (bars k)+1,by rw [Binary.bars_value];omega⟩ :
      Fin (2^k+1)) := Fin.ext (Binary.bars_value k).symm
  rw [e,indexCode]
  exact congrArg (List.cons true) (Binary.top_encode k)

def retry (z : Word) : Word := if isZero z then [] else true::decrement z

theorem retry_eq (z : Vertex k) :
    retry (encode z) = indexCode (k:=k) ⟨z.val,Nat.lt_succ_of_lt z.isLt⟩ := by
  rcases z with ⟨i,h⟩
  rw [retry]
  cases i with
  | zero => rw [if_pos ((isZero_encode (w:=k) ⟨0,h⟩).mpr rfl),indexCode]
  | succ i =>
    rw [if_neg (fun e => Nat.succ_ne_zero i ((isZero_encode (w:=k) ⟨i+1,h⟩).mp e)),decrement_encode,indexCode]
    rfl

def activeWord (looping : Bool) (d u v c rest : Word) :=
  true::looping::pair d (pair u (pair v (pair c rest)))

def retWord (b : Bool) (rest : Word) := false::b::rest

def code : State k → Word
  | (.call d x y,l) => activeWord false (bars d.val) (encode x) (encode y) [] (pending l)
  | (.loop d x y c,l) => activeWord true (bars d.val) (encode x) (encode y) (indexCode c) (pending l)
  | (.ret b,l) => retWord b (pending l)

theorem saved_size (l : List (Wait k)) : (pending l).length ≤ l.length*(8*k+5) := by
  induction l with
  | nil => simp [pending]
  | cons r l ih =>
    have le := r.depth.isLt
    simp only [pending,frameWord,List.length_cons,pair_length,bars_len,Bits.length]
    rw [Nat.succ_mul l.length]
    omega

def limit (k : Nat) := (k+2)*(8*k+8)

theorem live_size (t : Bool) (d : Fin (k+1)) (x y : Vertex k)
    (c : Word) (l : List (Wait k)) (hc : c.length ≤ k+1) (hl : l.length ≤ k) :
    (activeWord t (bars d.val) (encode x) (encode y) c (pending l)).length ≤ limit k := by
  have h := Nat.le_trans (saved_size l) (Nat.mul_le_mul hl (show 8*k+5 ≤ 8*k+8 by omega))
  have u := d.isLt
  simp only [activeWord,List.length_cons,pair_length,bars_len,Bits.length,limit,Nat.add_mul]
  omega

theorem code_size (s : State k) (h : s.2.length ≤ k) : (code s).length ≤ limit k := by
  obtain ⟨q,l⟩ := s
  change l.length ≤ k at h
  cases q with
  | call => exact live_size _ _ _ _ _ l (Nat.zero_le _) h
  | loop => exact live_size _ _ _ _ _ l (indexCode_size _) h
  | ret =>
    have u := Nat.le_trans (saved_size l) (Nat.mul_le_mul h (show 8*k+5 ≤ 8*k+8 by omega))
    simp only [code,retWord,List.length_cons,limit,Nat.add_mul]
    omega

/-- The step tags are the flags read by the reusable loop driver. -/
def emit (a : Word) (D : Search (Vertex k)) [DecidableRel D.edge] (s : State k) : Word :=
  match s with
  | (.ret b,[]) => [false,b]
  | _ => true::pair a (code (step D s))

def callNext (atEdge : Bool) (d u v width rest : Word) :=
  if d.isEmpty then retWord atEdge rest
  else activeWord true (d.drop 1) u v (true::width) rest

def loopNext (d u v c rest : Word) :=
  if c.isEmpty then retWord false rest
  else activeWord false d u (c.drop 1) [] (frameWord false d u v (c.drop 1) rest)

def backNext (b right : Bool) (d u v z rest : Word) :=
  if b then
    if right then retWord true rest
    else activeWord false d z v [] (frameWord true d u v z rest)
  else activeWord true d u v (retry z) rest

variable (D : Search (Vertex k)) [DecidableRel D.edge]
variable (a : Word) (l : List (Wait k)) (d : Fin (k+1)) (x y : Vertex k)

theorem call_step : emit a D (.call d x y,l) =
    true::pair a (callNext (decide (x=y ∨ D.edge x y))
      (bars d.val) (encode x) (encode y) (bars k) (pending l)) := by
  rcases d with ⟨j,h⟩
  cases j with
  | zero => rfl
  | succ j => simp only [emit,step,code,indexCode_top];rfl

theorem loop_step (c : Fin (2^k+1)) : emit a D (.loop d x y c,l) =
    true::pair a (loopNext (bars d.val) (encode x) (encode y) (indexCode c) (pending l)) := by
  rcases c with ⟨j,h⟩
  cases j <;> rfl

theorem back_step (b : Bool) (r : Wait k) : emit a D (.ret b,r::l) =
    true::pair a (backNext b r.right (bars r.depth.val) (encode r.x) (encode r.y)
      (encode r.z) (pending l)) := by
  cases b with
  | false => simp only [emit,step,code,backNext,Bool.false_eq_true,if_false,retry_eq]
  | true => cases r with
    | mk d u v z t => cases t <;> rfl

end Foundations.Machine.Bounded.Savitch
