import PrintFold
import RetainPrint
import FrontPolyDigits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame Alternation TurnOrder TurnOrder.Challenge

namespace TapeWord
variable {c : Ctx} {n k : Nat} {f g : c.X → Word}

/-- condE 的递归参数只出现一次，且恰好在末尾。 -/
def clause (a b : Word) : Word :=
  let C := BitSyntax.unary 2 []
  let N := BitSyntax.unary 1 []
  C ++ N ++ C ++ a ++ N ++ b ++ N ++ C ++ N ++ a ++ N

theorem split (p q z : Expr (Fin k)) :
    key (Arena.unary (m:=1) (Tape.condE p q z)) =
      clause (key (Arena.unary p)) (key (Arena.unary q)) ++ key (Arena.unary z) := by
  simp only [Arena.unary,Tape.condE,Expr.emit,key_neg,key_conj,clause,List.append_assoc]

theorem clause_ok (a : Can c f) (b : Can c g) : Can c (fun x => clause (f x) (g x)) :=
  let C := Can.lit c (BitSyntax.unary 2 [])
  let N := Can.lit c (BitSyntax.unary 1 [])
  (((((((((C.cat N).cat C).cat a).cat N).cat b).cat N).cat C).cat N).cat a).cat N

theorem first (g : Nat → Word) (j : Nat) :
    Front.concat (fun i : Fin (j+1) => g i.val) (ascList (j+1)) =
    g 0 ++ Front.concat (fun i : Fin j => g (i.val+1)) (ascList j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [increase g,ih,increase (fun i => g (i+1)),List.append_assoc]

def item (n r i : Nat) (v : Cases Bool n) : Word :=
  clause (key (Arena.unary (Tape.addr (Fixed.address n r) i r)))
    (key (Arena.unary (Fixed.initial r v)))

/-- 按自然数升序输出每个地址和该格的条件，最后只输出一次空白格。 -/
theorem serialize (r : Nat) (blank : Cases Bool n) (xs : List (Cases Bool n))
    (g : Nat → Cases Bool n) (j : Nat) (a : ∀ i, i<xs.length → xs.get? i=some (g (j+i))) :
    key (Arena.unary (m:=1)
      (Tape.word (Fixed.address n r) r blank (Fixed.initial r) j xs)) =
    Front.concat (fun i : Fin xs.length => item n r (j+i.val) (g (j+i.val))) (ascList xs.length)
      ++ key (Arena.unary (Fixed.initial r blank)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    have h : x=g j := Option.some.inj (a 0 (Nat.succ_pos _))
    have u (i : Nat) (l : i<xs.length) : xs.get? i=some (g (j+1+i)) := by
      rw [show j+1+i=j+(i+1) by omega]
      exact a (i+1) (Nat.succ_lt_succ l)
    rw [Tape.word,split,ih (j+1) u,h,List.length_cons]
    rw [first (fun i => item n r (j+i) (g (j+i))),List.append_assoc]
    simp only [Nat.add_zero,show ∀ i, j+1+i=j+(i+1) from fun i => by omega]
    rfl

def lengthOf (x : Word) := if decide (0<x.length) then x.length else 1

def cell (F : Fixed n) (x : Word) (i : Nat) : Cases Bool n :=
  if decide (0<x.length) then
    if decide (0<i) then selectBit F.tail ((x.get? i).getD false)
    else selectBit F.head ((x.get? i).getD false)
  else F.empty

theorem length_eq (F : Fixed n) (x : Word) : (F.data x).length=lengthOf x := by
  cases x <;> simp [Fixed.data,lengthOf]

theorem cell_eq (F : Fixed n) (x : Word) (i : Nat) (a : i<(F.data x).length) :
    (F.data x).get? i = some (cell F x i) := by
  cases x with
  | nil =>
    have e : i=0 := by change i<1 at a;omega
    subst i
    rfl
  | cons b x =>
    cases i with
    | zero => simp [Fixed.data,cell]
    | succ i =>
      have h : i<x.length := by
        rw [Fixed.data,List.length_cons,List.length_map] at a
        omega
      simp only [cell,List.length_cons,decide_eq_true_eq,Nat.succ_pos,if_true]
      change (x.map (selectBit F.tail)).get? i =
        some (selectBit F.tail ((x.get? i).getD false))
      rw [List.get?_map,List.get?_eq_get h]
      rfl

theorem code (F : Fixed n) (r : Nat) (x : Word) :
    key (Arena.unary (m:=1) (F.arena r x).initial) =
    Front.concat (fun i : Fin (lengthOf x) => item n r i.val (cell F x i.val))
      (ascList (lengthOf x)) ++ key (Arena.unary (Fixed.initial r F.blank)) := by
  have a := serialize r F.blank (F.data x) (cell F x) 0
    (fun i h => by rw [Nat.zero_add];exact cell_eq F x i h)
  rw [length_eq] at a
  simp only [Nat.zero_add] at a
  exact a

end TapeWord
end Foundations.Machine.PrintLower
