import FrontPolyLoop
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.PrintLower
open Poly TraceGame TraceGame.Finite Alternation TurnOrder TurnOrder.Challenge
variable {c : Ctx} {k r i : c.X → Nat} {n : Nat}

theorem increase (g : Nat → Word) (j : Nat) :
    Front.concat (fun i : Fin (j+1) => g i.val) (ascList (j+1)) =
    Front.concat (fun i : Fin j => g i.val) (ascList j) ++ g j := by
  have e (l : List (Fin j)) :
      Front.concat (fun i : Fin (j+1) => g i.val) (l.map Fin.castSucc ++ [Fin.last j]) =
      Front.concat (fun i : Fin j => g i.val) l ++ g j := by
    induction l with
    | nil => exact List.append_nil _
    | cons x l ih =>
      simp only [List.map_cons,List.cons_append,Front.concat,ih,List.append_assoc]
      exact congrArg (fun w => g x.val ++ w) ih
  rw [ascList,BitSyntax.agentsList,List.reverse_cons,List.reverse_map]
  exact e _

theorem serialize (hd : Word) (w g : Nat → Word) (n : Nat)
    (e : ∀ j, j<n → w (j+1)=hd ++ (w j ++ g j)) :
    w n = copies n hd ++ w 0 ++ Front.concat (fun i : Fin n => g i.val) (ascList n) := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ j ih =>
    rw [e j (by omega),ih (fun i b => e i (by omega)),copies,increase]
    simp only [List.append_assoc]

theorem prefix_fold (hd : Word) (w g : c.X → Nat → Word) (a : Num c r)
    (zero : Can c (fun x => w x 0))
    (each : Can (child c r) (fun z => g z.1 z.2.val))
    (e : ∀ x j, j<r x → w x (j+1)=hd ++ (w x j ++ g x j)) :
    Can c (fun x => w x (r x)) := by
  refine ((((Can.lit c hd).repeat a).cat zero).cat (Can.asc a each)).eq (fun x => ?_)
  exact (serialize hd (w x) (g x) (r x) (e x)).symm

end Foundations.Machine.PrintLower
