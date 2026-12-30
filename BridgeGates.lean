import BridgeCover
import LassoLocal
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso Lasso.Gate
variable {f : BForm}

abbrev W (f : BForm) := width (Row f) f
abbrev Mask (f : BForm) := Row f → Bool
def holds (v : Mask f) : Pool f := fun x => v x=true

theorem reflects (U : Pool f) : holds (asBool U)=U :=
  funext fun q => propext (asBool_iff U q)

theorem row_count (f : BForm) :
    (Tableau.Enum.vals (A:=Row f)).length=2^(Tableau.Enum.vals (A:=Col f)).length := by
  exact Tableau.Enum.assignments_length (B:=Bool) _

theorem exp (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Nat.pow_succ];omega

def cols (f : BForm) : Lasso.Pool (Col f) (W f) :=
  ⟨Tableau.Enum.vals,Tableau.Enum.all,by
    apply Nat.le_trans _ (types (Row f) f).fits
    change _ ≤ (Tableau.Enum.vals (A:=Row f)).length
    rw [row_count]
    exact Nat.le_trans (Nat.le_succ _) (exp _)⟩

def label (q : Row f) (a : BForm) := decide (bit q a)

theorem label_iff (q : Row f) (a : BForm) : label q a=true ↔ bit q a :=
  decide_eq_true_iff _

local instance linkDec (q u : Row f) (a : BForm) : Decidable (link q u a) := by
  cases a <;> unfold link <;> infer_instance

/-- Primitive access is one syntax node and a bounded number of row bits. -/
def move (x y : Row f) : Gate 0 (W f) 4 :=
  allAt (cols f) fun a => leaf 0 (W f) 3 (decide (link x y a.val))

theorem move_iff (x y : Row f) : (move x y).out=true ↔ R x y := by
  simp only [move,allAt_iff,leaf_eq,decide_eq_true_eq,R]

def one (v : Mask f) (x : Row f) : BForm → Gate 0 (W f) 6
  | .box a =>
    let z := allAt (types (Row f) f) fun y =>
      implies (leaf 0 (W f) 3 (v y)) fun _ => leaf 0 (W f) 3 (label y a)
    ⟨(decide (label x (box a) = z.out),z.trace.2+Breakpoint.frame (W f)),by
      have h : z.trace.2 ≤ 0+5*Breakpoint.frame (W f) := z.bound
      omega⟩
  | .neg a => leaf 0 (W f) 6 (decide (bit x (neg a) ↔ ¬bit x a))
  | .conj a b => leaf 0 (W f) 6 (decide (bit x (conj a b) ↔ bit x a ∧ bit x b))
  | _ => leaf 0 (W f) 6 true

theorem one_iff (v : Mask f) (x : Row f) (a : BForm) :
    (one v x a).out=true ↔ localTest (holds v) x a := by
  cases a with
  | box a =>
    change decide (label x (box a) = (allAt (types (Row f) f) fun y =>
      implies (leaf 0 (W f) 3 (v y)) fun _ => leaf 0 (W f) 3 (label y a)).out)=true ↔ _
    rw [decide_eq_true_eq,Bool.eq_iff_iff]
    simp only [allAt_iff,implies_iff,leaf_eq,label_iff,localTest,holds]
  | _ => simp only [one,leaf_eq,decide_eq_true_eq,localTest]

def valid (v : Mask f) : Gate 0 (W f) 9 :=
  allAt (types (Row f) f) fun x =>
    implies (leaf 0 (W f) 3 (v x)) fun _ => allAt (cols f) fun a => one v x a.val

theorem valid_iff (v : Mask f) : (valid v).out=true ↔ OK (holds v) := by
  simp only [valid,allAt_iff,implies_iff,leaf_eq,one_iff,OK,holds]

def first (w : Mask f) (x : Row f) (v : Mask f) (q : Row f) : Gate 0 (W f) 9 :=
  both (move x q) fun _ => allAt (types (Row f) f) fun u =>
    implies (leaf 0 (W f) 3 (v u)) fun _ => someAt (types (Row f) f) fun y =>
      both (leaf 0 (W f) 3 (w y)) fun _ => move y u

theorem first_iff (w : Mask f) (x : Row f) (v : Mask f) (q : Row f) :
    (first w x v q).out=true ↔ entry (holds w) x (holds v) q := by
  simp only [first,both_iff,move_iff,allAt_iff,implies_iff,leaf_eq,someAt_iff,entry,holds]

def tests (exit start : Mask f → Row f → Bool) : Tests (Row f) :=
  ⟨label,fun v => (valid v).out,fun x y => (move x y).out,exit,start⟩

theorem goal {exit start : Mask f → Row f → Bool} {e s : Pool f → Row f → Prop}
    (ex : ∀ v x, exit v x=true ↔ e (holds v) x)
    (st : ∀ v x, start v x=true ↔ s (holds v) x) :
    (tests exit start).Goal f ↔ Spec bit f OK R e s := by
  have h₁ : (fun (q : Row f) a => label q a=true)=bit :=
    funext fun q => funext fun a => propext (label_iff q a)
  have h₂ : (fun U : Pool f => (valid (asBool U)).out=true)=OK :=
    funext fun U => propext (by rw [valid_iff,reflects])
  have h₃ : (fun x y : Row f => (move x y).out=true)=R :=
    funext fun x => funext fun y => propext (move_iff x y)
  have h₄ : (fun U x => exit (asBool U) x=true)=e :=
    funext fun U => funext fun x => propext (by rw [ex,reflects])
  have h₅ : (fun U x => start (asBool U) x=true)=s :=
    funext fun U => funext fun x => propext (by rw [st,reflects])
  simp only [Tests.Goal,tests,h₁,h₂,h₃,h₄,h₅]

end Foundations.Bridge
