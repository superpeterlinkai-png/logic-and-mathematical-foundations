import AlternationResult
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Alternation
open Tableau TurnOrder.Challenge

/-! A closed arithmetic description of the polynomial and a unary evaluator.
    No evaluation of an arbitrary extensionally polynomial function is needed. -/
inductive Arithmetic where
  | constant (c : Nat)
  | input
  | plus (a b : Arithmetic)
  | times (a b : Arithmetic)

namespace Arithmetic

def value : Arithmetic → Nat → Nat
  | .constant c,_ => c
  | .input,n => n
  | .plus a b,n => value a n + value b n
  | .times a b,n => value a n * value b n

theorem polynomial (a : Arithmetic) : IsPoly a.value := by
  induction a with
  | constant c => exact .const c
  | input => exact .id
  | plus _ _ i j => exact .add i j
  | times _ _ i j => exact .mul i j

theorem reify {p : Nat → Nat} (h : IsPoly p) : ∃ a : Arithmetic, a.value=p := by
  induction h with
  | const c => exact ⟨.constant c,rfl⟩
  | id => exact ⟨.input,rfl⟩
  | add _ _ i j =>
    obtain ⟨a,rfl⟩ := i
    obtain ⟨b,rfl⟩ := j
    exact ⟨.plus a b,rfl⟩
  | mul _ _ i j =>
    obtain ⟨a,rfl⟩ := i
    obtain ⟨b,rfl⟩ := j
    exact ⟨.times a b,rfl⟩

open Meter
abbrev Unary := List Unit

/-- A traversal counts one for each list constructor inspected, including nil. -/
def copy (ys : Unary) : Unary → Run Unary
  | [] => (ys,1)
  | _::xs =>
    let z := copy ys xs
    (()::z.1,z.2+1)

def product (ys : Unary) : Unary → Run Unary
  | [] => ([],1)
  | _::xs => seq (product ys xs) fun zs => copy zs ys

theorem copied (ys xs : Unary) :
    (copy ys xs).1.length = xs.length+ys.length ∧ (copy ys xs).2=xs.length+1 := by
  induction xs with
  | nil => simp [copy]
  | cons _ xs ih =>
    change (copy ys xs).1.length+1 = xs.length+1+ys.length ∧
      (copy ys xs).2+1 = xs.length+1+1
    rw [ih.1,ih.2,Nat.add_right_comm xs.length 1 ys.length]
    exact ⟨rfl,rfl⟩

theorem multiplied (ys xs : Unary) :
    (product ys xs).1.length = xs.length*ys.length ∧
    (product ys xs).2=1+xs.length*(ys.length+2) := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    have h := copied (product ys xs).1 ys
    simp only [product,seq,List.length_cons,h.1,h.2,ih.1,ih.2,Nat.succ_mul]
    constructor <;> omega

def run (xs : Unary) : Arithmetic → Run Unary
  | .constant c => (List.replicate c (),c+1)
  | .input => copy [] xs
  | .plus a b => seq (run xs a) fun u => seq (run xs b) fun v => copy v u
  | .times a b => seq (run xs a) fun u => seq (run xs b) fun v => product v u

def cost : Arithmetic → Nat → Nat
  | .constant c,_ => c+1
  | .input,n => n+1
  | .plus a b,n => cost a n + (cost b n + (a.value n+1) + 1) + 1
  | .times a b,n => cost a n + (cost b n + (1+a.value n*(b.value n+2)) + 1) + 1

theorem cost_poly (a : Arithmetic) : IsPoly a.cost := by
  induction a with
  | constant c => exact .const (c+1)
  | input => exact .add .id (.const 1)
  | plus a b i j =>
    exact .add (.add i (.add (.add j (.add a.polynomial (.const 1))) (.const 1))) (.const 1)
  | times a b i j =>
    exact .add (.add i (.add (.add j (.add (.const 1)
      (.mul a.polynomial (.add b.polynomial (.const 2))))) (.const 1))) (.const 1)

theorem evaluated (xs : Unary) (a : Arithmetic) :
    (run xs a).1.length = a.value xs.length ∧ (run xs a).2=a.cost xs.length := by
  induction a with
  | constant c => simp [run,value,cost]
  | input => simpa [value,run,cost] using copied [] xs
  | plus a b i j =>
    have h := copied (run xs b).1 (run xs a).1
    simp only [run,seq,h.1,h.2,i.1,i.2,j.1,j.2,value,cost,and_self]
  | times a b i j =>
    have h := multiplied (run xs b).1 (run xs a).1
    simp only [run,seq,h.1,h.2,i.1,i.2,j.1,j.2,value,cost,and_self]

def width (a : Arithmetic) (x : List Bool) :=
  (run (x.map (fun _ => ())) a).1.length+x.length+2

theorem width_eq (a : Arithmetic) (x : List Bool) : a.width x=radius a.value x.length := by
  rw [width,(evaluated ..).1,List.length_map]
  rfl

end Arithmetic
end Foundations.Alternation
