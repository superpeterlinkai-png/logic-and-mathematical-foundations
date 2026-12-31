import FrontFlat
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Agency Front
attribute [local instance] columnEnum Enum.eqDec readDec linkDec dischargeDec booleanDec goodDec
variable {A B : Type} {m : Nat}

theorem selected_pack (p : A → Prop) [DecidablePred p] (key : A → Word) (l : List A) :
    Sweep.pack (key ∘ Subtype.val) (Enum.select p l) =
      concat (fun x => if p x then Fetch.field (key x) else []) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e : p x
    · rw [Enum.select,dif_pos e,Sweep.pack,concat,if_pos e,ih];rfl
    · rw [Enum.select,dif_neg e,concat,if_neg e,ih];rfl

theorem cross_concat (xs : List A) (ys : List B) (g : A × B → Word) :
    concat g (Enum.cross Prod.mk xs ys) =
      concat (fun x => concat (fun y => g (x,y)) ys) xs := by
  have map (x : A) : concat g (ys.map (Prod.mk x)) = concat (fun y => g (x,y)) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,concat,concat,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Enum.cross,concat_append,map,ih,concat]

theorem table_concat (P : Prop) [Decidable P] (T : A → Bool) (g : A → Word) (xs : List A) :
    concat (fun x => if P ∧ T x=true then g x else []) xs =
      if P then concat g (xs.filter T) else [] := by
  induction xs with
  | nil => simp [concat]
  | cons x xs ih => cases e : T x <;> by_cases h : P <;> simp [concat,e,h] at ih ⊢ <;> exact ih

theorem list_eq (f : Formula (Fin m)) (a : Holders (Fin m)) :
    DTDS.list a f = concat (fun T : Table f => if Good a T then
      concat (fun x : Row f => Fetch.field (Keys.row x ++ Keys.vector T))
        ((Enum.vals (A:=Row f)).filter T) else []) Enum.vals := by
  let p := fun z : Table f × Row f => Good a z.1 ∧ z.1 z.2=true
  let key := fun z : Table f × Row f => Keys.row z.2 ++ Keys.vector z.1
  have h := selected_pack p key (Enum.cross Prod.mk Enum.vals Enum.vals)
  refine Eq.trans h ?_
  rw [cross_concat]
  apply congrArg (fun w => concat w (Enum.vals (A:=Table f)))
  funext T
  exact table_concat (Good a T) T (fun x => Fetch.field (Keys.row x ++ Keys.vector T)) _

end Foundations.Machine.Retain
