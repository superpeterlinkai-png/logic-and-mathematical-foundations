import QuerySwap
import QueryFilter
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum Enum.eqDec
variable {I J : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I}

structure Fields (I : Type) where
  rows : I
  cols : I
  act : I
  ideal : I
  st : I
  ot : I
  actionPair : I
  idealPair : I

def Fields.up (b : Fields I) : Fields (Option I) :=
  ⟨some b.rows,some b.cols,some b.act,some b.ideal,some b.st,some b.ot,
    some b.actionPair,some b.idealPair⟩

structure Context (N : Nat) (d : Data I) (b : Fields I) (a : Holders (Fin m)) (T : Table f) : Prop where
  large : 64 ≤ N
  rows : Range N d b.rows (rowKey (T:=T))
  cols : At N d b.cols (columns f)
  act : Range N d b.act (actMask f a)
  ideal : Range N d b.ideal (idealMask f)
  st : Range N d b.st (fun i : Fin m => Masks.tag (.stit i))
  ot : Range N d b.ot (fun i : Fin m => Masks.tag (.ought i))
  actionPair : Range N d b.actionPair (decorated (actMask f a) Mode.stit)
  idealPair : Range N d b.idealPair (decorated (idealMask f) Mode.ought)

variable {b : Fields I}

theorem Context.up (e : Context N d b a T) (w : Word) : Context N (add d w) b.up a T :=
  ⟨e.large,e.rows.up w,e.cols.up w,e.act.up w,e.ideal.up w,e.st.up w,e.ot.up w,
    e.actionPair.up w,e.idealPair.up w⟩

theorem Context.parts (e : Context N d b a T) : Range N d b.cols (colKey (f:=f)) :=
  ⟨⟨Enum.vals,e.cols.1.trans (columns_eq f),Enum.all⟩,e.cols.1.symm ▸ e.cols.2⟩

def Sem (a : Holders (Fin m)) (T : Table f) (x : Row f) (u : Mode (Fin m)) (p : Col f) :=
  ∀ y : Live T, Dom a u x y.val → readBit y.val p.val

def Clause (a : Holders (Fin m)) (T : Table f) (x : Row f) (j p q : Col f) :=
  (j.val=.neg p.val → (readBit x j.val ↔ ¬readBit x p.val)) ∧
  (j.val=.both p.val q.val → (readBit x j.val ↔ readBit x p.val ∧ readBit x q.val)) ∧
  ∀ u, j.val=.modal u p.val → (readBit x j.val ↔ Sem a T x u p)

theorem sem_iff (x : Row f) (u : Mode (Fin m)) (p : Col f) :
    Sem a T x u p ↔ ∀ y, T y=true → Dom a u x y → readBit y p.val :=
  ⟨fun h y l => h ⟨y,l⟩,fun h y => h y.val y.property⟩

theorem clause_iff (x : Row f) (j : Col f) :
    (∀ p q, Clause a T x j p q) ↔ Tableau.Test a T x j.val := by
  constructor
  · intro e
    rcases j with ⟨j,l⟩
    cases j with
    | neg p =>
      have h := downward l p (.tail _ (self_part p))
      exact (e ⟨p,h⟩ ⟨p,h⟩).1 rfl
    | both p q =>
      have h := downward l p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
      have k := downward l q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))
      exact (e ⟨p,h⟩ ⟨q,k⟩).2.1 rfl
    | modal u p =>
      have h := downward l p (.tail _ (self_part p))
      exact ((e ⟨p,h⟩ ⟨p,h⟩).2.2 u rfl).trans (sem_iff x u ⟨p,h⟩)
    | _ => trivial
  · intro z p q
    refine ⟨fun h => ?_,fun h => ?_,fun u h => ?_⟩
    · rw [h] at z ⊢;exact z
    · rw [h] at z ⊢;exact z
    · rw [h] at z ⊢;exact Iff.trans z (sem_iff x u p).symm

theorem unary_key (p : Formula (Fin m)) :
    BitSyntax.unary 1 [] ++ Keys.key p = Keys.key (.neg p) := rfl

theorem binary_key (p q : Formula (Fin m)) :
    BitSyntax.unary 2 [] ++ (Keys.key p ++ Keys.key q) = Keys.key (.both p q) := by
  unfold Keys.key
  rw [writes];rfl

theorem labeled (u : Mode (Fin m)) (p : Formula (Fin m)) :
    BitSyntax.unary 3 [] ++ (Masks.tag u ++ Keys.key p)=Keys.key (.modal u p) := modal_key u p

theorem rule_eq {x y : Word} {j : Col f} {u : Formula (Fin m)}
    (h : x=y) (r : y=Keys.key u) : colKey j=x ↔ j.val=u := by
  rw [h,r,colKey,Keys.key_eq]

theorem sem_all {x : Row f} {j p : Col f} :
    (∀ u, j.val=.modal u p.val → (readBit x j.val ↔ Sem a T x u p)) ↔
    (j.val=.modal .box p.val → (readBit x j.val ↔ Sem a T x .box p)) ∧
    (j.val=.modal .grand p.val → (readBit x j.val ↔ Sem a T x .grand p)) ∧
    (∀ i, j.val=.modal (.stit i) p.val → (readBit x j.val ↔ Sem a T x (.stit i) p)) ∧
    (∀ i, j.val=.modal (.ought i) p.val → (readBit x j.val ↔ Sem a T x (.ought i) p)) := by
  refine ⟨fun e => ⟨e _,e _,fun _ => e _,fun _ => e _⟩,fun e u => ?_⟩
  cases u with
  | box => exact e.1
  | grand => exact e.2.1
  | stit i => exact e.2.2.1 i
  | ought i => exact e.2.2.2 i

end Foundations.Machine.Query
