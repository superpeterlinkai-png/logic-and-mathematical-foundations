import ActionMasks
import Rectangular
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Masks
open Tableau Agency Retain
attribute [local instance] columnEnum
variable {m : Nat} {f : Formula (Fin m)} {A : Type}

theorem split (k a b l x y : Word) (h : k.length=a.length)
    (u : a.length=b.length) :
    filter (k++l) (a++x)=filter (k++l) (b++y) ↔
      filter k a=filter k b ∧ filter l x=filter l y := by
  have cons (s t : Word) (e : k.length=s.length) :
      filter (k++l) (s++t) = filter k s ++ filter l t := by
    clear h u
    induction k generalizing s with
    | nil => cases s <;> first | rfl | contradiction
    | cons i k ih =>
      cases s with
      | nil => contradiction
      | cons j s =>
        simp only [List.cons_append,filter,select]
        have z := ih s (Nat.succ.inj e)
        unfold filter at z
        split
        · exact congrArg (List.cons j) z
        · exact z
  rw [cons a x h,cons b y (h.trans u)]
  exact Keys.split_at (select_size true k a b u)

theorem test_vector [Enum A] (k x y : A → Bool) :
    filter (Keys.vector k) (Keys.vector x) = filter (Keys.vector k) (Keys.vector y) ↔
    ∀ i, k i=true → x i=y i := by
  have go (l : List A) :
      filter (l.map k) (l.map x) = filter (l.map k) (l.map y) ↔
      ∀ i ∈ l, k i=true → x i=y i := by
    induction l with
    | nil => simp [filter,select]
    | cons a l ih =>
      unfold filter at *
      cases e : k a <;> simp [select,e,ih]
  exact (go Enum.vals).trans ⟨fun h i => h i (Enum.all i),fun h i _ => h i⟩

theorem all_segments (k x y : Row f) :
    filter (Keys.row k) (Keys.row x) = filter (Keys.row k) (Keys.row y) ↔
    (∀ j, k.1.1 j=true → x.1.1 j=y.1.1 j) ∧
    (∀ i, k.1.2 i=true → x.1.2 i=y.1.2 i) ∧
    (∀ j, k.2.1 j=true → x.2.1 j=y.2.1 j) ∧
    (∀ j, k.2.2 j=true → x.2.2 j=y.2.2 j) := by
  unfold Keys.row
  rw [split _ _ _ _ _ _ (by simp [Keys.vector]) (by simp [Keys.vector]),
      split _ _ _ _ _ _ (by simp [Keys.vector]) (by simp [Keys.vector]),
      split _ _ _ _ _ _ (by simp [Keys.vector]) (by simp [Keys.vector])]
  simp only [test_vector]

theorem ideal (i : Fin m) (y : Row f) :
    filter (idealMask f i) (Keys.row y) = filter (idealMask f i) (idealMask f i) ↔
    y.1.2 i=true := by
  rw [idealMask,all_segments]
  simp [idealRow]

theorem action_eq (d : Holders (Fin m)) (i : Fin m) (x y : Row f) :
    filter (actMask f d i) (Keys.row x) = filter (actMask f d i) (Keys.row y) ↔
    Act d i x y := by
  rw [actMask,all_segments]
  simp only [actionRow,decide_eq_true_eq]
  constructor
  · rintro ⟨b,e,l,r⟩
    refine ⟨Prod.ext (e _ rfl) (funext (fun j => ?_)),
      fun h => funext (fun j => l j h),fun h => funext (fun j => r j h)⟩
    change code (.stit i) x.1 j=code (.stit i) y.1 j
    unfold code
    split
    · exact b j (by assumption)
    · rfl
  · rintro ⟨e,l,r⟩
    refine ⟨fun j h => ?_,?_,fun j h => congrFun (l h) j,fun j h => congrFun (r h) j⟩
    · have a : code (.stit i) x.1 j = code (.stit i) y.1 j :=
        congrFun (congrArg Prod.snd e) j
      simpa only [code,if_pos h] using a
    · rintro _ rfl;exact congrArg Prod.fst e

theorem act_inj (f : Formula (Fin m)) (d : Holders (Fin m)) (i j : Fin m) :
    actMask f d i=actMask f d j ↔ i=j := by
  refine ⟨fun a => ?_,fun a => a ▸ rfl⟩
  have b := (Keys.row_eq _ _).mp a
  have e : decide (i=i)=decide (i=j) := congrFun (congrArg (fun x : Row f => x.1.2) b) i
  exact of_decide_eq_true (e.symm.trans (decide_eq_true rfl))

theorem ideal_inj (f : Formula (Fin m)) (i j : Fin m) :
    idealMask f i=idealMask f j ↔ i=j := by
  refine ⟨fun a => ?_,fun a => a ▸ rfl⟩
  have b := (Keys.row_eq _ _).mp a
  have e : decide (i=i)=decide (i=j) := congrFun (congrArg (fun x : Row f => x.1.2) b) i
  exact of_decide_eq_true (e.symm.trans (decide_eq_true rfl))

end Foundations.Machine.Masks
