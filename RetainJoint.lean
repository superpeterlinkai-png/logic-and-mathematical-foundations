import RetainContext
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Tableau.Bound Agency SourceCols
attribute [local instance] columnEnum Enum.eqDec
variable {A I : Type} {m : Nat} {f : Formula (Fin m)} {u : Holders (Fin m)}

theorem skip_marks (w t : Word) :
    select false (Sweep.marks w.length) (w ++ t) = t := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [select,Sweep.marks,ih]

theorem same_table (x y : Point u f) :
    select false (Sweep.marks (width f)) (DTDS.point x) =
    select false (Sweep.marks (width f)) (DTDS.point y) ↔ (cells u f).same x y := by
  have step (z : Point u f) : select false (Sweep.marks (width f)) (DTDS.point z) =
      Keys.vector z.val.1 := by
    rw [← Keys.row_length z.val.2];exact skip_marks _ _
  rw [step,step,Keys.vector_injective];rfl

theorem select_iff (l : List A) (p v w : A → Bool) (s t : Word) :
    filter (l.map p) (l.map v ++ s) = filter (l.map p) (l.map w ++ t) ↔
      (∀ i ∈ l, p i=true → v i=w i) ∧ s=t := by
  induction l with
  | nil => simp [filter,select]
  | cons i l ih =>
    unfold filter at ih ⊢
    cases e : p i <;> simp [select,e,ih,and_assoc]

def tail (x : Point u f) :=
  (Keys.vector x.val.2.1.2 ++ (Keys.vector x.val.2.2.1 ++ Keys.vector x.val.2.2.2)) ++
    Keys.vector x.val.1

theorem point_eq (x : Point u f) : DTDS.point x = Keys.vector x.val.2.1.1 ++ tail x := by
  rw [DTDS.point,Keys.row,List.append_assoc];rfl

theorem tail_iff (x y : Point u f) :
    tail x = tail y ↔ x.val.2.1.2 = y.val.2.1.2 ∧ x.val.2.2.1 = y.val.2.2.1 ∧
      x.val.2.2.2 = y.val.2.2.2 ∧ x.val.1 = y.val.1 := by
  have len {B : Type} [Enum B] (a b : B → Bool) :
      (Keys.vector a).length = (Keys.vector b).length := by simp [Keys.vector]
  unfold tail
  simp only [List.append_assoc]
  rw [Keys.split_at (len _ _),Keys.split_at (len _ _),Keys.split_at (len _ _)]
  simp only [Keys.vector_injective]

theorem stit_iff (p : Formula (Fin m)) :
    isStit p = true ↔ ∃ i, top p = some (.stit i) := by
  cases p with
  | modal a p => cases a <;> simp [isStit,top]
  | _ => simp [isStit,top]

theorem selected_joint (x y : Point u f) :
    filter ((parts f).map isStit) (DTDS.point x) = filter ((parts f).map isStit) (DTDS.point y) ↔
      (cells u f).joint x y := by
  rw [point_eq,point_eq,← column_list f,List.map_map,Keys.vector,Keys.vector,select_iff,tail_iff]
  constructor
  · rintro ⟨bits,allow,l,r,same⟩
    refine ⟨same,fun i => ⟨Prod.ext (congrFun allow i) ?_,fun _ => l,fun _ => r⟩⟩
    change code (.stit i) x.val.2.1 = code (.stit i) y.val.2.1
    funext j
    unfold code
    split
    · rename_i e
      exact bits j (Enum.all j) ((stit_iff j.val).mpr ⟨i,e⟩)
    · rfl
  · rintro ⟨same,act⟩
    refine ⟨?_,funext (fun i => congrArg Prod.fst (act i).1),
      (act u.l).2.1 rfl,(act u.r).2.2 rfl,same⟩
    intro j _ st
    obtain ⟨i,e⟩ := (stit_iff j.val).mp st
    have a : code (.stit i) x.val.2.1 = code (.stit i) y.val.2.1 :=
      congrArg Prod.snd (act i).1
    simpa [code,e] using congrFun a j

variable {a : Names I} {d : Data I} {i j : I} {x y : Point u f} [DecidableEq I]

theorem Has.same (h : Has u f a d) (e : d i = DTDS.point x) (v : d j = DTDS.point y) :
    Means (bound f) 2 (testMask false a.width i j) d ((cells u f).same x y) := by
  have l : (d i).length = (d j).length := by rw [e,v,DTDS.length,DTDS.length]
  refine ⟨_,(testMask_run d false a.width i j l).more (cheap (large_bound f) ?_),?_⟩
  · rw [h.width,marks_size,e]
    have z := large_bound f;have w := width_bound f;have b := point_bound x;omega
  · rw [decide_eq_true_iff,h.width,e,v,same_table]

theorem Has.joint (h : Has u f a d) (e : d i = DTDS.point x) (v : d j = DTDS.point y) :
    Means (bound f) 2 (masked a.flags i j) d ((cells u f).joint x y) := by
  have l : (d i).length = (d j).length := by rw [e,v,DTDS.length,DTDS.length]
  refine ⟨_,(masked_run d a.flags i j l).more (cheap (large_bound f) ?_),?_⟩
  · rw [h.flags,e]
    have z := large_bound f;have w := flags_bound f;have b := point_bound x;omega
  · rw [decide_eq_true_iff,h.flags,e,v,selected_joint]

end Foundations.Machine.Retain
