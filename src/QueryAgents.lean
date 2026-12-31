import QueryJoin
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

def stitG (b : Fields I) (x j p : I) :=
  join b.act b.st b.actionPair
    (variableG b.up.up.up (shift x) (shift j) (shift p) (some (some none)) (some none) true)

theorem stit_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u)) :
    Proves N (stitG b x j p) d
      (∀ i, s.val=.modal (.stit i) u.val → (readBit v s.val ↔ Sem a T v (.stit i) u)) := by
  unfold stitG
  refine join_ok (P:=fun i z => s.val=.modal (.stit z) u.val →
    (readBit v s.val ↔ Sem a T v (.stit i) u)) e.large e.act e.st e.actionPair
    (act_width f a) (act_inj f a)
    (fun i j => (tag_eq _ _).trans (by simp)) (fun _ => rfl) ?_
  intro i z w
  refine variable_ok (((e.up _).up _).up _) (((x'.up _).up _).up _)
    (((j'.up _).up _).up _) (((p'.up _).up _).up _) (.stit i) (.stit z)
    (((e.st.up _).bind z).up _) true (fun y => ?_)
  exact act_ok ((((e.act.bind i).up _).up _).up _) ((((x'.up _).up _).up _).up _) 
    ((((e.rows.up _).up _).up _).bind y) e.large

def oughtG (b : Fields I) (x j p : I) :=
  join b.ideal b.ot b.idealPair
    (variableG b.up.up.up (shift x) (shift j) (shift p) (some (some none)) (some none) false)

theorem ought_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u)) :
    Proves N (oughtG b x j p) d
      (∀ i, s.val=.modal (.ought i) u.val → (readBit v s.val ↔ Sem a T v (.ought i) u)) := by
  unfold oughtG
  refine join_ok (P:=fun i z => s.val=.modal (.ought z) u.val →
    (readBit v s.val ↔ Sem a T v (.ought i) u)) e.large e.ideal e.ot e.idealPair
    (fun i j => by rw [idealMask,idealMask,Keys.row_length,Keys.row_length]) (ideal_inj f)
    (fun i j => (tag_eq _ _).trans (by simp)) (fun _ => rfl) ?_
  intro i z w
  refine variable_ok (((e.up _).up _).up _) (((x'.up _).up _).up _)
    (((j'.up _).up _).up _) (((p'.up _).up _).up _) (.ought i) (.ought z)
    (((e.ot.up _).bind z).up _) false (fun y => ?_)
  exact ideal_ok ((((e.ideal.bind i).up _).up _).up _) 
    ((((e.rows.up _).up _).up _).bind y) e.large

def modesG (b : Fields I) (x j p : I) :=
  conj (fixedBoth b x j p) (conj (stitG b x j p) (oughtG b x j p))

theorem modes_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u)) :
    Proves N (modesG b x j p) d
      (∀ mode, s.val=.modal mode u.val → (readBit v s.val ↔ Sem a T v mode u)) := by
  refine ((both_ok e x' j' p').and ((stit_ok e x' j' p').and
    (ought_ok e x' j' p') e.large) e.large).change ?_
  rw [sem_all]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

end Foundations.Machine.Query
