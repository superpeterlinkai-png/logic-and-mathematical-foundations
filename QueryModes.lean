import QuerySchema
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

def modalG (b : Fields I) (p : I) (rel : Code (Option I)) :=
  checkAll b.rows (imp rel (readG (some b.cols) none (some p)))

theorem modal_ok (e : Context N d b a T) (p' : At N d p (colKey u))
    (mode : Mode (Fin m)) {rel : Code (Option I)}
    (r : ∀ y : Live T, Proves N rel (add d (rowKey y)) (Dom a mode v y.val)) :
    Proves N (modalG b p rel) d (Sem a T v mode u) := by
  unfold Sem
  exact e.rows.every (fun y => (r y).implies
    (bit_ok (e.cols.up _) (e.rows.bind y) (p'.up _) e.large) e.large) e.large

def jointG (b : Fields I) (x y : I) :=
  checkAll b.act (project none (some x) (some y))

theorem joint_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    {w : Row f} (y' : At N d y (Keys.row w)) :
    Proves N (jointG b x y) d (Dom a .grand v w) :=
  e.act.every (fun i => act_ok (e.act.bind i) (x'.up _) (y'.up _) e.large) e.large

def fixedG (b : Fields I) (x j p : I) (hd : Word) (rel : Code (Option I)) :=
  imp (shapeG hd j p none) (iffG (readG b.cols x j) (modalG b p rel))

theorem fixed_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u))
    (mode : Mode (Fin m)) (small : (head mode).length ≤ 64)
    {rel : Code (Option I)}
    (r : ∀ y : Live T, Proves N rel (add d (rowKey y)) (Dom a mode v y.val)) :
    Proves N (fixedG b x j p (head mode) rel) d
      (s.val=.modal mode u.val → (readBit v s.val ↔ Sem a T v mode u)) := by
  have h := e.large
  have z := match_ok (o:=none) j' p' (y:=[]) ⟨rfl,Nat.zero_le _⟩ (head mode)
    (Nat.le_trans small h) h
  refine (z.change ?_).implies ((bit_ok e.cols x' j' h).iff (modal_ok e p' mode r) h) h
  rw [List.append_nil,colKey,colKey,modal_key,Keys.key_eq]

abbrev boxHead := BitSyntax.unary 3 (BitSyntax.put 0 [])
abbrev grandHead := BitSyntax.unary 3 (BitSyntax.put 1 [])

def fixedBoth (b : Fields I) (x j p : I) :=
  conj (fixedG b x j p boxHead (eqG none none))
    (fixedG b x j p grandHead (jointG b.up (some x) none))

theorem both_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u)) :
    Proves N (fixedBoth b x j p) d
      ((s.val=.modal .box u.val → (readBit v s.val ↔ Sem a T v .box u)) ∧
       (s.val=.modal .grand u.val → (readBit v s.val ↔ Sem a T v .grand u))) := by
  unfold fixedBoth
  refine Proves.and ?_ ?_ e.large
  · refine fixed_ok e x' j' p' .box (by change boxHead.length≤64;decide) (fun y => ?_)
    exact (eqG_ok (e.rows.bind y) (e.rows.bind y) rfl e.large).change
      ⟨fun _ => trivial,fun _ => rfl⟩
  · exact fixed_ok e x' j' p' .grand (by change grandHead.length≤64;decide)
      (fun y => joint_ok (e.up _) (x'.up _) (e.rows.bind y))

def variableG (b : Fields I) (x j p mask hd : I) (st : Bool) :=
  imp (shapeG (BitSyntax.unary 3 []) j hd (some p))
    (iffG (readG b.cols x j) (modalG b p (if st then project (some mask) (some x) none
      else project (some mask) none (some mask))))

theorem variable_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u))
    (mode label : Mode (Fin m)) (hd : At N d t (Masks.tag label)) (st : Bool)
    (r : ∀ y : Live T, Proves N (if st then project (some k) (some x) none
      else project (some k) none (some k)) (add d (rowKey y)) (Dom a mode v y.val)) :
    Proves N (variableG b x j p k t st) d
      (s.val=.modal label u.val → (readBit v s.val ↔ Sem a T v mode u)) := by
  have h := e.large
  have z := match_ok (o:=some p) j' hd (y:=colKey u) p' (BitSyntax.unary 3 [])
    (Nat.le_trans (by decide : (BitSyntax.unary 3 []).length≤64) h) h
  refine (z.change ?_).implies ((bit_ok e.cols x' j' h).iff (modal_ok e p' mode r) h) h
  rw [colKey,colKey,labeled,Keys.key_eq]

end Foundations.Machine.Query
