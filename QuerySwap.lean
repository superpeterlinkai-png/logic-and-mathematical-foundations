import QueryFields
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {r k i j x y z : I}

theorem act_width (f : Formula (Fin m)) (a : Holders (Fin m)) (i j : Fin m) :
    (actMask f a i).length=(actMask f a j).length := by
  rw [actMask,actMask,Keys.row_length,Keys.row_length]

variable [DecidableEq I]

theorem act_ok {u : Fin m} {v w : Row f}
    (c : At N d i (actMask f a u)) (b : At N d x (Keys.row v))
    (g : At N d y (Keys.row w)) (h : 64 ≤ N) :
    Proves N (project i x y) d (Act a u v w) :=
  (project_ok c b g (by rw [Keys.row_length,Keys.row_length]) h).change (action_eq a u v w)

theorem ideal_ok {u : Fin m} {w : Row f}
    (c : At N d i (idealMask f u)) (b : At N d x (Keys.row w)) (h : 64 ≤ N) :
    Proves N (project i x i) d (w.1.2 u=true) :=
  (project_ok c b c (by rw [idealMask,Keys.row_length,Keys.row_length]) h).change (ideal u w)

def serial (r k : I) : Code I := checkAll k (checkSome (some r)
  (project (some none) none (some none)))

theorem serial_ok (rs : Range N d r (rowKey (T:=T))) (ks : Range N d k (idealMask f))
    (h : 64 ≤ N) : Proves N (serial r k) d (∀ i, ∃ x, T x=true ∧ x.1.2 i=true) := by
  apply Proves.change (P:=∀ i, ∃ x : Live T, x.val.1.2 i=true)
  · refine ks.every (fun i => (rs.up _).some (fun x => ?_) h) h
    exact ideal_ok ((ks.bind i).up _) ((rs.up _).bind x) h
  · exact ⟨fun b i => let ⟨x,e⟩ := b i;⟨x.val,x.property,e⟩,
      fun b i => let ⟨x,p,e⟩ := b i;⟨⟨x,p⟩,e⟩⟩

def except (k x z i : I) : Code I :=
  checkAll k (imp (flip (eqG none (some i))) (project none (some x) (some z)))

theorem except_ok {u : Fin m} {v w : Row f}
    (ks : Range N d k (actMask f a)) (c : At N d i (actMask f a u))
    (b : At N d x (Keys.row v)) (g : At N d z (Keys.row w)) (h : 64 ≤ N) :
    Proves N (except k x z i) d (∀ j, j≠u → Act a j v w) := by
  refine ks.every (fun j => ?_) h
  have e := (eqG_ok (ks.bind j) (c.up _) (act_width _ _ _ _) h).change (act_inj _ _ _ _)
  exact (e.not h).implies (act_ok (ks.bind j) (b.up _) (g.up _) h) h

def replaceOne (r k x y : I) : Code I :=
  checkAll k (checkSome (some r)
    (conj (project (some none) (some (some y)) none)
      (except (some (some k)) (some (some x)) none (some none))))

theorem replace_ok {v w : Row f} (rs : Range N d r (rowKey (T:=T)))
    (ks : Range N d k (actMask f a)) (b : At N d x (Keys.row v))
    (c : At N d y (Keys.row w)) (h : 64 ≤ N) :
    Proves N (replaceOne r k x y) d (∀ i, ∃ u : Live T,
      Act a i w u.val ∧ ∀ j, j≠i → Act a j v u.val) := by
  refine ks.every (fun i => (rs.up _).some (fun z => ?_) h) h
  have g : At N _ _ (Keys.row z.val) := (rs.up (actMask f a i)).bind z
  exact (act_ok ((ks.bind i).up _) ((c.up _).up _) g h).and
    (except_ok ((ks.up _).up _) ((ks.bind i).up _) ((b.up _).up _) g h) h

def independent (r k : I) : Code I :=
  checkAll r (checkAll (some r) (replaceOne (some (some r)) (some (some k)) (some none) none))

theorem independent_ok (rs : Range N d r (rowKey (T:=T)))
    (ks : Range N d k (actMask f a)) (h : 64 ≤ N) :
    Proves N (independent r k) d (Rectangular.Swap (fun x => T x=true) (Act a)) := by
  apply Proves.change (P:=∀ x y : Live T, ∀ i, ∃ u : Live T,
      Act a i y.val u.val ∧ ∀ j, j≠i → Act a j x.val u.val)
  · refine rs.every (fun x => (rs.up _).every (fun y => ?_) h) h
    exact replace_ok ((rs.up _).up _) ((ks.up _).up _)
      ((rs.bind x).up _) ((rs.up _).bind y) h
  · constructor
    · intro u x b y c i
      obtain ⟨z,g⟩ := u ⟨x,b⟩ ⟨y,c⟩ i
      exact ⟨z.val,z.property,g⟩
    · intro u x y i
      obtain ⟨z,l,g⟩ := u x.val x.property y.val y.property i
      exact ⟨⟨z,l⟩,g⟩

end Foundations.Machine.Query
