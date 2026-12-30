import ColumnLocalRead

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Recall Encoding BitSyntax
attribute [local instance] Tableau.Enum.eqDec
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}
variable {q r : ∀ x, Bridge.Row (f x)} {U : ∀ x, Bridge.Mask (f x)}

/-- At a next or until occurrence, compare the corresponding bits on the
    two rows. The left argument of until is its goal. -/
theorem K.link (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (hg : K n a (fun x => PrintLower.raw (g x)))
    (m : ∀ x, g x ∈ Layers.parts (f x))
    (hq : K n a (fun x => Keys.vector (q x)))
    (hr : K n a (fun x => Keys.vector (r x))) :
    Testable n a (fun x => Bridge.link (q x) (r x) (g x)) := by
  have u := h.label hg m hq
  have v := h.label hg m hr
  have cols := h.familyCols
  refine Testable.iff ((cols.all (p:=fun x => Local.following (q x) (r x) (g x)) ?_).both
    ((cols.product cols).all (p:=fun x => Local.untilClause (q x) (r x) (g x)) ?_))
      (fun x => Local.link_iff _ _ (m x))
  · intro Y j d z back key
    have e := (hg.atBase back).formEq key.colRaw.formNext
    have b := (h.atBase back).label key.colRaw (fun y => (z y).property) (hr.atBase back)
    exact e.imp ((u.atBase back).equiv b)
  · intro Y j d z back key
    have left := key.fst.colRaw
    have right := key.snd.colRaw
    have e := (hg.atBase back).formEq (left.formUntil right)
    have b := (h.atBase back).label left (fun y => (z y).1.property) (hq.atBase back)
    have c := (h.atBase back).label right (fun y => (z y).2.property) (hq.atBase back)
    exact e.imp ((u.atBase back).equiv (b.either (c.both (v.atBase back))))

/-- The mask ranges over exactly the enumerated rows. In particular the
    box clause tests every selected row, including rows with repeated keys. -/
theorem K.one (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (l : ∀ x, (packet (embed (Fin 1) (f x))).length ≤ n x)
    (hg : K n a (fun x => PrintLower.raw (g x)))
    (m : ∀ x, g x ∈ Layers.parts (f x))
    (hq : K n a (fun x => Keys.vector (q x)))
    (hU : K n a (fun x => Keys.vector (U x))) :
    Testable n a (fun x => Bridge.localTest (Bridge.holds (U x)) (q x) (g x)) := by
  have u := h.label hg m hq
  have cols := h.familyCols
  have rows := (Input.mk h l).rows
  refine Testable.iff ((cols.all (p:=fun x => Local.negative (q x) (g x)) ?_).both
    (((cols.product cols).all (p:=fun x => Local.conjunction (q x) (g x)) ?_).both
      (cols.all (p:=fun x => Local.historical (U x) (q x) (g x)) ?_)))
    (fun x => Local.local_iff _ _ (m x))
  · intro Y j d z back key
    have e := (hg.atBase back).formEq key.colRaw.formNeg
    have b := (h.atBase back).label key.colRaw (fun y => (z y).property) (hq.atBase back)
    exact e.imp ((u.atBase back).equiv b.neg)
  · intro Y j d z back key
    have left := key.fst.colRaw
    have right := key.snd.colRaw
    have e := (hg.atBase back).formEq (left.formConj right)
    have b := (h.atBase back).label left (fun y => (z y).1.property) (hq.atBase back)
    have c := (h.atBase back).label right (fun y => (z y).2.property) (hq.atBase back)
    exact e.imp ((u.atBase back).equiv (b.both c))
  · intro Y j d z back key
    have e := (hg.atBase back).formEq key.colRaw.formBox
    refine e.imp ((u.atBase back).equiv ((rows.atBase back).all
      (p:=fun y w => Bridge.holds (U (j y)) w → Bridge.bit w (z y).val) ?_))
    intro Z k d' w sub vec
    have base := back.trans sub
    have a₁ := (h.atBase base).maskEntry (fun v => l (j (k v))) (hU.atBase base) vec
    have b := (h.atBase base).label (key.colRaw.atBase sub)
      (fun v => (z (k v)).property) vec
    exact a₁.imp b

end Foundations.Machine.Bounded
