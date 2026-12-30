import QueryModes
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

abbrev O3 (I : Type) := Option (Option (Option I))
def shift (i : I) : O3 I := some (some (some i))

def join (k t l : I) (body : Code (O3 I)) : Code I :=
  checkAll k (checkAll (some t) (checkAll (some (some l))
    (imp (shapeG [] none (some (some none)) (some (some none))) body)))

theorem join_ok {mask hd pair : Fin m → Word} (h : 64 ≤ N)
    (c : Range N d k mask) (e : Range N d t hd) (g : Range N d l pair)
    (w : ∀ i j, (mask i).length=(mask j).length)
    (inj : ∀ i j, mask i=mask j ↔ i=j) (inj' : ∀ i j, hd i=hd j ↔ i=j)
    (eq : ∀ i, pair i=mask i ++ hd i)
    {body : Code (O3 I)} {P : Fin m → Fin m → Prop}
    (run : ∀ i j z, Proves N body (add (add (add d (mask i)) (hd j)) (pair z)) (P i j)) :
    Proves N (join k t l body) d (∀ i, P i i) := by
  apply Proves.change (P:=∀ i j z, pair z=mask i++hd j → P i j)
  · refine c.every (fun i => (e.up _).every (fun j => ((g.up _).up _).every (fun z => ?_) h) h) h
    have a := match_ok (o:=some (some none))
      (((g.up (mask i)).up (hd j)).bind z) (((c.bind i).up _).up _) (y:=hd j)
      (((e.up (mask i)).bind j).up (pair z)) [] (Nat.zero_le _) h
    exact a.implies (run i j z) h
  · refine ⟨fun z i => z i i i (eq i),fun z i j u y => ?_⟩
    rw [eq,Keys.split_at (w u i),inj,inj'] at y
    rw [← y.1,← y.2]
    exact z u

end Foundations.Machine.Query
