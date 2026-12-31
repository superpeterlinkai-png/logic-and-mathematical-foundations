import ColumnLocalSyntax
import FieldRead

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Recall Encoding BitSyntax
attribute [local instance] Tableau.Enum.eqDec
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}
variable {q : ∀ x, Bridge.Row (f x)} {U : ∀ x, Bridge.Mask (f x)}

theorem K.label (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (hg : K n a (fun x => PrintLower.raw (g x)))
    (m : ∀ x, g x ∈ Layers.parts (f x))
    (hq : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => Bridge.bit (q x) (g x)) := by
  have b := readVector (A:=fun x => Bridge.Col (f x)) (k:=fun _ => Fragment.colKey)
    (q:=q) (z:=fun x => ⟨g x,m x⟩) h.rowColumns hq hg (fun _ => Fragment.col_inj)
  exact b.test.iff (fun x => by rw [Bridge.bit,dif_pos (m x)])

theorem K.maskEntry (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (l : ∀ x, (packet (embed (Fin 1) (f x))).length ≤ n x)
    (hU : K n a (fun x => Keys.vector (U x)))
    (hq : K n a (fun x => Keys.vector (q x))) :
    Testable n a (fun x => Bridge.holds (U x) (q x)) :=
  (readVector (A:=fun x => Bridge.Row (f x)) (k:=fun _ => Keys.vector)
    (q:=U) (z:=q) (h.rows l) hU hq (fun _ => Keys.vector_injective)).test

end Foundations.Machine.Bounded
