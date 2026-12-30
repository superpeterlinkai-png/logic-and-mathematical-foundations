import ExpBasic
import FrontColumns
import RetainPrint
import TwoFinite

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Agency Alternation BitSyntax Encoding Recall
variable {X : Type} {n : X → Nat} {a : X → Word}

namespace Fragment
open Front Front.Column
open Retain (zero)

/-- Specialize the general bound for the column traversal to its actual
    input length. No truth table is built by this program. -/
theorem columns_run (f : Formula (Fin 1)) :
    Writes (Front.columns ()) (fun _ => packet f)
      (Sweep.pack Keys.key (parts f)) (((packet f).length+256)^10) := by
  let d : Data Unit := fun _ => packet f
  let N := (packet f).length
  have hn : N = 1+1+(write f []).length := unary_length _ _
  have hp : (parts f).length ≤ N := by
    have z := (bytes f [] (Nat.le_refl _)).1
    omega
  have cp : Exec (Retain.copy () (some (Sweep.Reg.tmp : Reg)) (some Sweep.Reg.src)
      (by intro e;cases e)) (Retain.bank d zero []) (state d 0 0 (packet f) [] [] [])
      (4*N+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne
      cases j with
      | none => rfl
      | some q => cases q <;> first | rfl | contradiction
  have b := started d (write f []) 0
  have c := ordered d N f [] [] (by omega) (by omega)
  rw [List.append_nil] at c
  have z := c _ 1 ⟨1,.done rfl,Nat.le_refl _⟩
  have u := finished d 1 (Sweep.pack Keys.key (parts f)).reverse
  rw [List.reverse_reverse,List.length_reverse] at u
  have w := cp.within.seq (b.seq (z.seq u.within))
  exact w.weaken (column_bound N _ 1 _ _ (N+256) (by omega) (by omega) hp
    (by omega) (by unfold Keys.key;omega) (column_length f))

theorem column_poly (k : Nat) : IsPoly (fun n => (n+256)^k) := by
  induction k with
  | zero => exact .const 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact .mul ih (.add .id (.const 256))

theorem part_map (f : BForm) :
    parts (embed (Fin 1) f) = (Layers.parts f).map (embed (Fin 1)) := by
  induction f <;> simp [embed,parts,Layers.parts,List.map_append, *]

theorem column_map (f : BForm) :
    Sweep.pack Keys.key (parts (embed (Fin 1) f)) =
      Sweep.pack PrintLower.raw (Layers.parts f) := by
  rw [part_map]
  generalize Layers.parts f = l
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons,Sweep.pack,Sweep.pack,ih]
    rfl

end Fragment

theorem K.formulaColumns {f : X → Formula (Fin 1)}
    (h : K n a (fun x => packet (f x))) :
    K n a (fun x => Sweep.pack Keys.key (parts (f x))) :=
  h.afterPoly (Front.columns ()) (Fragment.column_poly 10) (fun x => Fragment.columns_run (f x))

/-- Keys in preorder, preserving all occurrences, including repeated subtrees. -/
theorem K.columns {f : X → BForm}
    (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => Sweep.pack PrintLower.raw (Layers.parts (f x))) :=
  (K.formulaColumns (f:=fun x => embed (Fin 1) (f x)) h).eq
    (fun x => Fragment.column_map (f x))

end Foundations.Machine.Bounded
