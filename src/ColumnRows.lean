import ColumnParseColumns
import Bridge
import FrontValues
import RetainBits

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Tableau Encoding Recall BitSyntax
variable {X : Type} {n : X → Nat} {a : X → Word} {f : X → BForm}

namespace Fragment

theorem raw_inj (f g : BForm) : PrintLower.raw f = PrintLower.raw g ↔ f=g := by
  rw [PrintLower.raw,PrintLower.raw,Keys.key_eq]
  induction f generalizing g <;> cases g <;> simp [embed, *]

def colKey {f : BForm} (j : Bridge.Col f) := PrintLower.raw j.val

theorem col_inj {f : BForm} (i j : Bridge.Col f) : colKey i=colKey j ↔ i=j := by
  rw [colKey,colKey,raw_inj]
  exact ⟨Subtype.eq,fun e => e ▸ rfl⟩

theorem column_list (f : BForm) :
    (Enum.vals (A:=Bridge.Col f)).map Subtype.val = Layers.parts f := by
  have go : ∀ l : List BForm, (∀ p ∈ l, p ∈ Layers.parts f) →
      (Enum.select (fun p => p ∈ Layers.parts f) l).map Subtype.val = l := by
    intro l
    induction l with
    | nil => intro _;rfl
    | cons x l ih =>
      intro w
      rw [Enum.select,dif_pos (w x (.head _)),List.map_cons,ih (fun p h => w p (.tail _ h))]
  exact go _ (fun _ h => h)

theorem columns_eq (f : BForm) :
    Sweep.pack PrintLower.raw (Layers.parts f) = Sweep.pack (colKey (f:=f)) Enum.vals :=
  ((Retain.pack_map PrintLower.raw Subtype.val (Enum.vals (A:=Bridge.Col f))).trans
    (congrArg (Sweep.pack PrintLower.raw) (column_list f))).symm

theorem column_size (f : BForm) : Bound.size (Bridge.Col f) = nodes f := by
  have h := congrArg List.length (column_list f)
  rw [List.length_map,Layers.size] at h
  exact h

theorem nodes_le (f : BForm) : nodes f ≤ (packet (embed (Fin 1) f)).length := by
  have l := (bytes (embed (Fin 1) f) [] (Nat.le_refl _)).1
  rw [Integration.embed_size] at l
  rw [packet,unary_length]
  omega

theorem power (k : Nat) : IsPoly (fun n => n^k) := by
  induction k with
  | zero => exact .const 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact .mul ih .id

end Fragment

/-- The normalization pass in Masks.vectors reads equal keys consistently.
    The table still includes repeated rows and repeated columns. -/
theorem K.enumerateVectors {A : X → Type} [∀ x, Enum (A x)] [∀ x, DecidableEq (A x)]
    (key : ∀ x, A x → Word) (inj : ∀ x i j, key x i = key x j ↔ i=j)
    (h : K n a (fun x => Sweep.pack (key x) Enum.vals))
    (r : Small n (fun x => 2^Bound.size (A x))) :
    K n a (fun x => Sweep.pack Keys.vector (Enum.vals (A:=A x → Bool))) := by
  let b (x : X) := Sweep.pack (key x) Enum.vals
  let T (x : X) := 256+(b x).length+2^Bound.size (A x)
  have t : Small n T := ((Small.const n 256).add h.size).add r
  refine h.thenK ⟨Front.Masks.all (),_,h.size.add (t.poly (Fragment.power 13)),fun x => ?_⟩
  have u := Front.Masks.vectors (T:=T x) (fun _ : Unit => b x) () (key x) (inj x)
    rfl (Nat.le_trans (Nat.le_add_right _ (b x).length) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_left _ 256) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  exact Tiny.Runs.writes u (Nat.le_refl _)

theorem K.rowColumns (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => Sweep.pack (Fragment.colKey (f:=f x)) Enum.vals) :=
  h.columns.eq (fun x => Fragment.columns_eq (f x))

theorem K.rows_poly (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    {p : Nat → Nat} (hp : IsPoly p)
    (l : ∀ x, (packet (embed (Fin 1) (f x))).length ≤ p (n x)) :
    K n a (fun x => Sweep.pack (fun q : Bridge.Row (f x) => Keys.vector q) Enum.vals) := by
  refine K.enumerateVectors (fun x => Fragment.colKey (f:=f x)) (fun _ => Fragment.col_inj)
    h.rowColumns ⟨p,hp,fun x => ?_⟩
  dsimp only
  rw [Fragment.column_size]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (Fragment.nodes_le _) (l x))

theorem K.rows (h : K n a (fun x => packet (embed (Fin 1) (f x))))
    (l : ∀ x, (packet (embed (Fin 1) (f x))).length ≤ n x) :
    K n a (fun x => Sweep.pack (fun q : Bridge.Row (f x) => Keys.vector q) Enum.vals) :=
  h.rows_poly .id l

end Foundations.Machine.Bounded
