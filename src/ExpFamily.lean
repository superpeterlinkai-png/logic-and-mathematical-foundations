import ExpTests
import ColumnRows
import Lasso
import BridgeGates
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Front Sweep
variable {A B : X → Type} [∀ x, Enum (A x)] [∀ x, Enum (B x)]
  {k : (x:X) → A x → Word} {l : (x:X) → B x → Word}

theorem Family.size (h : Family n a k) :
    K n a (fun x => bars (Enum.vals (A:=A x)).length) := by
  have g := Listed.item h
  have e {T : Type} (s : List T) : concat (fun _ => [true]) s = bars s.length := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [concat,ih];rfl
  exact (Listed.flat (o:=fun _ _ => [true]) h (g.lit _)).eq (fun _ => e _)

theorem Family.repeat (h : Family n a k) (r : K n a b) :
    K n a (fun x => bars ((Enum.vals (A:=A x)).length * (b x).length)) := by
  have g := Listed.item h
  have h₁ := Listed.flat (o:=fun x _ => b x) h
    (g.fst.thenK (r.pull Sigma.fst))
  exact h₁.length.eq (fun x => by
    rw [Poly.concat_copies];apply congrArg bars
    induction Enum.vals (A:=A x) with
    | nil => simp [Poly.copies]
    | cons i s ih =>
      simp only [List.length_cons,Poly.copies,List.length_append,Nat.succ_mul] at *
      omega)

theorem Family.product (h : Family n a k) (g : Family n a l) :
    Family n a (A:=fun x => A x × B x) (fun x z => Bounded.pair (k x z.1) (l x z.2)) := by
  let out := fun x i => pack (fun y => Bounded.pair (k x i) (l x y)) Enum.vals
  have e {T U : Type} (key : T → Word) (lab : U → Word) (s : List T) (t : List U) :
      concat (fun i => pack (fun y => Bounded.pair (key i) (lab y)) t) s =
      pack (fun z => Bounded.pair (key z.1) (lab z.2)) (Enum.cross Prod.mk s t) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [concat,Enum.cross,pack_append,ih]
      have eq : pack (fun z => Bounded.pair (key z.1) (lab z.2)) ((t.map (Prod.mk x))) =
          pack (fun y => Bounded.pair (key x) (lab y)) t := by
        clear ih;induction t <;> simp [pack, *]
      rw [eq]
  have u := Listed.item h
  have q := g.atBase (j:=Sigma.fst) ⟨u.fst⟩
  have r := Listed.item q
  have m := Listed.flat (o:=fun (z:Item (fun x => Enum.vals (A:=A x))) y => Fetch.field (Bounded.pair (k z.1 z.2.val) (l z.1 y))) q
    ((r.fst.thenK (u.snd.pull Sigma.fst)).pair r.snd |>.field)
  have eq {T : Type} (key : T → Word) (s : List T) :
      concat (fun i => Fetch.field (key i)) s = pack key s := by
    induction s <;> simp [concat,pack, *]
  have n₀ := Listed.flat (o:=out) h (m.eq (fun z => eq
    (fun y => Bounded.pair (k z.1 z.2.val) (l z.1 y)) _))
  exact n₀.eq (fun x => e (k x) (l x) _ _)

open Bridge Recall Encoding
variable {φ : X → BForm}

structure Input (n : X → Nat) (a : X → Word) (φ : X → BForm) : Prop where
  text : K n a (fun x => BitSyntax.packet (embed (Fin 1) (φ x)))
  bound : ∀ x, (BitSyntax.packet (embed (Fin 1) (φ x))).length ≤ n x

namespace Input
variable {d : Y → Word} {j : Y → X}
theorem map (h : Input n a φ) (r : LinkTo n a d j) :
    Input (fun y => n (j y)) d (fun y => φ (j y)) := ⟨h.text.atBase r,fun y => h.bound (j y)⟩
theorem rows (h : Input n a φ) : Family n a (A:=fun x => Bridge.Row (φ x)) (fun _ => Keys.vector) :=
  h.text.rows h.bound
theorem columns (h : Input n a φ) : Family n a (A:=fun x => Bridge.Col (φ x)) (fun _ => Fragment.colKey) :=
  h.text.rowColumns
theorem width (h : Input n a φ) : K n a (fun x => bars (W (φ x))) := by
  have r := h.rows
  have t := r.repeat (h.columns.size.mark true)
  exact (r.size.cat (t.cat t)).eq (fun x => by
    rw [Poly.bars_cat,Poly.bars_cat,List.length_cons,bars_len]
    have z := Fragment.column_size (φ x)
    unfold Bound.size at z
    rw [z]
    unfold W Lasso.width
    rw [Nat.two_mul,Nat.add_mul])
end Input

end Foundations.Machine.Bounded
