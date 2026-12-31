import RetainZip
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Tableau.Bound Tableau.LocalCost.Storage Agency
attribute [local instance] columnEnum Enum.eqDec readDec
variable {A I : Type} {m : Nat} {f : Formula (Fin m)}

theorem column_list (f : Formula (Fin m)) :
    (Enum.vals (A:=Col f)).map Subtype.val = parts f := by
  have go : ∀ l : List (Formula (Fin m)), (∀ p ∈ l, p ∈ parts f) →
      (Enum.select (fun p => p ∈ parts f) l).map Subtype.val = l := by
    intro l
    induction l with
    | nil => intro _;rfl
    | cons x l ih =>
      intro w
      rw [Enum.select,dif_pos (w x (.head _)),List.map_cons,ih (fun p h => w p (.tail _ h))]
  exact go _ (fun _ h => h)

def colKey (j : Col f) := Keys.key j.val

theorem pack_map {B : Type} (key : B → Word) (g : A → B) (l : List A) :
    Sweep.pack (key ∘ g) l = Sweep.pack key (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,Sweep.pack,Sweep.pack,ih];rfl

def columns (f : Formula (Fin m)) := Sweep.pack Keys.key (parts f)

theorem columns_eq (f : Formula (Fin m)) :
    columns f = Sweep.pack (colKey (f:=f)) Enum.vals := by
  exact ((pack_map Keys.key Subtype.val (Enum.vals (A:=Col f))).trans
    (congrArg (Sweep.pack Keys.key) (column_list f))).symm

theorem column_bit (x : Row f) (j : Col f) :
    x.1.1 j = decide (readBit x j.val) := by
  rw [Bool.eq_iff_iff,decide_eq_true_iff,readBit,dif_pos j.property]

theorem row_bits (x : Row f) :
    Keys.vector x.1.1 = (parts f).map (fun p => decide (readBit x p)) := by
  rw [Keys.vector,← column_list f,List.map_map]
  exact congrArg (fun g => (Enum.vals (A:=Col f)).map g) (funext (column_bit x))

theorem decode_zipped [DecidableEq A] (l : List A) (f : A → Bool) (x : A) :
    decode (zipped l f) x = if x ∈ l then f x else false := by
  induction l with
  | nil => simp [zipped,decode]
  | cons a l ih =>
    change decode ((a,f a)::zipped l f) x = _
    by_cases e : x=a <;> simp [decode,e,ih]

theorem decode_row (x : Row f) (p : Formula (Fin m)) :
    decode (zipped (parts f) (fun q => decide (readBit x q))) p = decide (readBit x p) := by
  rw [decode_zipped]
  by_cases h : p ∈ parts f
  · rw [if_pos h]
  · rw [if_neg h,Bool.eq_iff_iff,decide_eq_true_iff,readBit,dif_neg h]

theorem read_bit [DecidableEq I] (d : Data I) (k i j : I) (x : Row f)
    (p : Formula (Fin m)) (t : Word)
    (a : d k = Sweep.pack Keys.key (parts f)) (b : d i = Keys.vector x.1.1 ++ t)
    (c : d j = Keys.key p) :
    Eval (read k i j) d (decide (readBit x p))
      (35*(d k).length+6*(d i).length+6*(d j).length+28) := by
  rw [row_bits] at b
  have e := read_run d k i j Keys.key Keys.key_eq (parts f)
    (fun q => decide (readBit x q)) p t a b c
  rw [decode_row] at e
  exact e

theorem column_key_small (j : Col f) : (colKey j).length ≤ Keys.limit f := by
  apply Nat.le_trans (Keys.part_size _ _ j.property)
  apply Nat.le_trans _ (Keys.packet_limit f)
  rw [BitSyntax.packet,BitSyntax.unary_length]
  unfold Keys.key;omega

theorem large_limit (f : Formula (Fin m)) : 64 ≤ Keys.limit f :=
  Nat.le_trans (by decide : 64 ≤ TotalCost.tower 3) (TotalCost.mono (by omega))

theorem column_size (f : Formula (Fin m)) : (columns f).length ≤ Keys.limit f ^ 3 := by
  have k : (Enum.vals (A:=Col f)).length ≤ Keys.limit f :=
    Nat.le_trans (TotalCost.cols f) (Keys.cap_limit f)
  have h := large_limit f
  rw [columns_eq]
  apply Nat.le_trans (Sweep.packed_size colKey _ column_key_small)
  apply LocalCost.feed k
  have g : 64*Keys.limit f ≤ Keys.limit f^2 := by
    rw [Nat.pow_succ,Nat.pow_one,Nat.mul_comm];exact Nat.mul_le_mul_left _ h
  omega

end Foundations.Machine.Retain
