import SourceDigits
import FrontFlat
import RetainMeans
import RetainShape
import QueryFields
import FrontGrand
set_option autoImplicit false
namespace Foundations.Machine.SourceMasks
open Agency Tableau Front Sweep Retain Digits
open SourceCols (Pad number numbered)
variable {I : Type} {m : Nat} [DecidableEq I]

def tagger (ought : Bool) (j : I) : Retain.Test I :=
  ⟨Pad,inferInstance,inferInstance,.seq (copy j .tmp .old (by decide))
    (.seq (initial ought) (.seq iterate (.seq (mark false) deliver)))⟩

theorem tagger_run (d : Data I) (ought : Bool) (j : I) (i : Fin m) (h : d j=number i) :
    Writes (tagger ought j) d (Masks.tag (mode ought i)) (40*i.val+60) := by
  have a : Exec (copy j (Reg.tmp (I:=Bool)) .old (by decide)) (Retain.bank d zero [])
      (Retain.bank d (cells i.val 0 [] []) []) (4*(d j).length+3) := by
    apply copy_run
    · rfl
    · rw [h];exact (List.append_nil _).symm
    · intro r e;cases r <;> first | rfl | contradiction
  rw [h,number,bars_len] at a
  let n := i.val+1
  have b := Digits.start d i.val ought
  have c := Digits.written d n [ought,true]
  have r : Exec (mark false) (Retain.bank d (cells 0 0 (enc n ++ [ought,true]) []) [])
      (Retain.bank d (cells 0 0 ((BitSyntax.put n []).reverse ++ [ought,true]) []) []) 1 := by
    rw [← leading]
    apply Fetch.act_eq;intro u;cases u with
    | pad x => cases x <;> rfl
    | _ => rfl
  have z := handed d ((BitSyntax.put n []).reverse ++ [ought,true]) []
  rw [List.reverse_append,List.reverse_reverse,List.append_nil,List.length_append,
    List.length_reverse] at z
  have e := (BitSyntax.put_length n []).2
  rw [first_digit]
  refine (a.within.seq (b.within.seq (c.seq (r.within.seq z.within)))).weaken ?_
  simp only [List.length_cons,List.length_nil,n] at e ⊢
  omega

/-- 统一的底数，足以容纳列包、主体号表和任一模态头。 -/
def scale (f : Formula (Fin m)) := Keys.limit f ^ 4

theorem scaled (f : Formula (Fin m)) : 64 ≤ scale f :=
  Nat.le_trans (large_limit f) (by
    have h := promote (large_limit f) (show 1≤4 by decide)
    rw [Nat.pow_one] at h;exact h)

theorem scale_of (f : Formula (Fin m)) : Keys.limit f ≤ scale f := by
  have h := promote (large_limit f) (show 1≤4 by decide)
  rw [Nat.pow_one] at h;exact h

theorem agents_fits (f : Formula (Fin m)) : m ≤ Keys.limit f := by
  apply Nat.le_trans _ (Keys.packet_limit f)
  rw [BitSyntax.packet,BitSyntax.unary_length];omega

theorem numbered_fits (f : Formula (Fin m)) : (numbered m).length ≤ scale f := by
  let N := Keys.limit f
  have h : 64 ≤ N := large_limit f
  have g : m ≤ N := agents_fits f
  have a := packed_size (fun i : Fin m => number i) (n:=N) (BitSyntax.agentsList m)
    (fun i => by change (bars i.val).length ≤ N;rw [bars_len];omega)
  rw [show (BitSyntax.agentsList m).length=m from BitSyntax.count] at a
  have b : m*(2*N+1) ≤ N*(3*N) := Nat.mul_le_mul g (by omega)
  rw [Nat.mul_left_comm N 3,← Nat.pow_two] at b
  have c : 3*N^2 ≤ N^3 := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 64)) (high h 2)
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_trans c (promote h (by decide : 3≤4))))

theorem number_fits (f : Formula (Fin m)) (i : Fin m) : (number i).length ≤ scale f := by
  rw [number,bars_len]
  exact Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_trans (agents_fits f) (scale_of f))

theorem columns_fits (f : Formula (Fin m)) : (Retain.columns f).length ≤ scale f :=
  Nat.le_trans (column_size f) (promote (large_limit f) (by decide : 3≤4))

theorem tag_fits (f : Formula (Fin m)) (ought : Bool) (i : Fin m) :
    (Masks.tag (mode ought i)).length ≤ scale f := by
  rw [first_digit,List.length_cons,List.length_cons]
  have a := (BitSyntax.put_length (i.val+1) []).2
  rw [List.length_nil] at a
  have b := agents_fits f
  have h := high (large_limit f) 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at h
  apply Nat.le_trans _ (promote (large_limit f) (by decide : 2≤4))
  omega

end Foundations.Machine.SourceMasks
