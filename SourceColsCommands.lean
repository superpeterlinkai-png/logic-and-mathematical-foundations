import SourceColsLoop
import RetainScan
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Tableau Agency Sweep Retain Front
variable {I : Type} {m : Nat}

/-- 用与筛表相同的复制和清理接线，保留任意长度的输出。 -/
def mapper [DecidableEq I] (k : I) (size : Bool) : Retain.Test I :=
  Retain.scan k (mapKeys size) Enum.bool inferInstance

abbrev Pad := Sweep.Reg Bool

theorem map_word [DecidableEq I] (d : Data I) (k : I) (size : Bool)
    (xs : List (Formula (Fin m))) (h : d k=pack Keys.key xs) :
    Writes (mapper k size) d (stream size xs) (44*(d k).length+6*xs.length+13) := by
  have a : Exec (copy k (Reg.tmp (I:=Bool)) .src (by intro e;cases e))
      (Retain.bank d zero []) (Retain.bank d (scratch [] (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  have e : Within (mapKeys size) (state (S:=Bool) d [] (d k) [])
      (state d [] (d k) (stream size xs)) (38*(d k).length+6*xs.length+5) := by
    rw [h]
    exact map_run _ size xs
  have b := frame.bounded zero e
  rw [frame_eq,frame_eq] at b
  let v := stream size xs
  have c : Exec (erase (Reg.old (I:=Bool))) (Retain.bank d (scratch [] (d k)) v)
      (Retain.bank d (scratch [] (d k)) v) 1 := by
    exact .done rfl
  have z : Exec (erase (Reg.src (I:=Bool))) (Retain.bank d (scratch [] (d k)) v)
      (Retain.bank d zero v) (2*(d k).length+1) := by
    apply erase_run
    · rfl
    · intro j ne;cases j <;> first | rfl | contradiction
  obtain ⟨_,ex,le⟩ := b
  exact ⟨_,.seq a (.seq ex (.seq c z)),by omega⟩

/-- 从原包头的主体数再给宽度补 m 个标记。 -/
def header : Cmd (Port I Pad) :=
  .loop (fun v => decide (v (.pad .src)=some true))
    (.act fun _ i => match i with
    | .pad .src => .pop
    | .out => .push true
    | _ => .keep)

theorem header_run (d : Data I) (w v : Word) (n : Nat) :
    Exec header (Retain.bank d (scratch [] (BitSyntax.unary n w)) v)
      (Retain.bank d (scratch [] (false::w)) (marks n ++ v)) (2*n+1) := by
  induction n generalizing v with
  | zero => exact .done rfl
  | succ n ih =>
    rw [marks_add n 1,List.append_assoc,show 2*n.succ+1=1+(2*n+1)+1 by omega]
    refine .more rfl ?_ (ih (true::v))
    apply Fetch.act_eq; intro i
    cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

variable [DecidableEq I]

def addAgents (k : I) : Cmd (Port I Pad) :=
  .seq (copy k .tmp .src (by decide)) (.seq header (erase .src))

theorem append_run (d : Data I) (j : I) (v : Word) (f : Formula (Fin m))
    (h : d j=BitSyntax.packet f) :
    Within (addAgents j) (Retain.bank d zero v) (Retain.bank d zero (marks m ++ v)) (6*(d j).length+7) := by
  have a : Exec (copy j (Reg.tmp (I:=Bool)) .src (by decide))
      (Retain.bank d zero v) (Retain.bank d (scratch [] (d j)) v) (4*(d j).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro i ne;cases i <;> first | rfl | contradiction
  let w := BitSyntax.write f []
  have e := header_run d w v m
  have z : Exec (erase (Reg.src (I:=Bool))) (Retain.bank d (scratch [] (false::w)) (marks m ++ v))
      (Retain.bank d zero (marks m ++ v)) (2*(false::w).length+1) := by
    apply erase_run
    · rfl
    · intro i ne;cases i <;> first | rfl | contradiction
  rw [h] at a ⊢
  refine ⟨_,.seq a (.seq e z),?_⟩
  simp only [BitSyntax.packet,BitSyntax.unary_length,List.length_cons,w]
  omega

def stitBits (k : I) : Retain.Test I := mapper k false

def rowMarks (k j : I) : Retain.Test I :=
  ⟨Pad,inferInstance,inferInstance,.seq (mapper k true).code (addAgents j)⟩

theorem flags_raw (d : Data I) (k : I) (f : Formula (Fin m)) (h : d k=pack Keys.key (parts f)) :
    Writes (stitBits k) d ((parts f).map isStit) (44*(d k).length+6*(parts f).length+13) := by
  rw [← stit_stream]
  exact map_word d k false _ h

theorem width_raw (d : Data I) (k j : I) (f : Formula (Fin m)) (h : d k=pack Keys.key (parts f))
    (p : d j=BitSyntax.packet f) :
    Writes (rowMarks k j) d (marks (Bound.width f))
      (44*(d k).length+6*(parts f).length+6*(d j).length+21) := by
  have a := map_word d k true (parts f) h
  have b := append_run d j (stream true (parts f)) f p
  rw [width_eq,marks_add,← size_stream]
  exact (Within.seq a b).weaken (by omega)

end Foundations.Machine.SourceCols
