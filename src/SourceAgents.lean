import SourceCols
import FrontFields
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Agency Tableau Sweep Retain Front
variable {I A : Type} {m : Nat}

def number (i : Fin m) := bars i.val

def numbered (m : Nat) := pack number (BitSyntax.agentsList m)

theorem numbered_step (n : Nat) :
    numbered (n+1)=Fetch.field (bars n) ++ numbered n := by
  have h (l : List (Fin n)) : pack number (l.map Fin.castSucc)=pack number l := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,pack,pack,ih];rfl
  rw [numbered,BitSyntax.agentsList,pack,h];rfl

def register (n t : Nat) (w : Word) : Data Pad :=
  mem zero [] (bars n) w [] (bars t) [] [] []

def emitNum : Cmd (Port I Pad) := .loop (fun v => (v (.pad .old)).isSome)
  (.seq (.act fun _ i => match i with
    | .pad .old => .pop
    | .pad .tmp | .out => .push true
    | _ => .keep)
    (.act fun _ i => match i with | .out => .push true | _ => .keep))

def refill : Cmd (Port I Pad) := .loop (fun v => (v (.pad .tmp)).isSome)
  (.act fun _ i => match i with
    | .pad .old => .push true
    | .pad .tmp => .pop
    | _ => .keep)

def nextNum : Cmd (Port I Pad) :=
  .seq (.act fun _ i => match i with
    | .pad .src => .pop
    | .out => .push false
    | _ => .keep)
    (.seq emitNum (.seq refill
      (.act fun _ i => match i with | .pad .old => .push true | _ => .keep)))

def enumerate : Cmd (Port I Pad) :=
  .loop (fun v => decide (v (.pad .src)=some true)) nextNum

variable (d : Data I) (w v : Word) (n t : Nat)

theorem emitted : Exec emitNum (Retain.bank d (register n t w) v)
    (Retain.bank d (register 0 (t+n) w) (marks (2*n) ++ v)) (4*n+1) := by
  induction n generalizing t v with
  | zero => exact .done rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,marks_add,List.append_assoc,
      show t+(n+1)=t+1+n by omega,show 4*(n+1)+1=3+(4*n+1)+1 by omega]
    refine .more rfl (.seq (n:=1) (m:=1)
      (u:=Retain.bank d (register n (t+1) w) (true::v)) ?_ ?_) (ih (true::true::v) (t+1))
    all_goals
      apply Fetch.act_eq
      intro i;cases i with
      | pad r => cases r <;> rfl
      | _ => rfl

theorem refilled : Exec refill (Retain.bank d (register n t w) v)
    (Retain.bank d (register (n+t) 0 w) v) (2*t+1) := by
  induction t generalizing n with
  | zero => exact .done rfl
  | succ t ih =>
    rw [show n+(t+1)=n+1+t by omega,show 2*(t+1)+1=1+(2*t+1)+1 by omega]
    refine .more rfl ?_ (ih (n+1))
    apply Fetch.act_eq
    intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

theorem field_bars : Fetch.field (bars n) ++ v = marks (2*n) ++ false::v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change true::true::(Fetch.field (bars n) ++ v)=_
    rw [ih];rfl

theorem step_num :
    Exec nextNum (Retain.bank d (register n 0 (true::w)) (numbered n))
      (Retain.bank d (register (n+1) 0 w) (numbered (n+1))) (6*n+7) := by
  rw [numbered_step,field_bars,show 6*n+7=1+(4*n+1+(2*n+1+1+1)+1)+1 by omega]
  have a := emitted d w (false::numbered n) n 0
  have b := refilled d w (marks (2*n) ++ false::numbered n) 0 n
  rw [Nat.zero_add] at a b
  refine .seq (n:=1) ?_ (.seq a (.seq (n:=2*n+1) (m:=1) b ?_))
  all_goals
    apply Fetch.act_eq
    intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

theorem enumerated (k : Nat) (le : n+t≤k) :
    Within enumerate (Retain.bank d (register n 0 (BitSyntax.unary t w)) (numbered n))
      (Retain.bank d (register (n+t) 0 (false::w)) (numbered (n+t))) (t*(6*k+8)+1) := by
  induction t generalizing n with
  | zero => exact ⟨1,.done rfl,by omega⟩
  | succ t ih =>
    obtain ⟨_,a,b⟩ := ih (n+1) (by omega)
    rw [show n+(t+1)=n+1+t by omega,Nat.succ_mul t]
    exact ⟨_,.more rfl (step_num d _ _) a,by omega⟩

variable [DecidableEq I]

def agents (k : I) : Retain.Test I :=
  ⟨Pad,inferInstance,inferInstance,.seq (copy k .tmp .src (by decide))
    (.seq enumerate (.seq (erase .old) (erase .src)))⟩

theorem agents_raw (k : I) (f : Formula (Fin m)) (h : d k=BitSyntax.packet f) :
    Writes (agents k) d (numbered m) (6*(d k).length + m*(6*m+8)+10) := by
  have a : Exec (copy k (Reg.tmp (I:=Bool)) .src (by decide))
      (Retain.bank d zero []) (Retain.bank d (register 0 0 (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro i ne;cases i <;> first | rfl | contradiction
  let y := BitSyntax.write f []
  have b := enumerated d y 0 m m (by omega)
  rw [Nat.zero_add] at b
  have c : Exec (erase (Reg.old (I:=Bool)))
      (Retain.bank d (register m 0 (false::y)) (numbered m))
      (Retain.bank d (register 0 0 (false::y)) (numbered m)) (2*(bars m).length+1) := by
    apply erase_run
    · rfl
    · intro i ne;cases i <;> first | rfl | contradiction
  have r : Exec (erase (Reg.src (I:=Bool)))
      (Retain.bank d (register 0 0 (false::y)) (numbered m))
      (Retain.bank d zero (numbered m)) (2*(false::y).length+1) := by
    apply erase_run
    · rfl
    · intro i ne;cases i <;> first | rfl | contradiction
  rw [h] at a ⊢
  obtain ⟨_,e,l⟩ := b
  refine ⟨_,.seq a (.seq e (.seq c r)),?_⟩
  simp only [bars_len,BitSyntax.packet,BitSyntax.unary_length,List.length_cons,y]
  omega

theorem agents_run (k : I) (f : Formula (Fin m)) (h : d k = BitSyntax.packet f) :
    Writes (agents k) d (pack (fun i : Fin m => bars i.val) (BitSyntax.agentsList m))
      (Keys.limit f ^ 10) := by
  apply Writes.weaken (agents_raw d k f h)
  let x := Keys.limit f
  have a : (d k).length ≤ x := by rw [h]; exact Keys.packet_limit f
  have b : m ≤ x := by rw [h,BitSyntax.packet,BitSyntax.unary_length] at a;omega
  have l : 2 ≤ x := Nat.le_trans (TotalCost.large f) (Keys.cap_limit f)
  have r : m*(6*m+8) ≤ x*(10*x) := Nat.mul_le_mul b (by omega)
  rw [Nat.mul_left_comm x 10,← Nat.pow_two] at r
  have g : x ≤ x^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have z : 256*x^2 ≤ x^10 := by
    rw [show 10=8+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 8)
  exact Nat.le_trans (by omega) z

end Foundations.Machine.SourceCols
