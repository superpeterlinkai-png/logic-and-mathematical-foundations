import SourceAgents
import SourceWrites
import ActionMasks
set_option autoImplicit false
namespace Foundations.Machine.SourceMasks
open Tableau Agency Sweep Retain Front
open SourceCols (Pad number)
variable {I : Type} {m : Nat}

/-- 先写模式数的最低位。其余位恰好是主体号加一的二进制展开。 -/
def mode (ought : Bool) (i : Fin m) : Mode (Fin m) :=
  if ought then .ought i else .stit i

theorem first_digit (ought : Bool) (i : Fin m) :
    Masks.tag (mode ought i) = true::ought::BitSyntax.put (i.val+1) [] := by
  unfold Masks.tag
  cases ought <;> simp only [mode,Bool.false_eq_true,if_false,if_true,BitSyntax.mode] <;>
    rw [BitSyntax.put,dif_neg (by omega)]
  · rw [decide_eq_false (by omega),show (2*i.val+2)/2=i.val+1 by omega]
  · rw [decide_eq_true (by omega),show (2*i.val+3)/2=i.val+1 by omega]

namespace Digits
def cells (n t : Nat) (xs p : Word) : Data Pad :=
  mem zero [] (bars n) [] [] (bars t) xs p []

def initial (b : Bool) : Cmd (Port I Pad) := .seq
  (.act fun _ i => match i with
    | .pad .old | .pad .dst => .push true
    | _ => .keep)
  (.act fun _ i => match i with | .pad .dst => .push b | _ => .keep)

/-- 成对消去一进制标记，余下的单个标记给出奇偶位。 -/
def half : Cmd (Port I Pad) := .loop (fun v => (v (.pad .old)).isSome) (.seq
  (.act fun _ i => match i with | .pad .old => .pop | _ => .keep)
  (.act fun v i => match i with
    | .pad .old => .pop
    | .pad .tmp => if (v (.pad .old)).isSome then .push true else .keep
    | .pad .query => if (v (.pad .old)).isSome then .keep else .push true
    | _ => .keep))

def commit : Cmd (Port I Pad) := .act fun v i => match i with
  | .pad .query => .pop
  | .pad .dst => .push (v (.pad .query)).isSome
  | _ => .keep

def mark (b : Bool) : Cmd (Port I Pad) :=
  .act fun _ i => match i with | .pad .dst => .push b | _ => .keep

def digit : Cmd (Port I Pad) :=
  .seq (mark true) (.seq half (.seq commit SourceCols.refill))

def iterate : Cmd (Port I Pad) := .loop (fun v => (v (.pad .old)).isSome) digit

def deliver : Cmd (Port I Pad) := .loop (fun v => (v (.pad .dst)).isSome)
  (.act fun v i => match i with
    | .pad .dst => .pop
    | .out => Fetch.save (v (.pad .dst))
    | _ => .keep)

variable (d : Data I) (n t : Nat) (xs : Word)

theorem start (b : Bool) : Exec (initial b) (Retain.bank d (cells n 0 [] []) [])
    (Retain.bank d (cells (n+1) 0 [b,true] []) []) 3 := by
  refine .seq (n:=1) (m:=1) (u:=Retain.bank d (cells (n+1) 0 [true] []) []) ?_ ?_
  all_goals
    apply Fetch.act_eq;intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

theorem halved : Exec half (Retain.bank d (cells n t xs []) [])
    (Retain.bank d (cells 0 (t+n/2) xs (bars (n%2))) []) (4*((n+1)/2)+1) := by
  induction n using Nat.strongInductionOn generalizing t with
  | ind n ih =>
    cases n with
    | zero => exact .done rfl
    | succ n =>
      cases n with
      | zero =>
        refine .more (n:=3) (m:=1) rfl (.seq (n:=1) (m:=1) (u:=Retain.bank d (cells 0 t xs []) []) ?_ ?_)
          (.done rfl)
        all_goals
          apply Fetch.act_eq;intro i;cases i with
          | pad r => cases r <;> rfl
          | _ => rfl
      | succ n =>
        have z := ih n (by omega) (t+1)
        rw [show t+(n+1+1)/2=t+1+n/2 by omega,show (n+1+1)%2=n%2 by omega,
          show 4*((n+1+1+1)/2)+1=3+(4*((n+1)/2)+1)+1 by omega]
        refine .more rfl (.seq (n:=1) (m:=1)
          (u:=Retain.bank d (cells (n+1) t xs []) []) ?_ ?_) z
        all_goals
          apply Fetch.act_eq;intro i;cases i with
          | pad r => cases r <;> rfl
          | _ => rfl

theorem restored : Exec SourceCols.refill (Retain.bank d (cells n t xs []) [])
    (Retain.bank d (cells (n+t) 0 xs []) []) (2*t+1) := by
  induction t generalizing n with
  | zero => exact .done rfl
  | succ t ih =>
    rw [show n+(t+1)=n+1+t by omega,show 2*(t+1)+1=1+(2*t+1)+1 by omega]
    refine .more rfl ?_ (ih (n+1))
    apply Fetch.act_eq; intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

theorem committed : Exec commit (Retain.bank d (cells 0 (n/2) xs (bars (n%2))) [])
    (Retain.bank d (cells 0 (n/2) (decide (n%2=1)::xs) []) []) 1 := by
  have a : n%2=0 ∨ n%2=1 := by omega
  rcases a with e|e <;> rw [e] <;> apply Fetch.act_eq <;> intro i <;> cases i with
  | pad r => cases r <;> rfl
  | _ => rfl

theorem one : Within digit (Retain.bank d (cells n 0 xs []) [])
    (Retain.bank d (cells (n/2) 0 (decide (n%2=1)::true::xs) []) []) (4*n+10) := by
  have a : Exec (mark true) (Retain.bank d (cells n 0 xs []) [])
      (Retain.bank d (cells n 0 (true::xs) []) []) 1 := by
    apply Fetch.act_eq; intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl
  have b := halved d n 0 (true::xs)
  have c := restored d 0 (n/2) (decide (n%2=1)::true::xs)
  rw [Nat.zero_add] at b c
  exact ⟨_,.seq a (.seq b (.seq (committed ..) c)),by omega⟩

def enc (n : Nat) := ((BitSyntax.put n []).reverse).drop 1

theorem terminal (k : Nat) : ∃ w, (BitSyntax.put k []).reverse = false::w := by
  induction k using Nat.strongInductionOn with
  | ind k ih =>
    rw [BitSyntax.put];split
    · exact ⟨[],rfl⟩
    · obtain ⟨w,z⟩ := ih (k/2) (by omega)
      rw [List.reverse_cons,List.reverse_cons,z]
      exact ⟨_,rfl⟩

theorem leading : false::enc n=(BitSyntax.put n []).reverse := by
  obtain ⟨w,z⟩ := terminal n
  rw [enc,z];rfl

theorem encoded (h : n≠0) :
    enc n = enc (n/2) ++ [decide (n%2=1),true] := by
  obtain ⟨w,z⟩ := terminal (n/2)
  unfold enc
  conv => lhs; rw [BitSyntax.put,dif_neg h]
  rw [List.reverse_cons,List.reverse_cons,z]
  simp [List.append_assoc]

theorem written : Within iterate (Retain.bank d (cells n 0 xs []) [])
    (Retain.bank d (cells 0 0 (enc n ++ xs) []) []) (24*n+1) := by
  induction n using Nat.strongInductionOn generalizing xs with
  | ind n ih =>
    cases n with
    | zero => exact ⟨_,.done rfl,Nat.le_refl _⟩
    | succ n =>
      obtain ⟨_,a,b⟩ := one d (n+1) xs
      obtain ⟨_,e,l⟩ := ih ((n+1)/2) (by omega) (decide ((n+1)%2=1)::true::xs)
      rw [encoded _ (by omega),List.append_assoc]
      exact ⟨_,.more rfl a e,by omega⟩

theorem handed (w : Word) : Exec deliver (Retain.bank d (cells 0 0 xs []) w)
    (Retain.bank d zero (xs.reverse ++ w)) (2*xs.length+1) := by
  induction xs generalizing w with
  | nil =>
    have e : cells 0 0 [] []=zero := by funext i;cases i <;> rfl
    rw [e];exact .done rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*xs.length.succ+1=1+(2*xs.length+1)+1 by omega]
    refine .more rfl ?_ (ih (b::w))
    apply Fetch.act_eq;intro i;cases i with
    | pad r => cases r <;> rfl
    | _ => rfl

end Digits
end Foundations.Machine.SourceMasks
