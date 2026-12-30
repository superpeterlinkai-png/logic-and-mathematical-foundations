import FrontPolyLoop
import SourceDigits
set_option autoImplicit false
namespace Foundations.Machine.Poly
open Alternation Front
open Retain (Port add zero copy copy_run erase erase_run)
open SourceCols (Pad)
open SourceMasks.Digits (cells written handed deliver iterate leading enc)
variable {I : Type}
variable {c : Ctx} {f g : c.X → Word} {n m : c.X → Nat}

theorem Can.bind₂ (a : Can c f) (b : Can c g) {t : c.X → Word}
    (p : Retain.Test (Option (Option c.I))) {q : Nat → Nat}
    (h : IsPoly q) (w : ∀ x, Writes p (add (add (c.data x) (f x)) (g x)) (t x) (q (c.size x))) :
    Can c t := by
  obtain ⟨u,_,v,z⟩ := b
  refine a.bind (Front.bind (lift u) p) (.add (.add (.add v h) (.mul (.const 2) v)) (.const 3)) ?_
  intro x
  exact ((lift_run (z x) (f x)).bind_run (w x)).weaken (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (z x).length) _) _)

namespace At
abbrev Scratch := Area Bool Bool
def shift : Cmd (Port I Scratch) := .loop (fun v => (v (.pad .rev)).isSome)
  (.act fun _ i => match i with
    | .pad .rev | .pad .saved => .pop
    | _ => .keep)

def output : Cmd (Port I Scratch) :=
  .act fun v i => match i with
    | .out => .push ((v (.pad .saved)).getD false)
    | _ => .keep

def count : Cmd (Port I Scratch) := .loop (fun v => (v (.pad .saved)).isSome)
  (.act fun _ i => match i with
    | .pad .saved => .pop
    | .out => .push true
    | _ => .keep)

variable (d : Data I) (x : Word) (i : Nat)

theorem shifted : Exec shift (Retain.bank d (room x (bars i)) [])
    (Retain.bank d (room (x.drop i) []) []) (2*i+1) := by
  induction i generalizing x with
  | zero => exact .done rfl
  | succ i ih =>
    rw [show 2*(i+1)+1=1+(2*i+1)+1 by omega]
    cases x with
    | nil =>
      have e := ih []
      rw [List.drop_nil] at e ⊢
      refine .more rfl ?_ e
      apply Fetch.act_eq;intro j;cases j with
      | pad r => cases r <;> rfl
      | _ => rfl
    | cons a x =>
      refine .more rfl ?_ (ih x)
      apply Fetch.act_eq;intro j;cases j with
      | pad r => cases r <;> rfl
      | _ => rfl

theorem at_head : (x.drop i).head? = x.get? i := by
  induction i generalizing x with
  | zero => cases x <;> rfl
  | succ i ih => cases x with
    | nil => rfl
    | cons a x => exact ih x

theorem selected : Exec output (Retain.bank d (room (x.drop i) []) [])
    (Retain.bank d (room (x.drop i) []) [(x.get? i).getD false]) 1 := by
  rw [← at_head]
  apply Fetch.act_eq; intro j; cases j with
  | pad r => cases r <;> rfl
  | _ => rfl

theorem counted : Exec count (Retain.bank d (room x []) (bars i))
    (Retain.bank d zero (bars (i+x.length))) (2*x.length+1) := by
  induction x generalizing i with
  | nil =>
    have e : room (S:=Bool) (T:=Bool) [] []=zero := by funext j;cases j <;> rfl
    rw [e];exact .done rfl
  | cons a x ih =>
    rw [List.length_cons,show i+(x.length+1)=i+1+x.length by omega,
      show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
    refine .more rfl ?_ (ih (i+1))
    apply Fetch.act_eq;intro j;cases j with
    | pad r => cases r <;> rfl
    | _ => rfl

variable [DecidableEq I]

def loc (k j : I) : Retain.Test I :=
  ⟨Scratch,inferInstance,inferInstance,.seq (copy k (.a false) .saved (by decide))
    (.seq (copy j (.a false) .rev (by decide)) (.seq shift (.seq output (erase .saved))))⟩

def len (k : I) : Retain.Test I :=
  ⟨Scratch,inferInstance,inferInstance,.seq (copy k (.a false) .saved (by decide)) count⟩

theorem copied (k : I) : Exec (copy k (Area.a (T:=Bool) false) .saved (by decide))
    (Retain.bank d zero []) (Retain.bank d (room (d k) []) []) (4*(d k).length+3) := by
  apply copy_run
  · rfl
  · exact (List.append_nil _).symm
  · intro j ne;cases j <;> first | rfl | contradiction

theorem loc_run (k j : I) (e : d j=bars i) :
    Writes (loc k j) d [((d k).get? i).getD false] (6*(d k).length + 6*i + 13) := by
  have b : Exec (copy j (Area.a (T:=Bool) false) .rev (by decide))
      (Retain.bank d (room (d k) []) []) (Retain.bank d (room (d k) (d j)) []) (4*(d j).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro u ne;cases u <;> first | rfl | contradiction
  rw [e,bars_len] at b
  let z := [((d k).get? i).getD false]
  have r : Exec (erase (Area.saved (S:=Bool) (T:=Bool)))
      (Retain.bank d (room ((d k).drop i) []) z) (Retain.bank d zero z)
      (2*((d k).drop i).length+1) := by
    apply erase_run
    · rfl
    · intro u ne;cases u <;> first | rfl | contradiction
  refine ⟨_,.seq (copied ..) (.seq b (.seq (shifted ..) (.seq (selected ..) r))),?_⟩
  rw [List.length_drop]
  omega

theorem len_run (k : I) :
    Writes (len k) d (bars (d k).length) (6*(d k).length+5) := by
  have a := counted d (d k) 0
  rw [Nat.zero_add] at a
  exact ⟨_,.seq (copied ..) a,by omega⟩

def code (k : I) : Retain.Test I :=
  ⟨Pad,inferInstance,inferInstance,.seq (copy k .tmp .old (by decide))
    (.seq iterate (.seq (.act fun _ i => match i with
      | .pad .dst => .push false
      | _ => .keep) deliver))⟩

theorem code_run (k : I) (e : d k=bars i) :
    Writes (code k) d (BitSyntax.put i []) (32*i+11) := by
  have b : Exec (copy k (Sweep.Reg.tmp (I:=Bool)) .old (by decide))
      (Retain.bank d zero []) (Retain.bank d (cells i 0 [] []) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · rw [e];exact (List.append_nil _).symm
    · intro u ne;cases u <;> first | rfl | contradiction
  rw [e,bars_len] at b
  obtain ⟨_,a,l⟩ := written d i []
  rw [List.append_nil] at a
  have h := handed d (false::enc i) []
  rw [leading,List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have z : Exec (.act fun (_ : View (Port I Pad)) j => match j with
      | .pad .dst => .push false
      | _ => .keep)
      (Retain.bank d (cells 0 0 (enc i) []) [])
      (Retain.bank d (cells 0 0 (BitSyntax.put i []).reverse []) []) 1 := by
    rw [← leading]
    apply Fetch.act_eq;intro j;cases j with
    | pad r => cases r <;> rfl
    | _ => rfl
  have u := (BitSyntax.put_length i []).2
  rw [List.length_nil] at u
  exact ⟨_,.seq b (.seq a (.seq z h)),by omega⟩

end At

theorem Num.length (a : Can c f) : Num c (fun x => (f x).length) := by
  obtain ⟨_,h,l⟩ := a.size
  refine a.bind (At.len none) (.add (.mul (.const 6) h) (.const 5)) ?_
  intro x
  exact (At.len_run _ _).weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (l x)) 5)

theorem Can.nth (a : Can c f) (j : Num c n) : Bit c (fun x => ((f x).get? (n x)).getD false) := by
  obtain ⟨_,h,l⟩ := a.size
  obtain ⟨_,g,w⟩ := j.bound
  refine a.bind₂ j (At.loc (some none) none)
    (.add (.add (.mul (.const 6) h) (.mul (.const 6) g)) (.const 13)) ?_
  intro x
  have v := At.loc_run (add (add (c.data x) (f x)) (bars (n x))) (n x) (some none) none rfl
  exact v.weaken (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 6 (l x)) (Nat.mul_le_mul_left 6 (w x))) 13)

theorem Num.put (a : Num c n) : Can c (fun x => BitSyntax.put (n x) []) := by
  obtain ⟨_,h,l⟩ := a.bound
  refine Can.bind a (At.code none) (.add (.mul (.const 32) h) (.const 11)) ?_
  intro x
  have v := At.code_run (Retain.add (c.data x) (bars (n x))) (n x) none rfl
  exact v.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (l x)) 11)

open TurnOrder.Challenge

theorem read_put (i j : Nat) :
    ((BitSyntax.put i []).get? (2*j+1)).getD false = Tape.digit i j := by
  induction j generalizing i with
  | zero =>
    rw [BitSyntax.put,Tape.digit]
    split
    · subst i;rfl
    · change decide (i%2=1) = _
      have h : i%2=0 ∨ i%2=1 := by omega
      rcases h with e|e <;> rw [e] <;> rfl
  | succ j ih =>
    rw [BitSyntax.put,Tape.digit,show 2*(j+1)+1=2*j+1+1+1 by omega]
    split
    · subst i
      have z := ih 0
      rw [BitSyntax.put,dif_pos rfl] at z
      exact z
    · exact ih (i/2)

theorem Num.digit (a : Num c n) (j : Num c m) : Bit c (fun x => Tape.digit (n x) (m x)) :=
  Bit.eq (a.put.nth (((Num.const c 2).mul j).add (Num.const c 1))) (fun x => read_put (n x) (m x))

end Foundations.Machine.Poly

