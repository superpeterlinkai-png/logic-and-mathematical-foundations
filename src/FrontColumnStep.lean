import FrontPrefix
import FrontOutput
import RetainCopy
set_option autoImplicit false

namespace Foundations.Machine.Front.Column
open Tableau BitSyntax Agency Link
open Retain (Port bank zero add)
open Fetch (act_eq save)
variable {I : Type} {m : Nat}

abbrev Reg := R (Fin 0)
abbrev S := Option Reg
abbrev P (I : Type) := Port I S

def wires : Wiring Reg (P I) where
  read i := .pad (some i)
  write i := match i with
    | .pad (some j) => some j
    | _ => none
  law _ := rfl

def state (d : Data I) (m n : Nat) (s h q a : Word) : Data (P I) :=
  Retain.bank d (add (Sweep.mem zero (bars n) (bars m) s h [] [] q []) a) []

abbrev row (d : Data I) (m : Nat) (s a : Word) := state d m 1 s [] [] a

theorem framed (d : Data I) (m n : Nat) (s h a : Word) :
    wires.embed (row d 0 [] a) (ready (Fin 0) m n s h false) = state d m n s h [] a := by
  funext i; cases i with
  | pad j => cases j <;> rfl
  | _ => rfl

theorem linked (d : Data I) (a : Word) {m m' n k t : Nat} {xs ys h g : Word} {p : Cmd Reg}
    (w : Within p (ready (Fin 0) m n xs h false) (ready (Fin 0) m' k ys g false) t) :
    Within (wires.link p) (state d m n xs h [] a) (state d m' k ys g [] a) t := by
  have z := wires.bounded (row d 0 [] a) w
  rw [framed,framed] at z
  exact z

def reg (i : Reg) : P I := .pad (some i)

def restore : Cmd (P I) := .loop (fun v => (v (reg .hist)).isSome) (.act fun v i =>
  match i with
  | .pad (some Sweep.Reg.hist) => .pop
  | .pad (some Sweep.Reg.src) | .pad (some Sweep.Reg.query) => save (v (reg .hist))
  | _ => .keep)

def send : Cmd (P I) := .loop (fun v => (v (reg .query)).isSome) (.seq
  (.act fun _ i => match i with | .pad none => .push true | _ => .keep)
  (.act fun v i => match i with
    | .pad (some Sweep.Reg.query) => .pop
    | .pad none => save (v (reg .query))
    | _ => .keep))

def stop : Cmd (P I) := .act fun _ i => match i with
  | .pad none => .push false
  | .pad (some Sweep.Reg.clock) => .push true
  | _ => .keep

def eraseHist : Cmd (P I) := .loop (fun v => (v (reg .hist)).isSome)
  (.act fun _ i => match i with | .pad (some Sweep.Reg.hist) => .pop | _ => .keep)

def clearClock : Cmd (P I) := .loop (fun v => (v (reg .clock)).isSome)
  (.act fun _ i => match i with | .pad (some Sweep.Reg.clock) => .pop | _ => .keep)

def reset : Cmd (P I) := .seq eraseHist (.seq clearClock
  (.act fun _ i => match i with | .pad (some Sweep.Reg.clock) => .push true | _ => .keep))

def output : Cmd (P I) := .seq restore (.seq send stop)

def visit : Cmd (P I) := .seq (wires.link scan) (.seq output
  (.seq (wires.link (tree 6)) reset))

def traverse : Cmd (P I) := .loop (fun v => (v (reg .src)).isSome) visit

variable (d : Data I) (s h q a : Word)

theorem restored (m : Nat) :
    Exec restore (state d m 0 s h q a)
      (state d m 0 (h.reverse ++ s) [] (h.reverse ++ q) a) (2*h.length+1) := by
  induction h generalizing s q with
  | nil => exact .done rfl
  | cons x h ih =>
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.length_cons,
      show 2*(h.length+1)+1 = 1+(2*h.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::s) (x::q))
    apply act_eq; intro i; cases i with
    | pad r => cases r with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl

theorem sent (m : Nat) :
    Exec send (state d m 0 s [] q a)
      (state d m 0 s [] [] (((Fetch.field q).reverse ++ a).drop 1)) (4*q.length+1) := by
  induction q generalizing a with
  | nil => exact .done rfl
  | cons x q ih =>
    have e : ((Fetch.field (x::q)).reverse ++ a).drop 1 =
        ((Fetch.field q).reverse ++ x::true::a).drop 1 := by
      simp [Fetch.field,List.reverse_cons,List.append_assoc]
    rw [e,List.length_cons,show 4*(q.length+1)+1 = 3+(4*q.length+1)+1 by omega]
    refine .more rfl (.seq (n:=1) (m:=1) (u:=state d m 0 s [] (x::q) (true::a)) ?_ ?_)
      (ih (x::true::a))
    all_goals
      apply act_eq; intro i; cases i with
      | pad r => cases r with
        | none => rfl
        | some j => cases j <;> rfl
      | _ => rfl

theorem emitted (m : Nat) :
    Exec output (state d m 0 s q.reverse [] a)
      (row d m (q ++ s) ((Fetch.field q).reverse ++ a)) (6*q.length+5) := by
  have z := restored d s q.reverse [] a m
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at z
  rw [show 6*q.length+5=2*q.length+1+(4*q.length+1+1+1)+1 by omega]
  refine .seq z (.seq (m:=1) (sent d (q ++ s) q a m) ?_)
  apply act_eq;intro i;cases i with
  | pad r => cases r with
    | none => exact Fetch.mark_back q a
    | some j => cases j <;> rfl
  | _ => rfl

theorem erased (m k : Nat) :
    Exec eraseHist (state d m k s h [] a) (state d m k s [] [] a) (2*h.length+1) := by
  induction h with
  | nil => exact .done rfl
  | cons x h ih =>
    rw [List.length_cons,show 2*(h.length+1)+1=1+(2*h.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq;intro i;cases i with
    | pad r => cases r with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl

theorem cleared (m k : Nat) :
    Exec clearClock (state d m k s [] [] a) (state d m 0 s [] [] a) (2*k+1) := by
  induction k with
  | zero => exact .done rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=1+(2*k+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq;intro i;cases i with
    | pad r => cases r with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl

theorem reset_run (m k : Nat) :
    Exec reset (state d m k s h [] a) (row d m s a) (2*h.length+2*k+5) := by
  rw [show 2*h.length+2*k+5=2*h.length+1+(2*k+1+1+1)+1 by omega]
  refine .seq (erased ..) (.seq (m:=1) (cleared ..) ?_)
  apply act_eq;intro i;cases i with
  | pad r => cases r with
    | none => rfl
    | some j => cases j <;> rfl
  | _ => rfl

def fee (N : Nat) := N*(34*N+61) + 42*N+80

theorem visit_run (N : Nat) (f : Formula (Fin m)) (hm : m ≤ N)
    (le : (write f s).length ≤ N) :
    Span traverse (row d m (write f s) a)
      (row d m (rest f s) ((Fetch.field (Keys.key f)).reverse ++ a)) (fee N) := by
  have u := linked d a (prefix_run (Fin 0) N f s le)
  have v := emitted d s (Keys.key f) a m
  rw [← write_cat] at v
  have w := linked d ((Fetch.field (Keys.key f)).reverse ++ a) (peel (Fin 0) 0 f s [])
  rw [List.append_nil,Nat.zero_add (arity f)] at w
  have z := reset_run d (rest f s) (token f).reverse ((Fetch.field (Keys.key f)).reverse ++ a)
    m (arity f)
  have t := (u.seq (v.within.seq (w.seq z.within)))
  have q : (parts f).length ≤ N := by
    have j := (bytes f s (Nat.le_refl _)).1
    omega
  have len := Keys.key_size f s
  have tok := token_length f s
  have o : arity f ≤ 2 := by cases f <;> simp [arity]
  have cost := Nat.mul_le_mul q (show charge m N ≤ 34*N+61 by unfold charge;omega)
  rw [List.length_reverse] at t
  unfold fee
  apply Span.step (a:=N*(34*N+61)+42*N+79)
  · exact t.weaken (by omega)
  · cases f <;> rfl

end Foundations.Machine.Front.Column

