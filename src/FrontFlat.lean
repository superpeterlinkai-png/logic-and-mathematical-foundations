import FrontOutput
import RetainQuant
set_option autoImplicit false

namespace Foundations.Machine.Front
open Tableau Sweep
open Retain (zero mix add Port)
variable {I A S : Type}

theorem growth {p : Cmd S} {d e : Data S} {n : Nat} (h : Exec p d e n) (j : S) :
    (e j).length ≤ (d j).length+n := by
  induction h with
  | act f d =>
    unfold update
    cases f (view d) j <;> cases d j <;> simp [edit] <;> omega
  | seq | more | yes | no | done => omega

theorem Writes.length {p : Retain.Test I} {d : Data I} {w : Word} {n : Nat}
    (a : Writes p d w n) : w.length ≤ n := by
  obtain ⟨_,h,l⟩ := a
  have z : w.length ≤ 0+_ := growth h .out
  omega

def concat (f : A → Word) : List A → Word
  | [] => []
  | a::xs => f a ++ concat f xs

theorem concat_append (f : A → Word) (xs ys : List A) :
    concat f (xs ++ ys) = concat f xs ++ concat f ys := by
  induction xs <;> simp [concat, *]

theorem concat_size (f : A → Word) (xs : List A) (N : Nat)
    (a : ∀ x ∈ xs, (f x).length ≤ N) : (concat f xs).length ≤ N * xs.length := by
  induction xs with
  | nil => simp [concat]
  | cons x xs ih =>
    have u := a x (.head _)
    have v := ih (fun y h => a y (.tail _ h))
    rw [concat,List.length_append,List.length_cons,Nat.mul_succ]
    omega

namespace Flat

def push : Cmd (Reg I) := .loop (fun v => (v .ans).isSome) (.act fun v i => match i with
  | .ans => .pop
  | .dst => Fetch.save (v .ans)
  | _ => .keep)

def erase : Cmd (Reg I) := .loop (fun v => (v .query).isSome) (.act fun _ i => match i with
  | .query => .pop
  | _ => .keep)

def back : Cmd (Reg I) := .loop (fun v => (v .dst).isSome) (.act fun v i => match i with
  | .dst => .pop
  | .ans => Fetch.save (v .dst)
  | _ => .keep)

def forward (p : Cmd (Reg I)) : Cmd (Reg I) := .loop source
  (.seq next (.seq p (.seq push erase)))

def program (p : Cmd (Reg I)) : Cmd (Reg I) := .seq (forward p) (.seq (restore false) back)

variable (u : Data I) (s h q a t : Word)

theorem pushed :
    Exec push (mem u [] [] s h [] t q a) (mem u [] [] s h [] (a.reverse ++ t) q [])
      (2*a.length+1) := by
  induction a generalizing t with
  | nil => exact .done rfl
  | cons x a ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*(a.length+1)+1=1+(2*a.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::t))
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem erased :
    Exec erase (mem u [] [] s h [] t q []) (mem u [] [] s h [] t [] []) (2*q.length+1) := by
  induction q with
  | nil => exact .done rfl
  | cons x q ih =>
    rw [List.length_cons,show 2*(q.length+1)+1=1+(2*q.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem reversed :
    Exec back (mem u [] [] s [] [] t [] a) (mem u [] [] s [] [] [] [] (t.reverse ++ a))
      (2*t.length+1) := by
  induction t generalizing a with
  | nil => exact .done rfl
  | cons x t ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*(t.length+1)+1=1+(2*t.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::a))
    apply Fetch.act_eq;intro i;cases i <;> rfl

variable (d : Data I) (key f : A → Word) (xs : List A) (p : Retain.Test (Option I)) (M : Nat)

theorem item (x : A) (w : Writes p (add d (key x)) (f x) M) :
    Within (Retain.one.link p.code)
      (mem (mix d zero) [] [] s h [] t (key x) [])
      (mem (mix d zero) [] [] s h [] t (key x) (f x)) M := by
  let b := mem (mix d (zero (S:=p.Space))) [] [] s h [] t [] []
  have e (a : Word) : Retain.one.embed b (Retain.bank (add d (key x)) zero a) =
      mem (mix d zero) [] [] s h [] t (key x) a := by
    funext i;cases i with
    | aux r => cases r <;> rfl
    | _ => rfl
  rw [← e [],← e (f x)]
  exact Retain.one.bounded b w

theorem loop_run (w : ∀ x ∈ xs, Writes p (add d (key x)) (f x) M) :
    Within (forward (Retain.one.link p.code))
      (mem (mix d zero) [] [] (pack key xs) h [] t [] [])
      (mem (mix d zero) [] [] [] ((pack key xs).reverse ++ h) [] ((concat f xs).reverse ++ t) [] [])
      (12*(pack key xs).length + 3*M*xs.length + 1) := by
  induction xs generalizing h t with
  | nil => exact ⟨1,.done rfl,Nat.le_add_left _ _⟩
  | cons x xs ih =>
    let g := (Fetch.field (key x)).reverse ++ h
    let u := (f x).reverse ++ t
    obtain ⟨_,a,l⟩ := item (pack key xs) g t d key f p M x (w x (.head _))
    obtain ⟨_,b,j⟩ := ih g u (fun y z => w y (.tail _ z))
    have k := (w x (.head _)).length
    rw [pack,concat,List.reverse_append,List.reverse_append,List.append_assoc,
      List.append_assoc,List.length_append,Fetch.width,List.length_cons,Nat.mul_succ]
    exact ⟨_,.more (Fetch.nonempty _ _) (.seq (next_key ..) (.seq a
      (.seq (pushed ..) (erased ..)))) b,by omega⟩

theorem run (w : ∀ x ∈ xs, Writes p (add d (key x)) (f x) M) :
    Within (program (Retain.one.link p.code))
      (Retain.state d [] (pack key xs) []) (Retain.state d [] (pack key xs) (concat f xs))
      (14*(pack key xs).length+5*M*xs.length+5) := by
  have a := loop_run [] [] d key f xs p M w
  have b := restored (mix d (zero (S:=p.Space))) [] [] [] (pack key xs).reverse
    (concat f xs).reverse false
  have c := reversed (mix d (zero (S:=p.Space))) (pack key xs) [] (concat f xs).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,if_false,
    Bool.false_eq_true] at a b c
  have z := concat_size f xs M (fun x e => (w x e).length)
  rw [Nat.mul_assoc] at a
  exact (a.seq (b.within.seq c.within)).weaken (by rw [Nat.mul_assoc];omega)

end Flat
variable [DecidableEq I]

def flat (k : I) (p : Retain.Test (Option I)) : Retain.Test I :=
  Retain.scan k (Flat.program (Retain.one.link p.code)) p.enum p.dec

theorem flat_run (d : Data I) (k : I) (key f : A → Word) (xs : List A)
    (p : Retain.Test (Option I)) (M : Nat) (a : d k = pack key xs)
    (w : ∀ x ∈ xs, Writes p (add d (key x)) (f x) M) :
    Writes (flat k p) d (concat f xs) (20*(d k).length + 5*M*xs.length + 13) := by
  letI := p.dec
  have b := Flat.run d key f xs p M w
  rw [← a] at b
  have x : Exec (Retain.copy k (Reg.tmp (I:=p.Space)) .src (by intro e;cases e))
      (Retain.bank d zero []) (Retain.bank d (Retain.scratch [] (d k)) []) (4*(d k).length+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  have c := Retain.frame.bounded zero b
  rw [Retain.frame_eq,Retain.frame_eq] at c
  have y : Exec (Retain.erase (Reg.old (I:=p.Space)))
      (Retain.bank d (Retain.scratch [] (d k)) (concat f xs))
      (Retain.bank d (Retain.scratch [] (d k)) (concat f xs)) 1 := .done rfl
  have z : Exec (Retain.erase (Reg.src (I:=p.Space)))
      (Retain.bank d (Retain.scratch [] (d k)) (concat f xs))
      (Retain.bank d zero (concat f xs)) (2*(d k).length+1) := by
    apply Retain.erase_run
    · rfl
    · intro j ne;cases j <;> first | rfl | contradiction
  exact (x.within.seq (c.seq (y.within.seq z.within))).weaken (by omega)

end Foundations.Machine.Front

