import ExpLoop
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Front
open Poly.At (Scratch)
abbrev Reg := Port Unit Scratch
def discard : Cmd Reg := .act fun _ i => match i with
  | .pad .saved => .pop
  | _ => .keep
def drink (keep : Bool) : Cmd Reg := .loop (fun v => decide (v (.pad .saved)=some true))
  (.seq discard (.act fun v i => match i with
    | .pad .saved => .pop
    | .pad .rev => if keep then Fetch.save (v (.pad .saved)) else .keep
    | _ => .keep))

def data (x y z : Word) : Data Reg := Retain.bank (fun _ => x) (room y z) []
theorem drunk (k : Bool) (x y z r : Word) :
    Exec (drink k) (data x (pair y z) r)
      (data x (false::z) (if k then y.reverse ++ r else r)) (4*y.length+1) := by
  induction y generalizing r with
  | nil => simp only [List.reverse_nil,List.nil_append,ite_self];exact .done rfl
  | cons b y ih =>
    rw [List.length_cons,show 4*y.length.succ+1=3+(4*y.length+1)+1 by omega]
    cases k <;> simp only [List.reverse_cons,List.append_assoc,List.singleton_append,ite_true,
      Bool.false_eq_true,ite_false] at *
    · refine .more rfl (.seq (n:=1) (m:=1) (u:=data x (b::pair y z) r) ?_ ?_) (ih r)
      all_goals apply Fetch.act_eq;intro j;cases j with
        | pad s => cases s <;> rfl
        | _ => rfl
    · refine .more rfl (.seq (n:=1) (m:=1) (u:=data x (b::pair y z) r) ?_ ?_) (ih (b::r))
      all_goals apply Fetch.act_eq;intro j;cases j with
        | pad s => cases s <;> rfl
        | _ => rfl

def separate (k : Bool) : Retain.Test Unit :=
  ⟨Scratch,inferInstance,inferInstance,.seq (Retain.copy () (.a false) .saved (by decide))
    (.seq (drink k) (.seq discard (.seq
      (if k then Retain.erase .saved else flipWord) releaseWord)))⟩
theorem pair_length (y z : Word) : (pair y z).length=2*y.length+1+z.length := by
  induction y with
  | nil => simp [pair,Fetch.field];omega
  | cons b y ih =>
    change (true::b::pair y z).length=_
    simp only [List.length_cons,ih];omega

theorem separated (k : Bool) (y z : Word) :
    Writes (separate k) (fun _ => pair y z) (if k then y else z) (20*(pair y z).length+20) := by
  let x := pair y z
  let d := fun _ : Unit => x
  have h := Poly.At.copied d ()
  have t := drunk k x y z []
  rw [List.append_nil] at t
  have pop (w : Word) : Exec discard (data x (false::z) w) (data x z w) 1 := by
    apply Fetch.act_eq;intro i;cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  have l : (d ()).length=2*y.length+1+z.length := pair_length y z
  cases k
  · have f := flipped (S:=Bool) (T:=Bool) d z [] []
    have g := word_run (S:=Bool) (T:=Bool) d z.reverse []
    rw [List.append_nil] at f
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
    exact (h.within.seq (t.within.seq ((pop []).within.seq (f.within.seq g.within)))).weaken
      (by rw [pair_length];omega)
  · have e : Exec (Retain.erase .saved) (data x z y.reverse) (data x [] y.reverse) (2*z.length+1) := by
      apply Retain.erase_run
      · rfl
      · intro i ne;cases i <;> first | rfl | contradiction
    have g := word_run (S:=Bool) (T:=Bool) d y.reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
    exact (h.within.seq (t.within.seq ((pop _).within.seq (e.within.seq g.within)))).weaken
      (by rw [pair_length];omega)
theorem K.fst (h : K n a (fun x => Bounded.pair (b x) (c x))) : K n a b :=
  h.afterPoly (separate true) (.add (.mul (.const 20) .id) (.const 20))
    (fun x => separated true (b x) (c x))
theorem K.snd (h : K n a (fun x => Bounded.pair (b x) (c x))) : K n a c :=
  h.afterPoly (separate false) (.add (.mul (.const 20) .id) (.const 20))
    (fun x => separated false (b x) (c x))

def peek (t : Option Bool → Bool) : Retain.Test Unit :=
  ⟨Bool,inferInstance,inferInstance,.act fun v i => match i with
  | .out => .push (t (v (.arg ())))
  | _ => .keep⟩
theorem K.peekAt (h : K n a b) (t : Option Bool → Bool) :
    Bit n a (fun x => t (b x).head?) := by
  refine h.afterPoly (peek t) (.const 1) (fun x => Exec.within ?_)
  apply Fetch.act_eq;intro i;cases i <;> rfl
theorem K.head (h : K n a b) : Bit n a (fun x => (b x).head?.getD false) :=
  h.peekAt (fun y => y.getD false)
theorem K.empty (h : K n a b) : Bit n a (fun x => (b x).isEmpty) :=
  K.eq (h.peekAt Option.isNone) (fun x => by change [(b x).head?.isNone]=[(b x).isEmpty];cases b x <;> rfl)
theorem K.tail (h : K n a b) : K n a (fun x => ((b x).drop 1)) := by
  let p : Retain.Test Unit := ⟨Bool,inferInstance,inferInstance,.seq (Front.var ()).code Retain.pop⟩
  refine h.afterPoly p (.add (.mul (.const 4) .id) (.const 5)) ?_
  intro x
  let d := fun _ : Unit => b x
  have e : Exec (Retain.pop (S:=Bool)) (Retain.bank d zero (b x))
      (Retain.bank d zero ((b x).drop 1)) 1 := by
    apply Fetch.act_eq;intro i;cases i <;> cases b x <;> rfl
  exact (Front.var_run d ()).seq e.within
theorem K.cons {t : X → Bool} (h : Bit n a t) (j : K n a b) :
    K n a (fun x => t x::b x) := K.cat h j
theorem K.length (h : K n a b) : K n a (fun x => Front.bars (b x).length) :=
  h.afterPoly (Poly.At.len ()) (.add (.mul (.const 6) .id) (.const 5))
    (fun x => Poly.At.len_run (fun _ : Unit => b x) ())

end Foundations.Machine.Bounded
