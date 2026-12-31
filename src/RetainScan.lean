import RetainAtoms
set_option autoImplicit false
namespace Foundations.Machine.Retain
open Tableau Sweep
variable {I S T A : Type}

abbrev Body (I S : Type) := Cmd (Reg (Sum I S))

def frame : Wiring (Reg (Sum I S)) (Port I (Reg S)) where
  read i := match i with
    | .aux (.inl j) => .arg j
    | .aux (.inr j) => .pad (.aux j)
    | .old => .pad .old
    | .src => .pad .src
    | .ans => .out
    | .clock => .pad .clock
    | .hist => .pad .hist
    | .tmp => .pad .tmp
    | .dst => .pad .dst
    | .query => .pad .query
  write i := match i with
    | .arg j => some (.aux (.inl j))
    | .pad (.aux j) => some (.aux (.inr j))
    | .pad .old => some .old
    | .pad .src => some .src
    | .pad .ans => none
    | .out => some .ans
    | .pad .clock => some .clock
    | .pad .hist => some .hist
    | .pad .tmp => some .tmp
    | .pad .dst => some .dst
    | .pad .query => some .query
  law i := by
    cases i with
    | aux r => cases r <;> rfl
    | _ => rfl

def state (d : Data I) (l s a : Word) : Data (Reg (Sum I S)) :=
  mem (mix d zero) [] l s [] [] [] [] a

def scratch (l s : Word) : Data (Reg S) := mem zero [] l s [] [] [] [] []

theorem frame_eq (d : Data I) (l s a : Word) :
    (frame (S:=S)).embed zero (state d l s a) = bank d (scratch l s) a := by
  funext i;cases i with
  | pad j => cases j <;> rfl
  | _ => rfl

def one : Wiring (Port (Option I) S) (Reg (Sum I S)) where
  read i := match i with
    | .arg none => .query
    | .arg (some j) => .aux (.inl j)
    | .pad j => .aux (.inr j)
    | .out => .ans
  write i := match i with
    | .query => some (.arg none)
    | .aux (.inl j) => some (.arg (some j))
    | .aux (.inr j) => some (.pad j)
    | .ans => some .out
    | _ => none
  law i := by
    cases i with
    | arg j => cases j <;> rfl
    | _ => rfl

def two : Wiring (Port (Option (Option I)) S) (Reg (Sum I S)) where
  read i := match i with
    | .arg none => .query
    | .arg (some none) => .old
    | .arg (some (some j)) => .aux (.inl j)
    | .pad j => .aux (.inr j)
    | .out => .ans
  write i := match i with
    | .query => some (.arg none)
    | .old => some (.arg (some none))
    | .aux (.inl j) => some (.arg (some (some j)))
    | .aux (.inr j) => some (.pad j)
    | .ans => some .out
    | _ => none
  law i := by
    cases i with
    | arg j => cases j with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl

def last : Wiring (Port (Option I) S) (Reg (Sum I S)) where
  read i := match i with
    | .arg none => .old
    | .arg (some j) => .aux (.inl j)
    | .pad j => .aux (.inr j)
    | .out => .ans
  write i := match i with
    | .old => some (.arg none)
    | .aux (.inl j) => some (.arg (some j))
    | .aux (.inr j) => some (.pad j)
    | .ans => some .out
    | _ => none
  law i := by
    cases i with
    | arg j => cases j <;> rfl
    | _ => rfl

theorem one_test {p : Cmd (Port (Option I) S)} {d : Data I} {l : Word}
    {key : A → Word} {f : A → Meter.Bit} {n : Nat}
    (h : ∀ x, Within p (bank (add d (key x)) zero [])
      (bank (add d (key x)) zero [(f x).1]) n) :
    Tests (mix d zero) key (one.link p) l f n := by
  intro x c s u a
  let b := mem (mix d (zero (S:=S))) c l s u [] a [] []
  have e (w : Word) : one.embed b (bank (add d (key x)) zero w) =
      mem (mix d zero) c l s u [] a (key x) w := by
    funext i;cases i with
    | aux j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e [(f x).1]]
  exact (one.bounded b (h x)).weaken (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem two_test {p : Cmd (Port (Option (Option I)) S)} {d : Data I} {l : Word}
    {key : A → Word} {f : A → Meter.Bit} {n : Nat}
    (h : ∀ x, Within p (bank (add (add d l) (key x)) zero [])
      (bank (add (add d l) (key x)) zero [(f x).1]) n) :
    Tests (mix d zero) key (two.link p) l f n := by
  intro x c s u a
  let b := mem (mix d (zero (S:=S))) c l s u [] a [] []
  have e (w : Word) : two.embed b (bank (add (add d l) (key x)) zero w) =
      mem (mix d zero) c l s u [] a (key x) w := by
    funext i;cases i with
    | aux j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e [(f x).1]]
  exact (two.bounded b (h x)).weaken (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem last_run {p : Cmd (Port (Option I) S)} {d : Data I} {l s a : Word} {n : Nat}
    (h : Within p (bank (add d l) zero []) (bank (add d l) zero a) n) :
    Within (last.link p) (state d l s []) (state d l s a) n := by
  let b := state (S:=S) d l s []
  have e (w : Word) : last.embed b (bank (add d l) zero w) = state d l s w := by
    funext i;cases i with
    | aux j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e a]
  exact last.bounded b h

variable [DecidableEq I]

def scan (k : I) (p : Body I S) (en : Enum S) (de : DecidableEq S) : Test I :=
  letI := en
  letI := de
  ⟨Reg S,inferInstance,inferInstance,
    .seq (copy k .tmp .src (by intro h;cases h))
      (.seq (frame.link p) (.seq (erase .old) (erase .src)))⟩

theorem scan_run {p : Body I S} {d : Data I} {b : Bool} {n : Nat}
    (k : I) (l : Word) (en : Enum S) (de : DecidableEq S)
    (h : Within p (state d [] (d k) []) (state d l (d k) [b]) n) :
    Eval (scan k p en de) d b (n+6*(d k).length+2*l.length+8) := by
  letI := de
  have a : Exec (copy k (Reg.tmp (I:=S)) .src (by intro e;cases e))
      (bank d zero []) (bank d (scratch [] (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  have c := frame.bounded zero h
  rw [frame_eq,frame_eq] at c
  have f : Exec (erase (Reg.old (I:=S))) (bank d (scratch l (d k)) [b])
      (bank d (scratch [] (d k)) [b]) (2*l.length+1) := by
    apply erase_run
    · rfl
    · intro j ne;cases j <;> first | rfl | contradiction
  have g : Exec (erase (Reg.src (I:=S))) (bank d (scratch [] (d k)) [b])
      (bank d zero [b]) (2*(d k).length+1) := by
    apply erase_run
    · rfl
    · intro j ne;cases j <;> first | rfl | contradiction
  obtain ⟨z,ex,le⟩ := c
  exact ⟨_,.seq a (.seq ex (.seq f g)),by omega⟩

end Foundations.Machine.Retain
