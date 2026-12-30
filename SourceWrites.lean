import SourceWire
set_option autoImplicit false
namespace Foundations.Machine.Front
open Tableau Retain
variable {I S T : Type}

def flipWord : Cmd (Port I (Area S T)) :=
  .loop (fun v => (v (.pad .saved)).isSome)
    (.act fun v i => match i with
    | .pad .saved => .pop
    | .pad .rev => Fetch.save (v (.pad .saved))
    | _ => .keep)

def releaseOne : Cmd (Port I (Area S T)) :=
  .act fun v i => match i with
    | .pad .rev => .pop
    | .out => Fetch.save (v (.pad .rev))
    | _ => .keep

def releaseWord : Cmd (Port I (Area S T)) :=
  .loop (fun v => (v (.pad .rev)).isSome) releaseOne

def releaseField : Cmd (Port I (Area S T)) :=
  .loop (fun v => (v (.pad .rev)).isSome) (.seq releaseOne (Retain.put true))

def pairs : Word → Word
  | [] => []
  | x::xs => true::x::pairs xs

theorem pairs_append (x y : Word) : pairs (x++y)=pairs x ++ pairs y := by
  induction x <;> simp [pairs, *]

theorem pairs_end (x : Word) : pairs x ++ [false]=Fetch.field x := by
  induction x <;> simp [pairs,Fetch.field, *]

variable (d : Data I) (x y z : Word)

theorem flipped : Exec (flipWord (S:=S) (T:=T)) (Retain.bank d (room x y) z)
    (Retain.bank d (room [] (x.reverse ++ y)) z) (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact .done rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*x.length.succ+1=1+(2*x.length+1)+1 by omega]
    refine .more rfl ?_ (ih (b::y))
    apply Fetch.act_eq; intro i;cases i with
    | pad j => cases j <;> rfl
    | _ => rfl

theorem released (b : Bool) : Exec (releaseOne (S:=S) (T:=T))
    (Retain.bank d (room [] (b::x)) y) (Retain.bank d (room [] x) (b::y)) 1 := by
  apply Fetch.act_eq; intro i;cases i with
  | pad j => cases j <;> rfl
  | _ => rfl

theorem word_run : Exec (releaseWord (S:=S) (T:=T)) (Retain.bank d (room [] x) y)
    (Retain.bank d zero (x.reverse ++ y)) (2*x.length+1) := by
  induction x generalizing y with
  | nil =>
    have e : room (S:=S) (T:=T) [] []=zero := by funext i;cases i <;> rfl
    rw [e]
    exact .done rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*x.length.succ+1=1+(2*x.length+1)+1 by omega]
    exact .more rfl (released ..) (ih (b::y))

theorem pairs_run : Exec (releaseField (S:=S) (T:=T)) (Retain.bank d (room [] x) y)
    (Retain.bank d zero (pairs x.reverse ++ y)) (4*x.length+1) := by
  induction x generalizing y with
  | nil =>
    have e : room (S:=S) (T:=T) [] []=zero := by funext i;cases i <;> rfl
    rw [e]
    exact .done rfl
  | cons b x ih =>
    rw [List.reverse_cons,pairs_append,List.append_assoc,List.length_cons,
      show 4*x.length.succ+1=3+(4*x.length+1)+1 by omega]
    refine .more rfl (.seq (m:=1) (released ..) ?_) (ih (true::b::y))
    apply Fetch.act_eq; intro i;cases i <;> rfl

variable {d x y} {p q r : Retain.Test I} {m n k : Nat}

def append (p q : Retain.Test I) : Retain.Test I :=
  letI := p.dec
  letI := q.dec
  letI := p.enum
  letI := q.enum
  ⟨Area p.Space q.Space,inferInstance,inferInstance,.seq (storeWire.link p.code)
    (.seq (tailWire.link q.code) (.seq flipWord releaseWord))⟩

theorem Writes.append_run (a : Writes p d x m) (b : Writes q d y n) :
    Writes (append p q) d (x++y) (m+n+4*x.length+6) := by
  have u := flipped (S:=p.Space) (T:=q.Space) d x [] y
  have v := word_run (S:=p.Space) (T:=q.Space) d x.reverse y
  rw [List.append_nil] at u
  rw [List.reverse_reverse,List.length_reverse] at v
  exact ((stored a).seq ((tail_run b).seq (u.within.seq v.within))).weaken (by omega)

def wrap (p : Retain.Test I) : Retain.Test I :=
  letI := p.dec
  letI := p.enum
  ⟨Area p.Space Bool,inferInstance,inferInstance,.seq (storeWire.link p.code)
    (.seq (Retain.put false) (.seq flipWord releaseField))⟩

theorem Writes.wrap_run (a : Writes p d x m) :
    Writes (wrap p) d (Fetch.field x) (6*x.length+m+6) := by
  have b : Exec (Retain.put (S:=Area p.Space Bool) false) (Retain.bank d (room x []) [])
      (Retain.bank d (room x []) [false]) 1 := by
    apply Fetch.act_eq;intro i;cases i <;> rfl
  have u := flipped (S:=p.Space) (T:=Bool) d x [] [false]
  have v := pairs_run (S:=p.Space) (T:=Bool) d x.reverse [false]
  rw [List.append_nil] at u
  rw [List.reverse_reverse,List.length_reverse,pairs_end] at v
  exact ((stored a).seq (b.within.seq (u.within.seq v.within))).weaken (by omega)

def choose (p q r : Retain.Test I) : Retain.Test I :=
  letI := p.dec
  letI := q.dec
  letI := r.dec
  ⟨Sum p.Space (Sum q.Space r.Space),union p.enum (union q.enum r.enum),inferInstance,
    .seq (left.link p.code) (.branch (fun v => decide (v .out=some true))
      (.seq Retain.pop (right.link (left.link q.code)))
      (.seq Retain.pop (right.link (right.link r.code))))⟩

theorem choose_run {b : Bool} (h : Eval p d b m) (a : Writes q d x n) (c : Writes r d y k) :
    Writes (choose p q r) d (if b then x else y) (m+n+k+4) := by
  obtain ⟨_,e,h₀⟩ := left_run (T:=Sum q.Space r.Space) h
  obtain ⟨_,g,h₁⟩ := right_run (S:=p.Space) (left_run (T:=r.Space) a)
  obtain ⟨_,f,h₂⟩ := right_run (S:=p.Space) (right_run (S:=q.Space) c)
  cases b with
  | false => exact ⟨_,.seq e (.no rfl (.seq (popped d false) f)),by omega⟩
  | true => exact ⟨_,.seq e (.yes rfl (.seq (popped d true) g)),by omega⟩

end Foundations.Machine.Front
