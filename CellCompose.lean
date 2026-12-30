import CellCmd
import FrontPolyMachine

set_option autoImplicit false
namespace Foundations.Machine.Tiny
open Single Front
open Retain (Port zero)
variable {I S T : Type} {p q r : Retain.Test Unit} {x y z : Word} {m N K : Nat}

/-- A word routine restores the input and clears all its working registers. -/
def Runs (p : Retain.Test Unit) (x y : Word) (N : Nat) : Prop :=
  Space p.code (Retain.bank (fun _ => x) zero []) (Retain.bank (fun _ => x) zero y) N

theorem Runs.input (a : Runs p x y N) : x.length ≤ N :=
  Space.start a (.arg ())

theorem Runs.output (a : Runs p x y N) : y.length ≤ N :=
  Space.finish a .out

theorem Runs.weaken (a : Runs p x y N) (le : N ≤ K) : Runs p x y K :=
  Space.weaken a le

theorem zero_fits : Fits (zero (S:=S)) N := fun _ => Nat.zero_le _

theorem bank_fits {d : Data I} {s : Data S} {w : Word}
    (hd : Fits d N) (hs : Fits s N) (hw : w.length ≤ N) : Fits (Retain.bank d s w) N := by
  intro i
  cases i with
  | arg i => exact hd i
  | pad i => exact hs i
  | out => exact hw

theorem Runs.writes (a : Writes p (fun _ => x) y m) (le : x.length+m ≤ N) :
    Runs p x y N :=
  Within.space a (bank_fits (fun _ => Nat.le_refl _) zero_fits (Nat.zero_le _)) le

theorem Runs.raw [DecidableEq p.Space] (a : Runs p x y N) :
    Space p.code (Single.input (.arg ()) x) (Retain.bank (fun _ => x) zero y) N := by
  have e : Single.input (.arg ()) x = Retain.bank (fun _ : Unit => x) (zero (S:=p.Space)) [] := by
    funext i
    cases i with
    | arg i => cases i; simp [Single.input,Retain.bank]
    | pad | out => simp [Single.input,Retain.bank,zero]
  rw [e]
  exact a

section Wire
variable {d : Data I} {c : Cmd (Port I S)} {t : Cmd (Port I T)}

theorem left (a : Space c (Retain.bank d zero []) (Retain.bank d zero y) N) :
    Space ((Retain.left (T:=T)).link c) (Retain.bank d zero []) (Retain.bank d zero y) N := by
  have e (w : Word) : (Retain.left (T:=T)).embed zero (Retain.bank d (zero (S:=S)) w) =
      Retain.bank d zero w := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e y]
  exact Wiring.space _ _ zero_fits a

theorem right (a : Space t (Retain.bank d zero []) (Retain.bank d zero y) N) :
    Space ((Retain.right (S:=S)).link t) (Retain.bank d zero []) (Retain.bank d zero y) N := by
  have e (w : Word) : (Retain.right (S:=S)).embed zero (Retain.bank d (zero (S:=T)) w) =
      Retain.bank d zero w := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e y]
  exact Wiring.space _ _ zero_fits a

theorem store (a : Space c (Retain.bank d zero []) (Retain.bank d zero y) N) :
    Space ((storeWire (T:=T)).link c) (Retain.bank d zero [])
      (Retain.bank d (room y []) []) N := by
  have v := (storeWire (T:=T)).space zero zero_fits a
  have e : (storeWire (T:=T)).embed zero (Retain.bank d (zero (S:=S)) []) =
      Retain.bank d zero [] := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  have h : (storeWire (T:=T)).embed zero (Retain.bank d (zero (S:=S)) y) =
      Retain.bank d (room y []) [] := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [e,h] at v
  exact v

theorem tail (a : Space t (Retain.bank d zero []) (Retain.bank d zero z) N)
    (fr : Fits (Retain.bank d (room (S:=S) (T:=T) y []) []) N) :
    Space ((tailWire (S:=S)).link t) (Retain.bank d (room y []) [])
      (Retain.bank d (room y []) z) N := by
  let base := Retain.bank d (room (S:=S) (T:=T) y []) []
  have e (w : Word) : tailWire.embed base (Retain.bank d (zero (S:=T)) w) =
      Retain.bank d (room y []) w := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e z]
  exact tailWire.space base fr a

theorem use_saved {u : Cmd (Port (Option I) T)}
    (a : Space u (Retain.bank (Retain.add d y) zero []) (Retain.bank (Retain.add d y) zero z) N) :
    Space ((bindWire (S:=S)).link u) (Retain.bank d (room y []) [])
      (Retain.bank d (room y []) z) N := by
  have e (w : Word) : (bindWire (S:=S)).embed zero
      (Retain.bank (Retain.add d y) (zero (S:=T)) w) = Retain.bank d (room y []) w := by
    funext i
    cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e z]
  exact bindWire.space zero zero_fits a

end Wire

theorem Runs.cat (a : Runs p x y N) (b : Runs q x z N) :
    Runs (Front.append p q) x (y++z) (10*N+10) := by
  let d := fun _ : Unit => x
  have first := store (T:=q.Space) a
  have second := tail b first.finish
  have h := flipped (S:=p.Space) (T:=q.Space) d y [] z
  have w := word_run (S:=p.Space) (T:=q.Space) d y.reverse z
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.length_reverse] at w
  have size := a.output
  exact Space.seq (first.weaken (by omega)) (.seq (second.weaken (by omega))
    ((h.within.seq w.within).space second.finish (by omega)))

theorem Runs.field (a : Runs p x y N) : Runs (Front.wrap p) x (Fetch.field y) (10*N+10) := by
  let d := fun _ : Unit => x
  have first := store (T:=Bool) a
  have b : Exec (Retain.put (S:=Area p.Space Bool) false) (Retain.bank d (room y []) [])
      (Retain.bank d (room y []) [false]) 1 := by
    apply Fetch.act_eq
    intro i
    cases i <;> rfl
  have h := flipped (S:=p.Space) (T:=Bool) d y [] [false]
  have w := pairs_run (S:=p.Space) (T:=Bool) d y.reverse [false]
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.length_reverse,pairs_end] at w
  have size := a.output
  exact Space.seq (first.weaken (by omega))
    ((b.within.seq (h.within.seq w.within)).space first.finish (by omega))

/-- The second routine sees the saved output under the new argument none.
    The original input stays in the enclosing frame. -/
def savedWire : Wiring (Port Unit T) (Port (Option Unit) T) where
  read i := match i with
    | .arg _ => .arg none
    | .pad t => .pad t
    | .out => .out
  write i := match i with
    | .arg none => some (.arg ())
    | .arg (some _) => none
    | .pad t => some (.pad t)
    | .out => some .out
  law i := by
    cases i with
    | arg j => cases j; rfl
    | _ => rfl

def saved (q : Retain.Test Unit) : Retain.Test (Option Unit) :=
  ⟨q.Space,q.enum,q.dec,savedWire.link q.code⟩

def comp (p q : Retain.Test Unit) := Front.bind p (saved q)

theorem Runs.saved_run (a : Runs q y z N) (hx : x.length ≤ N) :
    let d := Retain.add (fun _ : Unit => x) y
    Space (saved q).code (Retain.bank d zero []) (Retain.bank d zero z) N := by
  intro d
  let base := Retain.bank d (zero (S:=q.Space)) []
  have fit : Fits d N := by
    intro j
    cases j with
    | none => exact a.input
    | some => exact hx
  have e (w : Word) : savedWire.embed base (Retain.bank (fun _ : Unit => y) zero w) =
      Retain.bank d zero w := by
    funext i
    cases i with
    | arg j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e z]
  exact savedWire.space base (bank_fits fit zero_fits (Nat.zero_le _)) a

theorem Runs.comp (a : Runs p x y N) (b : Runs q y z N) :
    Runs (Tiny.comp p q) x z (10*N+10) := by
  letI := p.dec
  letI := q.dec
  let d := fun _ : Unit => x
  have first := store (T:=q.Space) a
  have second := use_saved (S:=p.Space) (b.saved_run a.input)
  have h : Exec (Retain.erase (Area.saved (S:=p.Space) (T:=q.Space)))
      (Retain.bank d (room y []) z) (Retain.bank d zero z) (2*y.length+1) := by
    apply Retain.erase_run
    · rfl
    · intro i hi
      cases i <;> first | rfl | contradiction
  have size := a.output
  exact Space.seq (first.weaken (by omega)) (.seq (second.weaken (by omega))
    (h.space second.finish (by omega)))

theorem Runs.yes (a : Runs p x [true] N) (b : Runs q x y N) :
    Runs (Front.choose p q r) x y (10*N+10) := by
  have start := left (T:=Sum q.Space r.Space) a
  have branch := right (S:=p.Space) (left (T:=r.Space) b)
  exact Space.seq (start.weaken (by omega)) (.yes rfl (.seq
    ((Retain.popped _ true).space start.finish (by omega)) (branch.weaken (by omega))))

theorem Runs.no (a : Runs p x [false] N) (b : Runs r x y N) :
    Runs (Front.choose p q r) x y (10*N+10) := by
  have start := left (T:=Sum q.Space r.Space) a
  have branch := right (S:=p.Space) (right (S:=q.Space) b)
  exact Space.seq (start.weaken (by omega)) (.no rfl (.seq
    ((Retain.popped _ false).space start.finish (by omega)) (branch.weaken (by omega))))

theorem Runs.program [DecidableEq p.Space] (a : Runs p x y N) :
    Space (Poly.Output.program p) (Single.input (.arg ()) x) (Single.input (.arg ()) y) (10*N+10) := by
  have first := store (T:=Bool) a
  have b := flipped (S:=p.Space) (T:=Bool) (fun _ : Unit => x) y [] []
  have c := Poly.Output.cleared (S:=p.Space) x y.reverse
  have d := Poly.Output.replaced (S:=p.Space) [] y.reverse
  rw [List.append_nil] at b
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at d
  rw [Poly.Output.start,Poly.Output.endData]
  have hx := a.input
  have hy := a.output
  exact Space.seq (first.weaken (by omega))
    ((b.within.seq (c.within.seq d.within)).space first.finish (by omega))

end Foundations.Machine.Tiny
