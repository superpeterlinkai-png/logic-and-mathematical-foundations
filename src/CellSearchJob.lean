import CellSearchCode
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded.Savitch
open Breakpoint Bits Stack Front
variable {X : Type} {k : Nat} {n : X → Nat} {a : X → Word} {w : X → Nat}
  {D : (x : X) → Search (Vertex (w x))} [∀ x, DecidableRel (D x).edge]
  [∀ x, DecidablePred (D x).start] [∀ x, DecidablePred (D x).first]
  [∀ x, DecidablePred (D x).second]

structure Job (w : X → Nat) (T : Nat → Type) where
  x : X
  f : T (w x)
  l : List (Wait (w x))
  cap : l.length ≤ w x

abbrev Current (w : X → Nat) := Job w Focus
abbrev Returned (w : X → Nat) := Job w (fun _ => Bool)

def packState (a : X → Word) (i : Current w) := pair (a i.x) (code (i.f,i.l))
def sendState (a : X → Word) (D : (x : X) → Search (Vertex (w x))) [∀ x, DecidableRel (D x).edge]
    (i : Current w) := emit (a i.x) (D i.x) (i.f,i.l)

theorem source (h : K n a (fun x => bars (w x))) :
    K (fun i : Current w => n i.x) (packState a) (packState a) := by
  have len := h.width_small
  have total : Small n (fun x => limit (w x)) :=
    (len.add (.const _ 2)).mul (((Small.const n 8).mul len).add (.const _ 8))
  apply K.source
  exact Small.pair (l:=fun i => a i.x) (r:=fun i => code (i.f,i.l)) (h.input.pull Job.x)
    ((total.pull Job.x).le (fun i => code_size _ i.cap))

structure Work (k : Nat) where
  d : Fin (k+1)
  u : Vertex k
  v : Vertex k
  c : Option (Fin (2^k+1))

def Work.focus (f : Work k) : Focus k :=
  match f.c with
  | none => .call f.d f.u f.v
  | some c => .loop f.d f.u f.v c

def Work.counter (f : Work k) := (f.c.map indexCode).getD []

def activeJob (j : Job w Work) : Current w := ⟨j.x,j.f.focus,j.l,j.cap⟩

theorem work_code (f : Work k) (l : List (Wait k)) :
    code (f.focus,l) = activeWord f.c.isSome (bars f.d.val) (encode f.u) (encode f.v)
      f.counter (pending l) := by
  obtain ⟨d,u,v,c⟩ := f
  cases c <;> rfl

theorem work_step (a : Word) (G : Search (Vertex k)) [DecidableRel G.edge]
    (f : Work k) (l : List (Wait k)) :
    emit a G (f.focus,l) = true::pair a
      (if f.c.isSome then
        loopNext (bars f.d.val) (encode f.u) (encode f.v) f.counter (pending l)
      else callNext (decide (f.u=f.v ∨ G.edge f.u f.v))
        (bars f.d.val) (encode f.u) (encode f.v) (bars k) (pending l)) := by
  obtain ⟨d,u,v,c⟩ := f
  cases c with
  | none => exact call_step ..
  | some => exact loop_step ..

def retJob (j : Returned w) : Current w := ⟨j.x,.ret j.f,j.l,j.cap⟩

structure Returning (w : X → Nat) where
  x : X
  b : Bool
  r : Wait (w x)
  l : List (Wait (w x))
  cap : (r::l).length ≤ w x

def popJob (j : Returning w) : Returned w := ⟨j.x,j.b,j.r::j.l,j.cap⟩

section Pieces
variable {d u v z c rest : X → Word} {t b : X → Bool}

theorem writeFrame (flag : Bit n a t) (hd : K n a d) (hu : K n a u) (hv : K n a v)
    (hz : K n a z) (hr : K n a rest) :
    K n a (fun x => frameWord (t x) (d x) (u x) (v x) (z x) (rest x)) :=
  K.cons flag (hd.pair (hu.pair (hv.pair (hz.pair hr))))

theorem writeActive (tag : Bool) (hd : K n a d) (hu : K n a u) (hv : K n a v)
    (hc : K n a c) (hr : K n a rest) :
    K n a (fun x => activeWord tag (d x) (u x) (v x) (c x) (rest x)) :=
  ((hd.pair (hu.pair (hv.pair (hc.pair hr)))).mark tag).mark true

theorem writeRet (answer : Bit n a b) (hr : K n a rest) :
    K n a (fun x => retWord (b x) (rest x)) := (K.cons answer hr).mark false

theorem writeCall (answer : Bit n a b) (hd : K n a d) (hu : K n a u) (hv : K n a v)
    (hw : K n a c) (hr : K n a rest) :
    K n a (fun x => callNext (b x) (d x) (u x) (v x) (c x) (rest x)) :=
  hd.empty.ite (writeRet answer hr) (writeActive true hd.tail hu hv (hw.mark true) hr)

theorem writeLoop (hd : K n a d) (hu : K n a u) (hv : K n a v) (hc : K n a c) (hr : K n a rest) :
    K n a (fun x => loopNext (d x) (u x) (v x) (c x) (rest x)) :=
  hc.empty.ite (writeRet (Bit.const hu false) hr)
    (writeActive false hd hu hc.tail (hd.lit []) (writeFrame (Bit.const hu false) hd hu hv hc.tail hr))

theorem writeBack (answer : Bit n a b) (flag : Bit n a t) (hd : K n a d)
    (hu : K n a u) (hv : K n a v) (hz : K n a z) (hr : K n a rest) :
    K n a (fun x => backNext (b x) (t x) (d x) (u x) (v x) (z x) (rest x)) :=
  answer.ite (flag.ite (writeRet (Bit.const hu true) hr)
    (writeActive false hd hz hv (hd.lit []) (writeFrame (Bit.const hu true) hd hu hv hz hr)))
    (writeActive true hd hu hv (hz.isZero.ite (hz.lit []) (hz.decrement.mark true)) hr)

end Pieces

end Foundations.Machine.Bounded.Savitch
