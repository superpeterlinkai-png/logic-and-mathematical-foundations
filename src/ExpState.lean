import ExpSem
import FieldVertex
import CellGraph
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding Lasso Breakpoint.Clock
open Bridge (holds label bit R localTest)
variable {φ : X → BForm} {E S : (x:X) → Probe (φ x)}
  {j : Y → X} {d : Y → Word}
  {q r : (x:X) → RowF (φ x)} {U V : (x:X) → RowSet (φ x)}


attribute [local instance] Tableau.Enum.eqDec
variable {s t : (x:X) → Lasso.State (tasks (E x) (S x))}
  {i k : (x:X) → Mark (tasks (E x) (S x))}

structure Ready (n : X → Nat) (a : X → Word)
    (s : (x:X) → Lasso.State (tasks (E x) (S x))) : Prop where
  live : K n a (fun x => Keys.vector (s x).live)
  debt : K n a (fun x => Keys.vector (s x).debt)
  root : K n a (fun x => markKey (s x).root)

theorem Ready.map (h : Ready n a s) (δ : LinkTo n a d j) :
    Ready (fun y => n (j y)) d (fun y => s (j y)) :=
  ⟨h.live.atBase δ,h.debt.atBase δ,h.root.atBase δ⟩

namespace Plan

theorem vertex (p : Plan n a φ E S)
    {z : (x:X) → Fin (2^Bridge.W (φ x))}
    (hz : K n a (fun x => Breakpoint.Bits.encode (z x))) :
    Ready n a (fun x => Lasso.Code.decode (tasks (E x) (S x)) (z x).val) := by
  let L := fun x => tasks (E x) (S x)
  have b := p.input.text.scheduleLength (t:=fun x => Bridge.tests (E x) (S x))
  have o := readDefault (f:=φ) (L:=L) p.input.columns b
  exact ⟨readLive (f:=φ) (L:=L) p.input.rows hz,
    readDebt (f:=φ) (L:=L) p.input.rows p.marks hz,
    readRoot (f:=φ) (L:=L) p.input.rows p.marks hz o⟩

theorem seen (p : Plan n a φ E S) (hs : Ready n a s)
    (hi : K n a (fun x => markKey (i x))) :
    Testable n a (fun x => (s x).debt (i x)=true) :=
  (readVector (A:=fun x => Mark (tasks (E x) (S x))) (k:=fun _ => markKey)
    p.marks hs.debt hi (fun _ => markKey_inj)).test

theorem clear (p : Plan n a φ E S) (hs : Ready n a s) :
    Testable n a (fun x => Breakpoint.Empty (s x).view.debt) := by
  refine p.marks.all (p:=fun x z => ¬(s x).debt z=true) ?_
  intro Y j d z δ hz
  exact ((p.map δ).seen (hs.map δ) hz).neg

theorem initial (p : Plan n a φ E S) (hs : Ready n a s) :
    Testable n a (fun x => ((Bridge.tests (E x) (S x)).logical (φ x)).start (s x).view) := by
  refine ((p.first hs.live hs.root.fst).both (p.clear hs)).iff ?_
  intro x
  simp only [Tests.logical,diagram,Lasso.State.view,asBool_mask]
  rfl

theorem stepTo (p : Plan n a φ E S) (ht : Ready n a t)
    (hi : K n a (fun x => markKey (i x))) (hk : K n a (fun x => markKey (k x))) :
    Testable n a (fun x => hop (tasks (E x) (S x)) R (t x).view.live (i x) (k x)) :=
  ((p.input.edges hi.fst hk.fst).both (p.clock (i:=i) (k:=k) hi hk.snd)).both
    (p.input.member ht.live hk.fst)

theorem waiting (p : Plan n a φ E S) (hs : Ready n a s)
    (hi : K n a (fun x => markKey (i x))) :
    Testable n a (fun x => ((s x).debt (i x)=true ∨
      (Breakpoint.Empty (s x).view.debt ∧ (s x).live (i x).1=true)) ∧
        ¬ Green (tasks (E x) (S x)) (i x).2 ∧ ¬ E x (s x).live (i x).1=true) :=
  ((p.seen hs hi).either ((p.clear hs).both (p.input.member hs.live hi.fst))).both
    ((p.green (i:=i) hi.snd).neg.both (p.exiting hs.live hi.fst).neg)
end Plan

end Foundations.Machine.Bounded
