import ExpState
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

/-- The two directions of the layer condition and the carry of unfinished
    jobs are tested separately, over decoded rows and marked rows. -/
def transfer {f : BForm} {e b : Probe f} (s t : Lasso.State (tasks e b)) :=
  let L := tasks e b
  Bridge.OK (holds s.live) ∧ s.live s.root.1=true ∧ hop L R t.view.live s.root t.root ∧
  (∀ y, holds t.live y → ∃ z, holds s.live z ∧ R z y) ∧
  (∀ i : Mark L, s.live i.1=true → e s.live i.1=true ∨ ∃ k, hop L R t.view.live i k) ∧
  (∀ i, s.debt i=true → s.live i.1=true) ∧
  (∀ i, ((s.debt i=true ∨ (Breakpoint.Empty s.view.debt ∧ s.live i.1=true)) ∧
    ¬ Green L i.2 ∧ ¬ e s.live i.1=true) → ∃ k, hop L R t.view.live i k ∧ t.debt k=true)

theorem transfer_iff {f : BForm} {e b : Probe f} (s t : Lasso.State (tasks e b)) :
    transfer s t ↔ ((Bridge.tests e b).logical f).edge s.view t.view := by
  have m : (fun x y : RowF f => (Bridge.move x y).out=true)=R :=
    funext fun x => funext fun y => propext (Bridge.move_iff x y)
  simp only [transfer,Tests.logical,diagram,Lasso.pending,Lasso.State.view,Bridge.tests,m,
    asBool_mask,Bridge.valid_iff,Bridge.move_iff]
  rfl

namespace Plan

theorem arc (p : Plan n a φ E S) (hs : Ready n a s) (ht : Ready n a t) :
    Testable n a (fun x => ((Bridge.tests (E x) (S x)).logical (φ x)).edge
      (s x).view (t x).view) := by
  suffices h : Testable n a (fun x => transfer (s x) (t x)) from h.iff (fun _ => transfer_iff _ _)
  refine (p.input.valid hs.live).both ((p.input.member hs.live hs.root.fst).both
    ((p.stepTo ht hs.root ht.root).both ((p.input.fromTo hs.live ht.live).both
    ((p.marks.all (p:=fun x i => (s x).live i.1=true → E x (s x).live i.1=true ∨
      ∃ k, hop (tasks (E x) (S x)) R (t x).view.live i k) ?_).both
    ((p.marks.all (p:=fun x i => (s x).debt i=true → (s x).live i.1=true) ?_).both
    (p.marks.all (p:=fun x i => (((s x).debt i=true ∨
      (Breakpoint.Empty (s x).view.debt ∧ (s x).live i.1=true)) ∧
      ¬ Green (tasks (E x) (S x)) i.2 ∧ ¬ E x (s x).live i.1=true) →
      ∃ k, hop (tasks (E x) (S x)) R (t x).view.live i k ∧ (t x).debt k=true) ?_))))))
  · intro Y j d i δ hi
    have w := p.map δ
    have u := hs.map δ
    refine (w.input.member u.live hi.fst).imp ((w.exiting u.live hi.fst).either
      (w.marks.some (p:=fun y k => hop (tasks (E (j y)) (S (j y))) R
        (t (j y)).view.live (i y) k) ?_))
    intro Z l a k ε hk
    exact (w.map ε).stepTo (ht.map (δ.trans ε)) (hi.atBase ε) hk
  · intro Y j d i δ hi
    have w := p.map δ
    exact (w.seen (hs.map δ) hi).imp (w.input.member (hs.map δ).live hi.fst)
  · intro Y j d i δ hi
    have w := p.map δ
    refine (w.waiting (hs.map δ) hi).imp
      (w.marks.some (p:=fun y k => hop (tasks (E (j y)) (S (j y))) R
        (t (j y)).view.live (i y) k ∧ (t (j y)).debt k=true) ?_)
    intro Z l a k ε hk
    have v := ht.map (δ.trans ε)
    exact ((w.map ε).stepTo v (hi.atBase ε) hk).both ((w.map ε).seen v hk)
end Plan

end Foundations.Machine.Bounded
