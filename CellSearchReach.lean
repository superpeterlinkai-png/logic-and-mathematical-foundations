import CellSearchStep

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Bounded
open Breakpoint Bits Stack Front
variable {X Y : Type} {n : X → Nat} {a : X → Word} {w : X → Nat}
  {D : (x : X) → Search (Vertex (w x))} [∀ x, DecidableRel (D x).edge]
  [∀ x, DecidablePred (D x).start] [∀ x, DecidablePred (D x).first]
  [∀ x, DecidablePred (D x).second]

namespace Savitch

def reroute (j : Y → X) (r : Current (fun y => w (j y))) : Current w :=
  ⟨j r.x,r.f,r.l,r.cap⟩

theorem path (a : X → Word) (D : (x : X) → Search (Vertex (w x))) [∀ x, DecidableRel (D x).edge]
    (j : Y → X) (y : Y) (s : State (w (j y))) (b : Bool)
    (p : Runs (D (j y)) s (.ret b,[])) :
    Reach Job.x (fun r => packState a (reroute j r)) (fun r => sendState a D (reroute j r))
      y (pair (a (j y)) (code s)) [b] := by
  generalize e : ((.ret b,[]) : State (w (j y))) = t at p
  induction p with
  | @stop z h =>
    subst z
    exact Route.last ⟨⟨y,.ret b,[],h⟩,rfl,rfl,rfl⟩
  | @push s u h _ ih =>
    obtain ⟨f,l⟩ := s
    cases f with
    | call d x z => exact Route.more ⟨⟨y,.call d x z,l,h⟩,rfl,rfl,rfl⟩ (ih e)
    | loop d x z c => exact Route.more ⟨⟨y,.loop d x z c,l,h⟩,rfl,rfl,rfl⟩ (ih e)
    | ret r =>
      cases l with
      | nil => cases r <;> exact ih e
      | cons u l => exact Route.more ⟨⟨y,.ret r,u::l,h⟩,rfl,rfl,rfl⟩ (ih e)

end Savitch

open Savitch

/-- The depth bound in Stack.execute controls every encoded stack presented
    to transition. A path of length up to 2^w may be tested at depth w. -/
theorem RealizableSearch.reachOn (h : RealizableSearch n a w D)
    (j : Y → X) {s : Y → Word} (base : K (fun y => n (j y)) s (fun y => a (j y)))
    {u v : (y : Y) → Vertex (w (j y))}
    (left : K (fun y => n (j y)) s (fun y => encode (u y)))
    (right : K (fun y => n (j y)) s (fun y => encode (v y))) :
    Bit (fun y => n (j y)) s (fun y => (D (j y)).reach (w (j y)) (u y) (v y)) := by
  have init := writeActive false (base.thenK (h.width.pull j)) left right (base.lit []) (base.lit [])
  refine (base.pair init).thenK (iterate (i:=Job.x) ((transition h).pull (reroute j)) ?_)
  intro y
  exact path a D j y _ _ (execute _ _ _)

theorem RealizableSearch.reach (h : RealizableSearch n a w D) :
    Bit (fun i : Ends w => n i.1)
      (fun i => pair (a i.1) (pair (encode i.2.1) (encode i.2.2)))
      (fun i => (D i.1).reach (w i.1) i.2.1 i.2.2) := by
  have src := K.source (K.input h.edge)
  exact h.reachOn Sigma.fst src.fst src.snd.fst src.snd.snd

end Foundations.Machine.Bounded
