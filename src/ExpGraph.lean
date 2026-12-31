import ExpEdges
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

theorem Plan.diagram (p : Plan n a φ E S) : Diagram n a φ (fun x => Bridge.tests (E x) (S x)) := by
  obtain ⟨δ,h⟩ := p.input.width.index_inputs
  have t := p.map δ
  have z := t.vertex h
  refine ⟨p.input.width,t.initial z,?_,t.clear z,?_⟩
  · exact t.green (i:=fun i =>
      (Lasso.Code.decode (tasks (E i.1) (S i.1)) i.2.val).root) z.root.snd
  · obtain ⟨ε,h₁,h₂⟩ := p.input.width.ends_inputs
    have w := p.map ε
    exact w.arc (w.vertex h₁) (w.vertex h₂)

end Foundations.Machine.Bounded
