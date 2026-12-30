import CellSearchReach

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Foundations.Machine.Bounded
open Breakpoint Bits Stack Front
variable {X : Type} {n : X → Nat} {a : X → Word} {w : X → Nat}
  {D : (x : X) → Search (Vertex (w x))} [∀ x, DecidableRel (D x).edge]
  [∀ x, DecidablePred (D x).start] [∀ x, DecidablePred (D x).first]
  [∀ x, DecidablePred (D x).second]

/-- Extending the input by one w-bit vertex preserves the original size
    parameter. In particular this can be iterated a fixed number of times. -/
theorem K.withIndex (h : K n a (fun x => bars (w x))) :
    K (fun i : Index w => n i.1) (fun i => Bounded.pair (a i.1) (encode i.2))
      (fun i => bars (w i.1)) := by
  have size : Small (fun i : Index w => n i.1) (fun i => (encode i.2).length) :=
    (h.width_small.pull Sigma.fst).le (fun i => Nat.le_of_eq (Bits.length i.2))
  have src := K.source (Small.pair (l:=fun i : Index w => a i.1) (r:=fun i => encode i.2)
    (h.input.pull Sigma.fst) size)
  exact src.fst.thenK (h.pull Sigma.fst)

/-- Four finite scans realize the original search, keeping the explicit
    b → c edge even when each of the three reachability tests is reflexive. -/
theorem RealizableSearch.check (h : RealizableSearch n a w D) :
    Bit n a (fun x => (D x).check) := by
  unfold Search.check
  apply K.scan h.width
  apply K.scan h.width.withIndex
  apply K.scan h.width.withIndex.withIndex
  apply K.scan h.width.withIndex.withIndex.withIndex
  have src := K.source h.width.withIndex.withIndex.withIndex.withIndex.input
  have base := src.fst.fst.fst.fst
  have s := src.fst.fst.fst.snd
  have u := src.fst.fst.snd
  have v := src.fst.snd
  have z := src.snd
  have start := h.start.onIndex (test:=fun x i => decide ((D x).start i)) base s
  have first := h.first.onIndex (test:=fun x i => decide ((D x).first i)) base u
  have second := h.second.onIndex (test:=fun x i => decide ((D x).second i)) base v
  have su := h.reach.onEnds (test:=fun x => (D x).reach (w x)) base s u
  have uv := h.reach.onEnds (test:=fun x => (D x).reach (w x)) base u v
  have vz := h.edge.onEnds (test:=fun x i j => decide ((D x).edge i j)) base v z
  have zu := h.reach.onEnds (test:=fun x => (D x).reach (w x)) base z u
  exact start.and (first.and (second.and (su.and (uv.and (vz.and zu)))))

end Foundations.Machine.Bounded
