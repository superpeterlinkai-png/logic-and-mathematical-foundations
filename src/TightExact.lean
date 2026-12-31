import TightEscape
import ThreeThreshold
set_option autoImplicit false

/-!
# Exact simultaneous multiplicity on a single binary universal frame

All departures are measured from the same point. A valuation may depend
on the formula. The frame, distinguished point and sequence of bounds do not.
-/
namespace Foundations.Tight.Exact
open Recall Recall.BForm BinaryTree ThreeProbe
variable {H : Type} {s : Slice H} {h : H} {n k : Nat}

theorem universal : Universal U base := by
  intro a b e
  rcases classify_exact a b with w|w|⟨f,q,g,p⟩
  · exact ThreePolarity.comprehensive mem marked a w e
  · exact ThreeSingle.transfer mem marked w e
  obtain ⟨_,r₀,v,_,m,z⟩ := e
  rcases p.body.inside with l|r
  · exact passive_case m p l.1 z
  by_cases u : ForcesNow r₀ v q g
  · exact active_case m p u z
  exact escape_case m p r u z

theorem simultaneous :
    Memory U ∧ Binary U ∧ Universal U base ∧ ∀ n, Bound U base n (n+1) :=
  ⟨mem,binary,universal,limit⟩

theorem necessary (m : Memory s) (b : Binary s) (u : Universal s h)
    (w : Bound s h n k) : n+1≤k :=
  Nat.le_of_not_lt fun r => fails m b w r u

theorem weaken (w : Bound s h n k) {l : Nat} (e : k≤l) : Bound s h n l := by
  obtain ⟨c,j⟩ := w
  exact ⟨fun x => ⟨(c x).val,Nat.lt_of_lt_of_le (c x).isLt e⟩,
    fun x y a b d r => j x y a b d (Fin.ext (congrArg (@Fin.val l) r))⟩

theorem exact_at (n k : Nat) : Bound U base n k ↔ n+1≤k :=
  ⟨necessary mem binary universal,weaken (limit n)⟩

theorem profile (b : Nat → Nat) :
    (∃ (A : Type) (r : Slice A) (x : A),
      Memory r ∧ Binary r ∧ Universal r x ∧ ∀ n, Bound r x n (b n)) ↔
    ∀ n, n+1≤b n :=
  ⟨fun ⟨_,_,_,m,z,u,c⟩ n => necessary m z u (c n),
    fun p => ⟨_,_,_,mem,binary,universal,fun n => (exact_at n _).mpr (p n)⟩⟩

end Foundations.Tight.Exact
