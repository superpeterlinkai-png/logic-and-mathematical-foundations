import RetainUpper
import AlternationGeneration
set_option autoImplicit false
namespace Foundations.Machine.Single
open Alternation
variable {L : Language}

/-- The very word printed by the finite lower-bound generator becomes the
    complete initial input of the single-tape solver. Its clock counts only
    this latter run. -/
theorem reduced_run (G : Generator) (x : Word)
    (r : ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length)) :
    ∃ t ≤ TotalCost.tower (6*G.limit x.length+22),
      solver.answer (solver.run (G.generate x).1 t).state = some (L x) := by
  obtain ⟨k,le,e⟩ := decides (G.generate x).1
  change _ = some (Pipeline.decideBits (G.generate x).1).1 at e
  rw [r.answer] at e
  exact ⟨k,Nat.le_trans le (TotalCost.mono (polynomial.mono r.length)),e⟩

theorem generated_runs (h : DoubleTime L) :
    ∃ G : Generator, IsPoly G.limit ∧ IsPoly (fun n => 6*G.limit n+22) ∧
      ∀ x, (G.generate x).2 ≤ G.limit x.length ∧
        ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length) ∧
        ∃ t ≤ TotalCost.tower (6*G.limit x.length+22),
          solver.answer (solver.run (G.generate x).1 t).state = some (L x) := by
  obtain ⟨G,p,r⟩ := finite_lower h
  exact ⟨G,p,polynomial.comp p,fun x =>
    ⟨(r x).1,(r x).2,reduced_run (L:=L) G x (r x).2⟩⟩

/-- The same deterministic single-tape model is used on both sides.
    The lower-bound witness retains the generator's own traversal count. -/
theorem upper_and_lower :
    DoubleTime language ∧
      ∀ L : Language, DoubleTime L →
        ∃ G : Generator, IsPoly G.limit ∧ ∀ x,
          (G.generate x).2 ≤ G.limit x.length ∧ (G.generate x).1.length ≤ G.limit x.length ∧
          language (G.generate x).1 = L x ∧
          ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length) ∧
          ∃ t ≤ TotalCost.tower (6*G.limit x.length+22),
            solver.answer (solver.run (G.generate x).1 t).state = some (L x) := by
  refine ⟨upper,?_⟩
  intro L h
  obtain ⟨G,p,_,r⟩ := generated_runs h
  exact ⟨G,p,fun x => ⟨(r x).1,(r x).2.1.length,(r x).2.1.answer,(r x).2⟩⟩

end Foundations.Machine.Single
