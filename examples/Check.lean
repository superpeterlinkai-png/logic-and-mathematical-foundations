import Reading
import DTDSComplete
import ExpSpace
import Sharp
import ThreeResult
import HistorySpectrum
import SingleTest
import SevenSpectrum
import SeparationCriterion
import S5Review
import S5Degree
import FidelityHit
import ConservativeHistorySynthesis

/- Run this file against the compiled modules produced by verify.py.
   These commands display statements and dependencies. They add no axioms. -/
open Foundations

-- Non-vacuous consequence across all or some completions
#check Reading.every_support
#check Reading.some_support
#check Reading.every_change
#check Reading.some_change
#print axioms Foundations.Reading.some_change

-- Full interpreted systems, the two-occurrence fragment and the restricted reduction
#check Machine.DTDS.end_to_end
#print axioms Foundations.Machine.DTDS.end_to_end
#check Machine.Bounded.end_to_end
#check Machine.Bounded.variants
#print axioms Foundations.Machine.Bounded.end_to_end
#check Three.reduction
#check Sharp.once_only
#check Sharp.minimum
#check Sharp.attained

-- A single frame, with a new valuation for each formula
#check Spectrum.classification
#check Spectrum.end_to_end
#print axioms Foundations.Spectrum.end_to_end
#check Tight.Exact.spectrum
#check Branching.supports_iff
#check Branching.separated_iff
#check Spectrum.bridge
#print axioms Foundations.Tight.Exact.spectrum

-- Independent checks of a model bound and of semantic preservation
#check S5Review.theorem2_fails
#print axioms Foundations.S5Review.theorem2_fails
#check S5Degree.corrected
#check S5Degree.budget_iff
#check Fidelity.minimal
#check ConservativeHistory.analyze_iff

-- k, number of boxes in an optimal single test (none means no finite test)
#eval [2,3,4,5,6,7,11,12].map fun k =>
  (k, (Spectrum.compile k).map fun f => (BinaryTree.scopes f).length)
#eval (List.range 71).filter fun k => !(Spectrum.admits k)
