import FrontGenerate
import QueryProgram
import RetainLink
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Front

theorem checks : Checks Query.goodAt Query.cost := by
  intro J inst n d k live f t h a
  exact Query.goodAt_run d k live f t h a

def points {I : Type} [DecidableEq I] (k : I) := generator Query.goodAt k

theorem generates : Retain.Generates (points ()) (Query.cost+57) :=
  generates_of checks (by decide)

theorem exponent : Retain.degree (Query.cost+57) = 5366 := by decide

theorem prepares : Link.Prepares (Retain.pre (points ())) 5366 := by
  rw [← exponent]
  exact Retain.prepares generates

theorem testsAll : Link.TestsAll (Retain.check (points ())) 5366 := by
  rw [← exponent]
  exact Retain.testsAll generates

theorem decision : Retain.Decision (Retain.program (points ())) 13 :=
  Retain.sufficient (j:=13) generates (by decide)

end Foundations.Machine.Front

