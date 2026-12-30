import SearchEngine
import DTDSComplete

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Breakpoint.Engine
open Bridge Recall Encoding Lasso Lasso.Storage
attribute [local instance] Tableau.Enum.eqDec
variable {f : BForm} {I : Type} {w B : Nat}

theorem result (k : Kernel w B) (b : Bool) :
    Done k.search b ↔ k.run.1=b := by
  rw [decides]
  have e : k.search.check=true ↔ k.run.1=true := k.search.correct.trans k.correct.symm
  rw [Bool.eq_iff_iff.mpr e]

def mainTests (f : BForm) : Tests (Row f) :=
  tests (fun v x => (Storage.tail v x).1) (fun _ q => label q f)

def subTests (v : Mask f) (x : Row f) : Tests (Row f) :=
  tests (fun _ _ => false) (fun u q => (first v x u q).out)

def Main (f : BForm) := ((mainTests f).boundedKernel f (reserve f)).search
def Sub (v : Mask f) (x : Row f) := ((subTests v x).boundedKernel f (base f)).search

instance mEdge : DecidableRel (Main f).edge := Kernel.edgeDec _
instance mStart : DecidablePred (Main f).start := Kernel.startDec _
instance mFirst : DecidablePred (Main f).first := Kernel.firstDec _
instance mSecond : DecidablePred (Main f).second := Kernel.secondDec _
variable (v : Mask f) (x : Row f)
instance sEdge : DecidableRel (Sub v x).edge := Kernel.edgeDec _
instance sStart : DecidablePred (Sub v x).start := Kernel.startDec _
instance sFirst : DecidablePred (Sub v x).first := Kernel.firstDec _
instance sSecond : DecidablePred (Sub v x).second := Kernel.secondDec _

theorem subroutine (b : Bool) : Done (Sub v x) b ↔ (Storage.tail v x).1=b :=
  result _ _

theorem sub_answer : Done (Sub v x) true ↔ Exit (holds v) x := by
  rw [subroutine,tail_eq,suffix_correct]

theorem total (b : Bool) : Done (Main f) b ↔ (profile f).1=b :=
  result _ _

def work (p q : State (W f)) :=
  (dump p).length + (dump q).length + 49*frame (W f) +
    tables (mainTests f) + tables (subTests v x)

/-- Two live search stacks, both local tests, row scans and both tables. -/
theorem workspace (p q : State (W f)) (a : ok p) (b : ok q) :
    work v x p q ≤ 2^(4*nodes f+16) := by
  have size := width_bound f
  have u := Nat.mul_le_mul size size
  rw [← Nat.pow_add,show 2*nodes f+2+(2*nodes f+2)=4*nodes f+4 by omega] at u
  have t : 10*(W f*W f) ≤ 2^(4*nodes f+15) := by
    rw [show 4*nodes f+15=4*nodes f+4+11 by omega,Nat.pow_add _ _ 11,Nat.mul_comm 10]
    exact Nat.mul_le_mul u (by decide)
  have h := bill_bound _ _ size
  have s₁ := tables_fit (mainTests f)
  have s₂ := tables_fit (subTests v x)
  rw [show 2*nodes f+2+(2*nodes f+2)+11=4*nodes f+15 by omega] at h
  rw [show 4*nodes f+16=4*nodes f+15+1 by omega,Nat.pow_succ]
  unfold work
  unfold ok at a b
  unfold bill at h
  change (dump p).length ≤ (W f+2)*frame (W f) at a
  change (dump q).length ≤ (W f+2)*frame (W f) at b
  omega

theorem signed [DecidableEq I] [Tableau.Enum I] (i : I) (z : ∃ b, Polarity.inside b true f) :
    Done (Main f) true ↔ Machine.Interpreted.Sat (embed I f) :=
  (total _).trans (Machine.DTDS.signed_profile i z).1

theorem two [DecidableEq I] [Tableau.Enum I] (i : I) (z : (BinaryTree.scopes f).length ≤ 2) :
    Done (Main f) true ↔ Machine.Interpreted.Sat (embed I f) :=
  signed i (Polarity.unique_sign z true)

end Foundations.Breakpoint.Engine
