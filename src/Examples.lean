import Grade
set_option autoImplicit false
namespace Foundations.Examples
open Polynomial Tableau Levels Support Coverage Cuts
-- Powerset of a two-element set, with union and intersection.
structure Flags where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

instance : OfNat Flags 0 := ⟨⟨false,false⟩⟩
instance : OfNat Flags 1 := ⟨⟨true,true⟩⟩
instance : Add Flags := ⟨fun x y => ⟨x.a || y.a,x.b || y.b⟩⟩
instance : Mul Flags := ⟨fun x y => ⟨x.a && y.a,x.b && y.b⟩⟩
def red : Flags := ⟨true,false⟩
def blue : Flags := ⟨false,true⟩
instance : Enum Flags where
  vals := [0,red,blue,1]
  all x := by rcases x with ⟨a,b⟩;cases a <;> cases b <;> decide

attribute [local instance] Enum.allDec Enum.someDec Levels.sameB Levels.jointB Levels.doneB
instance : Rig Flags where
  plus := by decide
  times := by decide
  asAdd := by decide
  asMul := by decide
  az := by decide
  mo := by decide
  mz := by decide
  dist := by decide

local instance : DecidableRel (Below (K:=Flags)) := by
  intro x y;unfold Below;infer_instance

theorem ordered : Ordered Flags := by unfold Ordered;decide
theorem top : Top Flags := by unfold Top;decide
theorem floor : Floor (0:Flags) :=
  ⟨fun _ _ => le0 _,fun a => .inl ((by decide : ∀ b : Flags, b*b=b) a)⟩

def sample := testPair 1 red blue
def value : Flags := score together done sample false
def survive (a : Flags) : Bool :=
  letI : DecidableRel (graph together sample a) := graphD _ _ _
  decide (false ∈ iterate together (graph together sample a) done 2)

theorem survive_iff (a : Flags) : survive a = true ↔ Live together (graph together sample a) done false := by
  letI : DecidableRel (graph together sample a) := graphD _ _ _
  rw [survive,decide_eq_true_eq]
  exact rounds_eq ..

theorem contrast :
    value = 1 ∧ Live together (graph together sample red) done false ∧
    Live together (graph together sample blue) done false ∧
    ¬Live together (graph together sample 1) done false := by
  have r : Below red value := contributed (by decide) (.inl (self _))
  have b : Below blue value := contributed (by decide) (.inr (self _))
  refine ⟨ordered _ _ ⟨1,top _⟩ (joinLe top r b),
    pair_live (by decide) (.inl (self _)),pair_live (by decide) (.inr (self _)),?_⟩
  rintro ⟨_,m,_,w⟩
  obtain ⟨_,_,_,_,e⟩ := (w _ m).1
  obtain ⟨x,_,h⟩ := e true trivial
  cases x
  · exact (show ¬ Below (1:Flags) red by decide) h
  · exact (show ¬ Below (1:Flags) blue by decide) h

end Foundations.Examples
