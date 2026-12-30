import AlternationProgram
import ThreeResult
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Alternation
open Tableau TurnOrder.Challenge Encoding Recall Recall.BForm BinaryTree

theorem cap_poly : IsPoly Three.cap :=
  .add (.const 2) (.mul (.const 13) (.add (.mul (.const 13) IsPoly.input_bound) (.const 400)))

/-- The clauses all concern one output, including the particular syntactic
    fragment, the actual bit-stream decoder, and the sign of the answer. -/
structure ReductionAt (yes : Bool) (f g : BForm) (s : List Bool) (bound : Nat) : Prop where
  full : f = box (conj Three.uniform g)
  letters : BitSyntax.extent f = 1 ∧ BitSyntax.extent g = 1
  scopesFull : (scopes f).length = 3 ∧ depth f = 2
  scopesBody : scopes (conj Three.uniform g) = [Three.p,Blocks.adv 12 Three.p]
  scopesTree : scopes g = [Blocks.adv 12 Three.p] ∧ depth g = 1
  systems : ∀ {I : Type} [DecidableEq I] [Enum I], I → (Tableau.Sat (embed I f) ↔ yes=true)
  tree : BinaryTree.Sat g ↔ yes=true
  packet : s = BitSyntax.packet (embed (Fin 1) f)
  answer : (Pipeline.decideBits s).1 = yes
  length : s.length ≤ bound
  count : (Pipeline.decideBits s).2 ≤ TotalCost.tower (6*bound+8)

theorem invert {a : Bool} {P : Prop} (e : a=false ↔ ¬P) : P ↔ a=true := by
  have h := not_congr e
  rw [Classical.not_not] at h
  exact h.symm.trans (by cases a <;> decide)

theorem from_input {k r : Nat} (D : Input k 1 r) (a : Bool) (n : Nat)
    (correct : D.Wins ↔ a=false) (size : D.length ≤ n) :
    ReductionAt a (Three.full D.output) (Three.path D.output) (Three.bits D) (Three.cap n) := by
  obtain ⟨body,full,tree,d1,d2,l1,l2⟩ := Three.shape_bound D.output
  have bound := Three.bit_bound D size
  refine ⟨rfl,⟨l1,l2⟩,⟨full,d1⟩,body,⟨tree,d2⟩,?_,?_,rfl,?_,bound,?_⟩
  · intro I _ _ i
    exact invert (correct.symm.trans (Three.reduction D i).1)
  · exact invert (correct.symm.trans (Three.reduction D (0 : Fin 1)).2)
  · have h := (Three.parsed D).trans correct
    generalize (Pipeline.decideBits (Three.bits D)).1 = b at h ⊢
    cases b <;> cases a <;> simp_all
  · exact Nat.le_trans (Pipeline.specification _).2 (TotalCost.mono (by omega))

variable {Q Γ : Type} {p : Nat → Nat} {L : Language}
namespace Program
variable (M : Program Q Γ) [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]

def arenaFor (p : Nat → Nat) (x : List Bool) :=
  M.instanceFor false x (radius p x.length)

def formula (p : Nat → Nat) (x : List Bool) := Three.full (M.arenaFor p x).output

def pathFormula (p : Nat → Nat) (x : List Bool) := Three.path (M.arenaFor p x).output

def reduce (p : Nat → Nat) (x : List Bool) := Three.bits (M.arenaFor p x)

def budget (p : Nat → Nat) (n : Nat) := Three.cap ((M.scanner false).bound (n+1) (radius p n))

theorem polynomial (hp : IsPoly p) : IsPoly (M.budget p) :=
  cap_poly.comp (IsPoly.tape_bound _ (.add .id (.const 1)) (radius_poly hp))

theorem reduction (h : Decides M p L) (x : List Bool) :
    ReductionAt (L x) (M.formula p x) (M.pathFormula p x) (M.reduce p x) (M.budget p x.length) :=
  from_input _ _ _ (M.rows_iff h false x) (M.instance_size false x _)

end Program

theorem lower (h : DoubleTime L) :
    ∃ (F G : List Bool → BForm) (encode : List Bool → List Bool) (q : Nat → Nat),
      IsPoly q ∧ ∀ x, ReductionAt (L x) (F x) (G x) (encode x) (q x.length) := by
  obtain ⟨Q,Γ,eq,eg,dq,dg,M,p,hp,g⟩ := h
  exact ⟨M.formula p,M.pathFormula p,M.reduce p,M.budget p,M.polynomial hp,M.reduction g⟩

end Foundations.Alternation
