import HigherFive
import HigherCriterion
/-!
# Combining finite test lists with disjoint alphabets

Each member of a test list has its own existential valuation. A shift
by the preceding alphabet size realizes their conjunction with one
valuation. This preserves maximum modal depth and adds occurrence counts.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck Blocks
variable {H : Type} {s : Slice H} {h : H} {v w : Val H} {a b : BForm} {p j : Nat}

theorem agree (s : Slice H) (a : BForm) (n : Nat) (x : H)
    (e : ∀ i, i<BitSyntax.extent a → v i=w i) :
    dst s v a n x ↔ dst s w a n x := by
  unfold BitSyntax.extent at e
  induction a generalizing n x with
  | atom i =>
    have p := e i (Nat.lt_succ_self i)
    simp only [dst,p]
  | neg f ih => exact not_congr (ih n x e)
  | next f ih => exact ih _ x e
  | conj f g ih jh =>
    exact and_congr (ih n x fun i l => e _ (Nat.lt_of_lt_of_le l (Nat.le_max_left _ _)))
      (jh n x fun i l => e _ (Nat.lt_of_lt_of_le l (Nat.le_max_right _ _)))
  | box f ih =>
    exact ⟨fun p y d => (ih n y e).mp (p y d),fun p y d => (ih n y e).mpr (p y d)⟩
  | untilF f g ih jh =>
    have f' := fun i => ih i x (fun j l => e _ (Nat.lt_of_lt_of_le l (Nat.le_max_left _ _)))
    have g' := fun i => jh i x (fun j l => e _ (Nat.lt_of_lt_of_le l (Nat.le_max_right _ _)))
    simp only [dst,f',g']

theorem move_cost (k : Nat) (a : BForm) :
    (scopes (move k a)).length=(scopes a).length ∧ Encoding.depth (move k a)=Encoding.depth a ∧
    BitSyntax.extent (move k a)=BitSyntax.extent a+k := by
  unfold BitSyntax.extent
  induction a <;>
    simp_all [move,scopes,Encoding.depth,Encoding.embed,Definitions.limit] <;> omega

def disjoint (a b : BForm) := conj a (move (BitSyntax.extent a) b)

theorem disjoint_cost (a b : BForm) :
    (scopes (disjoint a b)).length=(scopes a).length+(scopes b).length ∧
    Encoding.depth (disjoint a b)=max (Encoding.depth a) (Encoding.depth b) ∧
    BitSyntax.extent (disjoint a b)=BitSyntax.extent a+BitSyntax.extent b := by
  have d := move_cost (BitSyntax.extent a) b
  unfold BitSyntax.extent at *
  simp [disjoint,BitSyntax.extent,scopes,Encoding.depth,Encoding.embed,Definitions.limit,d.1,d.2.1,d.2.2]
  omega

theorem disjoint_truth (s : Slice H) (h : H) (a b : BForm) :
    (∃ v, dst s v (disjoint a b) 0 h) ↔ (∃ v, dst s v a 0 h) ∧ ∃ v, dst s v b 0 h := by
  constructor
  · rintro ⟨v,f,g⟩
    exact ⟨⟨v,f⟩,⟨_,(move_truth ..).mp g⟩⟩
  rintro ⟨⟨v,f⟩,⟨w,g⟩⟩
  let k := BitSyntax.extent a
  let j : Val H := fun i => if i<k then v i else w (i-k)
  refine ⟨j,(agree (v:=j) (w:=v) s a 0 h (fun _ e => if_pos e)).mpr f,(move_truth ..).mpr ?_⟩
  have e : (fun i => j (i+k))=w := by funext i;simp [j,show ¬i+k<k by omega]
  rw [e];exact g

def together : List BForm → BForm
  | [] => truth
  | a::l => disjoint a (together l)

theorem together_iff (s : Slice H) (h : H) (l : List BForm) :
    Pass s h l ↔ ∃ v, dst s v (together l) 0 h := by
  induction l with
  | nil =>
    exact ⟨fun _ => ⟨fun _ _ _ => False,fun c => c.2 c.1⟩,fun _ _ e => by cases e⟩
  | cons a l ih =>
    rw [together,disjoint_truth,←ih]
    refine ⟨fun p => ⟨p _ (.head _),fun _ d => p _ (.tail _ d)⟩,?_⟩
    rintro ⟨f,g⟩ b d
    rcases List.mem_cons.mp d with rfl|q
    · exact f
    exact g _ q

theorem single_iff (k : Nat) : ThreeProbe.FiniteRecognition k ↔
    ∃ a, ∀ {A : Type} (r : Slice A) (x : A), Memory r →
      (LogCheck.Universal k r x ↔ ∃ v, dst r v a 0 x) := by
  constructor
  · rintro ⟨l,g⟩
    exact ⟨together l,fun r x m => (g r x m).trans (together_iff r x l)⟩
  rintro ⟨f,g⟩
  refine ⟨[f],fun r x m => ?_⟩
  refine (g r x m).trans ⟨?_,fun p => p _ (.head _)⟩
  intro e a d
  rcases List.mem_cons.mp d with rfl|q
  · exact e
  cases q

end Foundations.Higher
