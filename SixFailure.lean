import HigherFive
import SixCover
import SixSplice
import HigherUniversal
set_option autoImplicit false
namespace Foundations.SixProbe
open Recall Recall.BForm BinaryTree FoundationsCheck Layers Classical ThreeProbe
open QuadStore (Name U mem)

theorem comparison (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Higher.Quad r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      (∀ v, ∃ w, vector P U origin v=vector P r o w) ∧
      (∀ w, ∃ v, ∀ a, dst U v a 0 origin ↔ dst r w a 0 o) := by
  obtain ⟨l,a⟩ := representatives P U origin
  obtain ⟨k,n,b,_,e,d,g,z⟩ := cut l mem origin (fun i => ⟨_,QuadStore.limit i⟩)
  obtain ⟨f,p⟩ := assign mem g z
  obtain ⟨j,bw⟩ := pullback e d
  have m := graft_mem mem origin k n l.length
  have y := graft_quad mem QuadStore.quad origin k n l.length
  have h := graft_bound mem e n l.length
  refine ⟨_,_,_,n,m,y,?_,?_,fun w => ⟨j w,bw w⟩⟩
  · rintro ⟨v,u⟩
    exact Nat.not_le_of_lt d (necessary m y h u)
  · intro v
    obtain ⟨w,q,a⟩ := a v
    exact ⟨splice w f,q.trans (read_vector.mpr (fun x z => (keep_root p (a x z)).symm))⟩

theorem profile_gap (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Higher.Quad r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      Realizes U origin P=Realizes r o P := by
  obtain ⟨K,r,o,n,m,y,d,f,b⟩ := comparison P
  refine ⟨K,r,o,n,m,y,d,?_⟩
  funext q
  apply propext
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,e⟩ := f v
    exact ⟨w,e.symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,e⟩ := b w
    exact ⟨v,read_vector.mpr (fun a _ => e a)⟩

/-- The negative result allows arbitrary tests, arbitrary Boolean decisions
    about their outcomes and arbitrary shared-valuation sublists. -/
theorem indistinguishable (P : List BForm) :
    Universal U origin ∧ ∃ (K : Type) (r : Slice K) (o : K),
      Memory r ∧ Higher.Quad r ∧ ¬Universal r o ∧ Realizes U origin P=Realizes r o P := by
  obtain ⟨K,r,o,n,m,y,d,e⟩ := profile_gap P
  exact ⟨QuadStore.universal,K,r,o,m,y,
    fun t => d (t _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)),e⟩

theorem not_testable (P : List BForm) (decideFrame : (Vector P → Prop) → Prop) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r →
      (Universal r o ↔ decideFrame (Realizes r o P))) := by
  intro claim
  obtain ⟨a,K,r,o,m,y,d,q⟩ := indistinguishable P
  have yes := (claim U origin mem QuadStore.quad).mp a
  rw [q] at yes
  exact d ((claim r o m y).mpr yes)

theorem no_adaptive_between
    (F : {K : Type} → Slice K → K → Prop)
    (onU : F U origin)
    (needed : ∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r → F r o →
      ∀ n, ∃ v, dst r v (demand n) 0 o) (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r →
      (F r o ↔ Accepts plan (Realizes r o) [])) := by
  intro claim
  obtain ⟨L,d⟩ := finite_run ((claim U origin mem QuadStore.quad).mp onU)
  obtain ⟨K,r,o,n,m,b,e,g⟩ := profile_gap L.join
  have a := (claim r o m b).mpr (d (Realizes r o) (fun _ u => subvector g (fun _ p => stack_mem u p)))
  exact e (needed r o m b a n)

/-- Even accepting just the universal instances by some finite run per
    instance is impossible. No termination assumption is made on failures. -/
theorem no_adaptive (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r →
      (Universal r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_between (@Universal) QuadStore.universal
    (fun _ _ _ _ a n => a _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)) plan

theorem no_adaptive_fragment (F : BForm → Prop)
    (small : ∀ n, F (demand n)) (large : ∀ a, F a → (scopes a).length≤6)
    (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r →
      (Handles F r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_between (fun {_} r o => Handles F r o)
    (fun a b => QuadStore.universal a (large a b))
    (fun _ _ _ _ a n => a _ (small n) (demand_sat n)) plan


def ThreeLetters (a : BForm) :=
  (scopes a).length=6 ∧ Encoding.depth a=3 ∧ BitSyntax.extent a=3 ∧
  ThreeSingle.negCount true a=4

theorem exact_fragment (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Higher.Quad r →
      (Handles ThreeLetters r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_fragment ThreeLetters demand_shape (fun _ e => Nat.le_of_eq e.1) plan

theorem failure : ¬FiniteRecognition 6 :=
  no_finite_of mem QuadStore.quad QuadStore.universal (fun i => ⟨_,QuadStore.limit i⟩)

theorem through_six (k : Nat) (l : k≤6) :
    FiniteRecognition k ↔ k≠3 ∧ k≠6 := by
  by_cases e : k=6
  · subst k;exact ⟨fun a => False.elim (failure a),fun a => False.elim (a.2 rfl)⟩
  rw [Higher.through_five k (by omega)]
  exact ⟨fun a => ⟨a,e⟩,fun a => a.1⟩

end Foundations.SixProbe
