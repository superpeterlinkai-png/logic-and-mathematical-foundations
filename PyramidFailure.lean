import PyramidUniversal
import PyramidGraft
set_option autoImplicit false
namespace Foundations.PyramidCover
open Recall Recall.BForm BinaryTree FoundationsCheck Layers Classical ThreeProbe
open PyramidStore (U mem)

def Needs (D k : Nat) :=
  ∀ {K : Type} (r : Slice K) (o : K), Memory r → Degree D r →
    LogCheck.Universal k r o → ∀ n c, Bound r o n c → n+1≤c

variable {w k : Nat}


theorem comparison (w : Nat) (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Degree (w+1) r ∧ (∃ c, c<n+1 ∧ Bound r o n c) ∧
      (∀ v, ∃ z, vector P (U w) (origin w) v=vector P r o z) ∧
      (∀ z, ∃ v, ∀ a, dst (U w) v a 0 (origin w) ↔ dst r z a 0 o) := by
  obtain ⟨l,a⟩ := representatives P (U w) (origin w)
  obtain ⟨k,n,b,_,e,d,g,z⟩ := cut l (mem w) (origin w) (fun i => ⟨_,PyramidStore.limit w i⟩)
  obtain ⟨f,p⟩ := assign (mem w) g z
  obtain ⟨j,bw⟩ := pullback e d
  have m := graft_mem (mem w) (origin w) k n l.length
  have y := graft_degree (mem w) (D:=w+1) (PyramidStore.branches w) (origin w) k n l.length
  have h := graft_bound (mem w) e n l.length
  refine ⟨_,_,_,n,m,y,?_,?_,fun w => ⟨j w,bw w⟩⟩
  · exact ⟨_,d,h⟩
  · intro v
    obtain ⟨w,q,a⟩ := a v
    exact ⟨splice w f,q.trans (read_vector.mpr (fun x z => (keep_root p (a x z)).symm))⟩

theorem profile_gap (w : Nat) (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Degree (w+1) r ∧ (∃ c, c<n+1 ∧ Bound r o n c) ∧
      Realizes (U w) (origin w) P=Realizes r o P := by
  obtain ⟨K,r,o,n,m,y,d,f,b⟩ := comparison w P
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


theorem failure (d : Needs (w+1) k) (u : LogCheck.Universal k (U w) (origin w)) :
    ¬FiniteRecognition k := by
  rintro ⟨P,q⟩
  obtain ⟨K,r,o,n,m,b,⟨c,l,g⟩,f,_⟩ := comparison w P
  apply Nat.not_le_of_lt l
  apply d r o m b _ _ _ g
  apply (q _ _ m).mpr
  intro a e
  obtain ⟨v,z⟩ := (q _ _ (mem w)).mp u a e
  obtain ⟨v',e'⟩ := f v
  exact ⟨v',(read_vector.mp e' a e).mp z⟩

theorem no_adaptive (d : Needs (w+1) k) (u : LogCheck.Universal k (U w) (origin w))
    (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Degree (w+1) r →
      (LogCheck.Universal k r o ↔ Accepts plan (Realizes r o) [])) := by
  intro claim
  obtain ⟨L,t⟩ := finite_run ((claim _ _ (mem w) (PyramidStore.branches w)).mp u)
  obtain ⟨K,r,o,n,m,b,⟨c,l,e⟩,g⟩ := profile_gap w L.join
  have a := (claim r o m b).mpr (t (Realizes r o) (fun _ z => subvector g (fun _ p => stack_mem z p)))
  exact Nat.not_le_of_lt l (d r o m b a _ _ e)

end Foundations.PyramidCover
