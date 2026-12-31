import SixGraft
import SixModel
import ThreeProbe
import ThreeThreshold
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.SixProbe
open Recall Recall.BForm FoundationsCheck Layers ThreeProbe
open Higher (Quad)
variable {H : Type} {s : Slice H} {h : H} {P : List BForm}

/-- One-way transfer of any finite inventory, with no restriction on the
    complexity of an observed formula or on dependencies among its letters. -/
theorem splice_failure (m : Memory s) (z : Quad s) (b : ∀ k, ∃ u, Bound s h k u)
    (l : Tests H) :
    ∃ (K : Type) (r : Slice K) (o : K) (p : Val H → Val K) (n : Nat),
      Memory r ∧ Quad r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      ∀ v a, Knows l v a → (dst r (p v) a 0 o ↔ dst s v a 0 h) := by
  obtain ⟨k,n,u,_,e,g,q,d⟩ := cut l m h b
  obtain ⟨f,w⟩ := assign m q d
  let y := graft_mem m h k n l.length
  let x := graft_quad m z h k n l.length
  exact ⟨_,_,_,fun v => splice v f,n,y,x,
    fun ⟨_,a⟩ => Nat.not_le_of_lt g (necessary y x (graft_bound m e n l.length) a),
    fun _ _ a => keep_root w a⟩

theorem forward (m : Memory s) (z : Quad s) (b : ∀ k, ∃ u, Bound s h k u)
    (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Quad r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      ∀ q, Realizes s h P q → Realizes r o P q := by
  obtain ⟨l,a⟩ := representatives P s h
  obtain ⟨K,r,o,p,n,d,g,w,y⟩ := splice_failure m z b l
  refine ⟨K,r,o,n,d,g,w,?_⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨v',e,t⟩ := a v
  exact ⟨p v',(read_vector.mpr (fun f z => y _ f (t f z))).trans e.symm⟩

theorem checked (m : Memory s) (z : Quad s) (b : ∀ k, ∃ u, Bound s h k u)
    (e : Pass s h P) :
    ∃ (K : Type) (r : Slice K) (o : K), Memory r ∧ Quad r ∧ ¬Universal r o ∧ Pass r o P := by
  obtain ⟨K,r,o,n,d,g,w,y⟩ := forward m z b P
  refine ⟨K,r,o,d,g,fun u => w (u _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)),?_⟩
  intro a l
  obtain ⟨v,t⟩ := e a l
  obtain ⟨p,q⟩ := y _ ⟨v,rfl⟩
  exact ⟨p,(read_vector.mp q a l).mpr t⟩

theorem no_finite_of (m : Memory s) (z : Quad s) (u : Universal s h)
    (b : ∀ k, ∃ n, Bound s h k n) : ¬FiniteRecognition 6 := by
  rintro ⟨P,e⟩
  obtain ⟨_,r,o,d,_,bad,p⟩ := checked m z b ((e _ _ m).mp u)
  exact bad ((e r o d).mpr p)

end Foundations.SixProbe
