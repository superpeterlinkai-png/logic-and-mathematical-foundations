import PowerGap
import PyramidFailure
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall ThreeProbe BinaryTree FoundationsCheck
variable {H : Type} {s : Slice H} {h : H} {p k : Nat}

/-- An infinite fibre is forced off the stem, even at the first departure. -/
theorem infinite (m : Memory s) (b : Binary s) (a : Power.Anchored 1 s h) :
    ∃ f : Nat → H, (∀ i, FibExt.Leaves s h (f i) 0) ∧
      (∀ i j t, s t (f i) (f j)) ∧ ∀ i j, f i=f j → i=j := by
  obtain ⟨v,l⟩ := (Power.anchored_iff m _ (by decide : 0<1)).mp a
  obtain ⟨r⟩ := Power.resources m (by decide : 0<1) l
  obtain ⟨z,e,d,q⟩ := r.base.choose h ((m.eqv _).refl _) 0
  have follows (x : H) (t : Nat) (g : s (t+1) z x)
      (u : ∀ n, t+1≤n → ¬Power.view v 1 0 (n+1) x) (n : Nat) : s n z x := by
    rcases Nat.le_total n (t+1) with w|w
    · exact past m _ _ _ _ w g
    induction w with
    | refl => exact g
    | @step n j ih =>
      obtain ⟨y,f,i,_⟩ := r.base.choose z e n
      have c := (m.eqv _).trans e (past m _ _ _ _ (Nat.zero_le _) f)
      rcases b n z x y ih f with k|k|k
      · exact k
      · exact False.elim (q n (Nat.lt_of_lt_of_le (Nat.succ_pos t) j) (r.base.same y c n _ ((m.eqv _).symm k) i))
      exact False.elim (u n j (r.base.same y c n _ ((m.eqv _).symm k) i))
  let pulse := fun i => r.base.fresh z e (i+1)
  let f := fun i => (pulse i).choose
  have good (i n : Nat) : s n z (f i) := follows _ _ (pulse i).choose_spec.1
    (fun j k => ((pulse i).choose_spec.2.2 j k).1) n
  have early (i j : Nat) (l : i<j) (g : f i=f j) : False := by
    have p : Power.view v 1 1 (j+1) (f j) := (pulse j).choose_spec.2.1
    rw [←g] at p
    exact ((pulse i).choose_spec.2.2 j l).2 p
  refine ⟨f,fun i => ⟨(m.eqv _).trans e (good i 0),fun u => ?_⟩,
    fun i j t => (m.eqv _).trans ((m.eqv _).symm (good i t)) (good j t),?_⟩
  · exact r.base.main 0 (r.base.same z e 0 h ((m.eqv _).trans (good i 1) ((m.eqv _).symm u)) d)
  intro i j g
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (early i j l g)
  · exact l
  exact False.elim (early j i l g.symm)

theorem one : ¬Power.Anchored 1 ThreeStore.U ThreeStore.base := by
  intro a
  obtain ⟨f,u,d,g⟩ := infinite ThreeStore.mem ThreeStore.binary a
  have no (k : Nat) (e : Bound ThreeStore.U ThreeStore.base 0 k) : False := by
    obtain ⟨c,b⟩ := e
    exact Nat.not_succ_le_self k (LinearSplit.limit_of_injection
      (fun i : Fin (k+1) => c (f i.val))
      (fun i j l => Fin.ext (g _ _ (b _ _ (u _) (u _) (d _ _) l))))
  exact no _ (ThreeStore.limit 0)

def edge (p : Nat) := 2^p+p

theorem power_frontier (l : 0<p) (k : Nat) :
    (∀ {H : Type} (s : Slice H) (h : H), Memory s →
      LogCheck.Universal k s h → Power.Anchored p s h) ↔ edge p+1 ≤ k := by
  constructor
  · intro b
    by_cases e : edge p+1≤k
    · exact e
    unfold edge at e
    by_cases g : p=1
    · subst p
      exact False.elim (one (b _ _ ThreeStore.mem fun f u =>
        ThreeStore.universal f (Nat.le_trans u (by omega))))
    exact False.elim (lacks p (by omega) (b _ _ (mem (2^p)) fun f u =>
      supports (p:=p) (by omega) f (Nat.le_trans u (by omega))))
  exact fun e _ _ _ m a => Power.upper m l fun f u => a f (Nat.le_trans u e)

end Foundations.Spectrum
