import PowerTest
import HigherStore
/-!
# Fibres at the exact branching limit

If a history has at most d immediate successors from some time on,
a d-colour supply forces infinitely many distinct names on that very
ray. Only the classes along the chosen history need this restriction.
-/
set_option autoImplicit false
namespace Foundations.Power
open Recall Classical
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {t p d n k : Nat}

def Successors (s : Slice H) (x : H) (t d : Nat) :=
  ∃ f : Fin d → H, (∀ i, s t x (f i)) ∧ ∀ i j, s (t+1) (f i) (f j) → i=j

def InfiniteFibre (s : Slice H) (x : H) :=
  ∃ f : Nat → H, (∀ i t, s t x (f i)) ∧ ∀ i j, f i=f j → i=j

theorem split_unmarked (m : Memory s) (r : Rich s h v d) (u : s 0 h x)
    (e : s t x y) (a : ¬v 0 (t+1) x) (b : ¬v 0 (t+1) y)
    (z : ¬s (t+1) x y) : Successors s x t (d+1) := by
  let label := fun w =>
    if v 0 (t+1) w then r.code t w else if s (t+1) x w then 0 else d
  have same (w q : H) (f : s t x w) (g : s t x q) (c : s (t+1) w q) :
      label w=label q := by
    have l := FibSplit.root m u f
    have k := FibSplit.root m u g
    have mark : v 0 (t+1) w ↔ v 0 (t+1) q :=
      ⟨r.base.same _ l _ _ c, r.base.same _ k _ _ ((m.eqv _).symm c)⟩
    have side : s (t+1) x w ↔ s (t+1) x q :=
      ⟨fun a => (m.eqv _).trans a c,fun a => (m.eqv _).trans a ((m.eqv _).symm c)⟩
    simp only [label,mark,side,r.agree t w l _ c]
  have pick (i : Fin (d+1)) : ∃ w, s t x w ∧ label w=i.val := by
    by_cases lo : i.val=0
    · exact ⟨x,(m.eqv _).refl _,by simp [label,a,lo,(m.eqv (t+1)).refl x]⟩
    by_cases hi : i.val=d
    · exact ⟨y,e,by simp [label,b,z,hi]⟩
    obtain ⟨w,g,c,l⟩ := r.send t x u i.val (by omega) (by omega)
    exact ⟨w,g,by simp [label,c,l]⟩
  refine ⟨fun i => (pick i).choose,fun i => (pick i).choose_spec.1,?_⟩
  intro i j c
  have l := (pick i).choose_spec
  have k := (pick j).choose_spec
  exact Fin.ext (l.2.symm.trans ((same _ _ l.1 k.1 c).trans k.2))

theorem infinite_fibre (m : Memory s) (r : Rich s h v d) (u : s 0 h x)
    (cap : ∀ t, n≤t → ¬Successors s x t (d+1)) : InfiniteFibre s x := by
  obtain ⟨k,w⟩ := r.base.stop x u
  let start := n+k
  let take := fun i => r.base.fresh x u (start+i)
  let f := fun i => (take i).choose
  have on_ray (i t : Nat) : s t x (f i) := by
    have e := (take i).choose_spec
    rcases Nat.le_total t (start+i) with l|l
    · exact past m _ _ _ _ l e.1
    induction l with
    | refl => exact e.1
    | @step j a ih =>
      apply Classical.byContradiction
      intro z
      exact cap j (by dsimp [start] at a;omega)
        (split_unmarked m r u ih (w j (by dsimp [start] at a;omega)) (e.2.2 j a).1 z)
  have early (i j : Nat) (l : i<j) (g : f i=f j) : False := by
    have a : v 1 (start+j) (f j) := (take j).choose_spec.2.1
    rw [←g,show start+j=(start+j-1)+1 by omega] at a
    exact ((take i).choose_spec.2.2 (start+j-1) (by omega)).2 a
  refine ⟨f,on_ray,?_⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (early _ _ a e)
  · exact a
  exact False.elim (early _ _ a e.symm)

theorem late_successors (m : Memory s) (r : Rich s h v d) (u : s 0 h x)
    (b : ¬InfiniteFibre s x) (n : Nat) : ∃ t, n≤t ∧ Successors s x t (d+1) :=
  Classical.byContradiction fun z => b
    (infinite_fibre (n:=n) m r u fun t a c => z ⟨t,a,c⟩)

theorem at_capacity (m : Memory s) (r : Rich s h v d) (u : s 0 h x)
    (cap : ∀ t, n≤t → ∃ c : H → Fin d, ∀ y z, s t x y → s t x z →
      c y=c z → s (t+1) y z) : InfiniteFibre s x := by
  apply infinite_fibre (n:=n) m r u
  rintro t l ⟨f,b,i⟩
  obtain ⟨c,q⟩ := cap t l
  exact Nat.not_succ_le_self d (LinearSplit.limit_of_injection (fun j => c (f j))
    fun j k e => i _ _ (q _ _ (b j) (b k) e))

theorem anchored_fibre (m : Memory s) (l : 0<p) (e : Anchored p s h) (u : s 0 h x)
    (cap : ∀ t, n≤t → ∃ c : H → Fin (2^p), ∀ y z, s t x y → s t x z →
      c y=c z → s (t+1) y z) : InfiniteFibre s x := by
  obtain ⟨_,a⟩ := (anchored_iff m _ l).mp e
  obtain ⟨r⟩ := resources m l a
  exact at_capacity m r u cap

theorem excludes_bound (m : Memory s) (a : FibExt.Leaves s h x n) (b : InfiniteFibre s x) :
    ¬ThreeProbe.Bound s h n k := by
  obtain ⟨f,u,i⟩ := b
  have g (j : Nat) := FibExt.shares m a (Nat.lt_succ_self n) (u j (n+1))
  rintro ⟨c,q⟩
  apply Nat.not_succ_le_self k
  apply LinearSplit.limit_of_injection (fun j : Fin (k+1) => c (f j.val))
  intro j r z
  exact Fin.ext (i _ _ (q _ _ (g _) (g _) (fun t =>
    (m.eqv _).trans ((m.eqv _).symm (u j.val t)) (u r.val t)) z))

theorem unbounded (m : Memory s) (r : Rich s h v d)
    (cap : ∀ t x, ∃ c : H → Fin d, ∀ y z, s t x y → s t x z →
      c y=c z → s (t+1) y z) (n k : Nat) : ¬ThreeProbe.Bound s h n k := by
  obtain ⟨x,a,b,_⟩ := r.base.choose h ((m.eqv _).refl _) n
  have u := past m _ _ _ _ (Nat.zero_le _) a
  have g : FibExt.Leaves s h x n :=
    ⟨a,fun w => r.base.main n (r.base.same _ u n _ ((m.eqv _).symm w) b)⟩
  exact excludes_bound m g (at_capacity (n:=0) m r u fun t _ => cap t x)

theorem quad_fails : ¬Anchored 2 QuadStore.U QuadStore.base := by
  intro e
  obtain ⟨_,a⟩ := (anchored_iff QuadStore.mem _ (by decide : 0<2)).mp e
  obtain ⟨r⟩ := resources QuadStore.mem (by decide : 0<2) a
  exact unbounded QuadStore.mem r QuadStore.quad 0 _ (QuadStore.limit 0)

end Foundations.Power
