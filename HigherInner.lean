import HigherDouble
import StrictHierarchy
/-!
# Bounding only strictly inner positive occurrences

There is no restriction here on negative occurrences or on positive
occurrences outside all boxes. The exact ordinary budget coincides with
the first point after each exceptional budget, including p = 0.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity Blocks
variable {H : Type} {s : Slice H} {h : H} {p j k : Nat}

def InnerUniversal (p : Nat) (s : Slice H) (h : H) :=
  ∀ a, (inner false a).length≤p → FibExt.Sat a → ∃ v, dst s v a 0 h

theorem fan_inner (p : Nat) : (inner false (fanCheck p)).length≤p := by
  have x := count (fanCheck p) false
  have y := total (fanCheck p) true
  have z : 1≤(outer false (fanCheck p)).length := by
    simp [fanCheck,extraCheck,always,outer,chain];omega
  have g : negCount true (fanCheck p)=2^p := (extra_resources _ 0).2.1
  rw [Bool.not_true,fan_cost] at y
  omega

theorem check_inner (p : Nat) : (inner false (Power.check p)).length≤p := by
  have x := count (Power.check p) false
  have y := total (Power.check p) true
  have z : 1≤(outer false (Power.check p)).length := by simp [Power.check,outer]
  rw [Bool.not_true,pulse_count,(Power.cost p).1] at y
  omega

theorem inner_zero (m : Memory s) (h : H) :
    LogCheck.Universal 2 s h ↔ InnerUniversal 0 s h := by
  constructor
  · intro u a b
    exact (FibExt.universality m).mp u a (.inl (negative_inner a true (Nat.eq_zero_of_le_zero b)))
  intro u
  exact (FibExt.universal_iff m).mpr
    (u FibExt.formula (by decide) ⟨_,_,_,_,FibExt.repeated_mem,FibExt.repeated_model⟩)

theorem inner_iff (m : Memory s) (h : H) (p : Nat) :
    LogCheck.Universal (2^p+p+1) s h ↔ InnerUniversal p s h := by
  by_cases l : p=0
  · subst p;exact inner_zero m h
  have pos : 0<p := by omega
  have q : 2^p<2^(p+1) := by
    have u : 0<2^p := Nat.pow_pos (by decide)
    rw [Nat.pow_succ];omega
  constructor
  · intro e a b f
    obtain ⟨z,_,d⟩ := (interval_criterion m pos (Nat.le_refl _) q).mp e
    obtain ⟨_,g⟩ := (Power.anchored_iff m h pos).mp z
    obtain ⟨r⟩ := Power.resources m pos g
    exact many m r d (Nat.pow_le_pow_of_le_right (by decide) b) f
  intro u
  have a := u _ (check_inner p) (Power.possible _)
  obtain ⟨_,v⟩ := u _ (fan_inner p) (fan_sat _)
  exact (interval_criterion m pos (Nat.le_refl _) q).mpr
    ⟨(Power.anchored_iff m h pos).mpr a,pulse_gives_probe m a,fan_exits m v⟩

theorem inner_frontier (p k : Nat) :
    (∀ {A : Type} (r : Slice A) (x : A), Memory r →
      LogCheck.Universal k r x → InnerUniversal p r x) ↔ 2^p+p+1≤k := by
  constructor
  · intro q
    apply Nat.le_of_not_lt
    intro b
    obtain ⟨_,r,x,m,u,d⟩ := Spectrum.strict (2^p+p)
    exact d ((inner_iff m x p).mpr (q r x m (fun a l => u a (by omega))))
  intro e A r x m u
  exact (inner_iff m x p).mp (fun a l => u a (by omega))

theorem inner_ceiling (p k : Nat) :
    (∀ {A : Type} (r : Slice A) (x : A), Memory r →
      InnerUniversal p r x → LogCheck.Universal k r x) ↔ k≤2^p+p+1 := by
  constructor
  · intro q
    apply Nat.le_of_not_lt
    intro b
    obtain ⟨_,r,x,m,u,d⟩ := Spectrum.strict (2^p+p+1)
    exact d (fun a l => q r x m ((inner_iff m x p).mp u) a (by omega))
  intro e A r x m u a l
  exact (inner_iff m x p).mpr u a (by omega)

end Foundations.Higher
