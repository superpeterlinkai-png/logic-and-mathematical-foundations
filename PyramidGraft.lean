import PyramidCover
import ThreeProbe
import ThreeProbeSplice
set_option autoImplicit false

/-!
# Transplanting every departing child at the cut

For a point outside the distinguished class at the cut, nothing changes.
Inside that class the donor's own code for the distinguished continuation
is used on every retained history. Every transplanted history inherits its
donor code. Thus the total number of children is still at most D.
-/
namespace Foundations.PyramidCover
open Recall ThreeProbe FoundationsCheck
def Degree (D : Nat) {A : Type} (r : Slice A) :=
  ∀ t x, ∃ c : A → Fin D, ∀ y z, r t x y → r t x z → c y=c z → r (t+1) y z
variable {D : Nat}
variable {H : Type} {s : Slice H} {h : H} {t k n c : Nat}

def entry : Graft s h k n c → H
  | .inl _ => h
  | .inr y => y.1.val

theorem from_donor (m : Memory s) (x : Graft s h k n c) : s k h (entry x) := by
  cases x with
  | inl _ => exact (m.eqv k).refl _
  | inr y => exact y.1.property.1

theorem at_cut (m : Memory s) (x y : Graft s h k n c)
    (p : s n h (ThreeProbe.stem x)) (q : s n h (ThreeProbe.stem y))
    (e : s (k+1) (entry x) (entry y)) : graft s h k n c (n+1) x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact (outside ..).mpr (stay m x y p q)
    | inr y => exact False.elim (y.1.property.2 e)
  | inr x =>
    cases y with
    | inl y => exact False.elim (x.1.property.2 ((m.eqv _).symm e))
    | inr y =>
      apply (inside (Nat.lt_succ_self _) ..).mpr
      rwa [show n+1-n=1 by omega]

theorem past_cut (y z : Graft s h k n c) (d : n<t) (p : graft s h k n c t y z)
    (e : s (donorTime y t+1) (source y) (source z)) : graft s h k n c (t+1) y z := by
  have w := (late d ..).mp p
  apply (late (Nat.lt_succ_of_lt d) ..).mpr
  cases y <;> cases z <;> simp only [later,donorTime,source] at e w ⊢
  all_goals solve
    | exact e
    | contradiction
    | rwa [show k+(t.succ-n)=k+(t-n)+1 by omega]

theorem graft_degree (m : Memory s) (q : Degree D s) (h : H) (k n c : Nat) :
    Degree D (graft s h k n c) := by
  intro t x
  rcases Nat.lt_trichotomy t n with l|l|l
  · obtain ⟨f,u⟩ := q t (ThreeProbe.stem x)
    exact ⟨fun z => f (ThreeProbe.stem z),fun _ _ v w e =>
      (early l ..).mpr (u _ _ ((early (Nat.le_of_lt l) ..).mp v)
        ((early (Nat.le_of_lt l) ..).mp w) e)⟩
  · subst t
    by_cases b : s n h (ThreeProbe.stem x)
    · obtain ⟨f,u⟩ := q k h
      exact ⟨fun z => f (entry z),fun y z v w e =>
        at_cut m y z ((m.eqv _).trans b ((early (Nat.le_refl _) ..).mp v))
          ((m.eqv _).trans b ((early (Nat.le_refl _) ..).mp w))
          (u _ _ (from_donor m y) (from_donor m z) e)⟩
    obtain ⟨f,u⟩ := q n (ThreeProbe.stem x)
    refine ⟨fun z => f (ThreeProbe.stem z),fun y z v w e => ?_⟩
    have a := (early (Nat.le_refl _) ..).mp v
    have r := (early (Nat.le_refl _) ..).mp w
    have g := u _ _ a r e
    cases y with
    | inr y => exact False.elim (b ((m.eqv _).symm a))
    | inl y =>
      cases z with
      | inr z => exact False.elim (b ((m.eqv _).symm r))
      | inl z => exact (outside ..).mpr g
  obtain ⟨f,u⟩ := q (donorTime x t) (source x)
  refine ⟨fun z => f (source z),fun y z v w e => ?_⟩
  have g := (graft_mem m h k n c).eqv t
  apply past_cut y z l (g.trans (g.symm v) w)
  rw [←(forth l v).1]
  exact u _ _ (forth l v).2 (forth l w).2 e

end Foundations.PyramidCover
