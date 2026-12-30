import HigherInterval
import SevenLower
/-!
# Finite recognition in every interval above the power boundary

The three tests use independent valuations. Each test belongs to the
fragment being recognized and uses at most p+1 propositional letters.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h : H} {p j : Nat}

def tests (p j : Nat) :=
  [Power.check p,LogCheck.probe (j-1) (p+1),extraCheck p (j-2^p)]

theorem tests_cost (r : 2^p≤j) (q : j<2^(p+1)) :
    ∀ a ∈ tests p j, FibExt.Sat a ∧ (scopes a).length≤j+p+1 ∧ BitSyntax.extent a≤p+1 := by
  have b : j-2^p<2^p := by rw [Nat.pow_succ] at q;omega
  intro a e
  rcases List.mem_cons.mp e with f|e
  · subst a
    refine ⟨Power.possible p,?_,(Power.cost p).2.2.2⟩
    rw [(Power.cost p).1];omega
  rcases List.mem_cons.mp e with f|e
  · subst a
    obtain ⟨x,_,_,u⟩ := LogCheck.resources (j-1) (p+1)
    have y : 0<j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) r
    exact ⟨LogCheck.possible _ _,by omega,by omega⟩
  rcases List.mem_cons.mp e with f|e
  · subst a
    refine ⟨extra_sat _ _ b,?_,extra_extent _ _⟩
    rw [extra_cost];omega
  cases e

theorem interval_criterion (m : Memory s) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔
      Power.Anchored p s h ∧ NegativeBudget.Universal s h (j-1) ∧ Exits s h j := by
  have d : j-1<2^(p+1) := by omega
  constructor
  · intro u
    have e : Pass s h (tests p j) := by
      intro a p
      obtain ⟨x,y,_⟩ := tests_cost r q a p
      exact u _ y x
    refine ⟨(Power.anchored_iff m h l).mpr (e _ (.head _)),
      (LogCheck.iff_negative m h d).mpr (e _ (.tail _ (.head _))),?_⟩
    obtain ⟨_,a⟩ := e _ (.tail _ (.tail _ (.head _)))
    have b : j-2^p<2^p := by rw [Nat.pow_succ] at q;omega
    simpa only [Nat.add_sub_of_le r] using extra_exits m b a
  rintro ⟨a,b,c⟩
  exact interval_upper m l r ((Power.anchored_iff m h l).mp a) ((LogCheck.iff_negative m h d).mp b) c q

theorem interval_pass (m : Memory s) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔ Pass s h (tests p j) := by
  constructor
  · intro u a t
    obtain ⟨x,y,_⟩ := tests_cost r q a t
    exact u _ y x
  intro e
  obtain ⟨_,a⟩ := e _ (.tail _ (.tail _ (.head _)))
  have b : j-2^p<2^p := by rw [Nat.pow_succ] at q;omega
  exact interval_upper m l r (e _ (.head _)) (e _ (.tail _ (.head _)))
    (by simpa only [Nat.add_sub_of_le r] using extra_exits m b a) q

theorem finite_interval (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    ThreeProbe.FiniteRecognition (j+p+1) :=
  ⟨tests p j,fun _ _ m => interval_pass m l r q⟩

theorem finite_seven : ThreeProbe.FiniteRecognition 7 :=
  finite_interval (p:=2) (j:=4) (by decide) (by decide) (by decide)

theorem finite_eight : ThreeProbe.FiniteRecognition 8 :=
  finite_interval (p:=2) (j:=5) (by decide) (by decide) (by decide)

end Foundations.Higher
