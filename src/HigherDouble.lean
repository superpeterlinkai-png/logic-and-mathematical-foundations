import HigherCombine
/-!
# Two tests in the recognized fragment

At the first point of an interval the positive test already carries the
negative probe with one fewer request. Beyond that point the negative
class includes the positive test. Only the stronger of the two is needed.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity Blocks
variable {H : Type} {s : Slice H} {h : H} {p j : Nat}

theorem pulse_count (p : Nat) : negCount true (Power.check p)=2^p := by
  have d := total (Power.check p) true
  rw [Bool.not_true,(Power.cost p).1] at d
  have a : negCount false (Power.check p)=p+1 := by
    change negCount false (always (Power.tailMark p)) + (negCount false (Power.core p)+1)=p+1
    rw [← Nat.add_assoc,(Power.cost p).2.1]
  omega

theorem pulse_gives_probe (m : Memory s) (e : ∃ v, dst s v (Power.check p) 0 h) :
    NegativeBudget.Universal s h (2^p-1) := by
  have pos : 0<2^p := Nat.pow_pos (by decide)
  apply (LogCheck.iff_negative m h (show 2^p-1<2^p by omega)).mpr
  obtain ⟨v,f⟩ := e
  refine ⟨v,(glob ..).mpr fun t d => ((glob ..).mp f.1 t d).1,fun x a => ?_⟩
  exact ⟨(f.2 x a).1,(glob ..).mpr fun t d => ((glob ..).mp (f.2 x a).2 t d).1⟩

def localTest (p j : Nat) :=
  if j=2^p then Power.check p else LogCheck.probe (j-1) (p+1)

theorem local_cost (r : 2^p≤j) :
    FibExt.Sat (localTest p j) ∧ (scopes (localTest p j)).length=j+p+1 ∧
      Encoding.depth (localTest p j)≤2 ∧ BitSyntax.extent (localTest p j)≤p+1 := by
  unfold localTest
  split
  · subst j
    exact ⟨Power.possible _,(Power.cost _).1,(Power.cost _).2.2⟩
  have u : 0<j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) r
  obtain ⟨a,_,b,c⟩ := LogCheck.resources (j-1) (p+1)
  exact ⟨LogCheck.possible _ _,by omega,b,by omega⟩

theorem local_iff (m : Memory s) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    (∃ v, dst s v (localTest p j) 0 h) ↔
      Power.Anchored p s h ∧ NegativeBudget.Universal s h (j-1) := by
  rw [Power.anchored_iff m h l]
  unfold localTest
  split
  · subst j
    exact ⟨fun e => ⟨e,pulse_gives_probe m e⟩,And.left⟩
  rw [← LogCheck.iff_negative m h (show j-1<2^(p+1) by omega)]
  exact ⟨fun e => ⟨e _ (by rw [pulse_count];omega) (Power.possible _),e⟩,And.right⟩

def twoTests (p j : Nat) := [localTest p j,extraCheck p (j-2^p)]

theorem two_cost (r : 2^p≤j) (q : j<2^(p+1)) :
    ∀ a ∈ twoTests p j, FibExt.Sat a ∧ (scopes a).length=j+p+1 ∧ BitSyntax.extent a≤p+1 := by
  intro a e
  rcases List.mem_cons.mp e with v|e
  · subst a
    obtain ⟨x,y,_,z⟩ := local_cost r
    exact ⟨x,y,z⟩
  rcases List.mem_cons.mp e with v|e
  · subst a
    have b : j-2^p<2^p := by rw [Nat.pow_succ] at q;omega
    exact ⟨extra_sat _ _ b,by rw [extra_cost,Nat.add_sub_of_le r],extra_extent _ _⟩
  cases e

theorem two_pass (m : Memory s) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔ Pass s h (twoTests p j) := by
  constructor
  · intro u a t
    obtain ⟨x,y,_⟩ := two_cost r q a t
    exact u _ (Nat.le_of_eq y) x
  intro e
  obtain ⟨x,y⟩ := (local_iff m l r q).mp (e _ (.head _))
  obtain ⟨_,a⟩ := e _ (.tail _ (.head _))
  have b : j-2^p<2^p := by rw [Nat.pow_succ] at q;omega
  exact (interval_criterion m l r q).mpr
    ⟨x,y,by simpa only [Nat.add_sub_of_le r] using extra_exits m b a⟩

def intervalTest (p j : Nat) := disjoint (localTest p j) (extraCheck p (j-2^p))

theorem interval_cost (r : 2^p≤j) :
    (scopes (intervalTest p j)).length=2*(j+p+1) ∧ BitSyntax.extent (intervalTest p j)≤2*(p+1) := by
  obtain ⟨_,a,_,b⟩ := local_cost r
  have e := extra_extent p (j-2^p)
  unfold intervalTest
  rw [(disjoint_cost ..).1,(disjoint_cost ..).2.2,extra_cost,Nat.add_sub_of_le r]
  omega

theorem interval_single (m : Memory s) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔ ∃ v, dst s v (intervalTest p j) 0 h := by
  rw [two_pass m l r q,intervalTest,disjoint_truth]
  refine ⟨fun t => ⟨t _ (.head _),t _ (.tail _ (.head _))⟩,?_⟩
  rintro ⟨x,y⟩ a t
  rcases List.mem_cons.mp t with e|t
  · subst a;exact x
  rcases List.mem_cons.mp t with e|t
  · subst a;exact y
  cases t

end Foundations.Higher
