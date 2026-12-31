import HigherAssembly
/-!
# Sufficient conditions throughout a finite-recognition interval

For positive p and D = 2^p, the budget j+p+1 permits all j-1 negative
requests when D ≤ j < 2D. The boundary case of j negative occurrences
and p+1 positives uses the additional exit and the trimmed positive list.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h : H} {v : Val H} {w : Val Tree}
  {P N B R S : List BForm} {n t k p j : Nat} {a f : BForm}

theorem trim_budget (q : (demand false a).length≤p+1) (l : f ∈ demand true a) (e : Leaf f) :
    ∃ P N, (P.length≤p ∨ N.length≤1) ∧ Covers P N false f ∧
      (∀ g ∈ demand false a, Covers P N true g) := by
  obtain ⟨x,y,_,_,u,_⟩ := inherit a true
  let P := trim true a
  have f' (N : List BForm) : Covers P N false f := by
    refine ⟨y _ l e,?_⟩
    rw [show demand false f=[] from e]
    exact fun _ h => by cases h
  by_cases b : P.length≤p
  · let N := ((demand false a).map (demand true)).join
    refine ⟨P,N,.inl b,f' N,fun g h => ⟨x _ h,?_⟩⟩
    exact fun _ t => FoundationsCheck.stack_mem (List.mem_map_of_mem _ h) t
  refine ⟨P,[],.inr (Nat.zero_le _),f' [],fun g h => ⟨x _ h,?_⟩⟩
  have d : (demand false a).length ≤ (trim true a).length := by
    change ¬(trim true a).length≤p at b
    omega
  rw [u d g h]
  exact fun _ j => j

theorem additional (m : Memory s) (z : Power.Rich s h v (2^p))
    (neg : NegativeBudget.Universal s h k) (u : Exits s h (k+1))
    (q : (demand false a).length≤p+1) (b : (demand true a).length=k+1)
    (i : (inner true a).length≤k) (e : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨_,code⟩ := (NegativeBudget.criterion m _ _).mp neg
  obtain ⟨w,o⟩ := FoundationsCheck.universal _ e
  obtain ⟨f,l,y⟩ := terminal a true (fun h => by rw [h] at b;cases b)
  obtain ⟨R,S,d,r,g⟩ := trim_budget q l y
  have fill : Fill s h w R S := by
    rcases d with d|d
    · exact many_fill m z (Nat.pow_le_pow_of_le_right (by decide) d) w S
    exact one_negative m z.base d w R
  obtain ⟨D⟩ := layout m u (enough_marked m code w (inner false a) i) fill
  obtain ⟨_,_,e'⟩ := join_many m D l (Nat.le_of_eq b) (partition _ _).2
  exact selective_transfer m e' r g o

theorem sufficient (m : Memory s) (z : Power.Rich s h v (2^p))
    (neg : NegativeBudget.Universal s h (j-1)) (u : Exits s h j) (l : 2^p≤j) :
    LogCheck.Universal (j+p+1) s h := by
  intro a b e
  by_cases n : negCount true a≤j-1
  · exact neg _ n e
  by_cases q : (inner false a).length≤p
  · exact many m z (shrink u l) (Nat.pow_le_pow_of_le_right (by decide) q) e
  have t := total a true
  have x := count a true
  have y := count a false
  have d := has_outer a true
  have a' := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) l
  simp only [Bool.not_true] at t d
  exact additional m z neg (by rw [Nat.sub_add_cancel a'];exact u)
    (by rw [ThreeSingle.length];omega) (by rw [ThreeSingle.length];omega) (by omega) e

theorem interval_upper (m : Memory s) (l : 0<p) (r : 2^p≤j)
    (a : ∃ v, dst s v (Power.check p) 0 h)
    (b : ∃ v, dst s v (LogCheck.probe (j-1) (p+1)) 0 h) (u : Exits s h j)
    (q : j<2^(p+1)) : LogCheck.Universal (j+p+1) s h := by
  obtain ⟨_,e⟩ := a
  obtain ⟨z⟩ := Power.resources m l e
  exact sufficient m z ((LogCheck.iff_negative m _ (show j-1<2^(p+1) by omega)).mpr b) u r

end Foundations.Higher
