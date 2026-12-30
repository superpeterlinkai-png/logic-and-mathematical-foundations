import HigherBranches
/-!
# Two exits at each date

At date t each of two classes leaving the stem receives one reply to a
negative scope at the stem. From t+1 on, its internal replies are supplied
by a local construction. No global choice of the truth values is required.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
open FibExt (Leaves date date_of date_self shares left)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N A B : List BForm} {n t : Nat} {a f : BForm} {d : Tree}

def Fill (s : Slice H) (h : H) (w : Val Tree) (P N : List BForm) :=
  ∀ n d, ∃ π, Side s h w π P N n d

theorem merge (m : Memory s) (u : Split s h) (e : Fill s h w P N)
    (A : List BForm) (b : (B++N).length≤2) :
    ∃ π, Route s h w π A B P N := by
  obtain ⟨f,g,c⟩ := at_most_two _ b
  let X := fun t => (u t).choose
  let Y := fun t => (u t).choose_spec.choose
  have p (t : Nat) : Leaves s h (X t) t ∧ Leaves s h (Y t) t ∧ ¬s (t+1) (X t) (Y t) :=
    (u t).choose_spec.choose_spec
  let target := fun (t : Nat) (a : BForm) => (pick w Tmem t root (some a)).choose
  have good (t : Nat) (a : BForm) : Good T w t root (some a) (target t a) :=
    (pick w Tmem t root (some a)).choose_spec
  let tag := fun t x => if s (t+1) (X t) x then f else g
  let branch := fun t a => (e t (target t a)).choose
  have side (t : Nat) (a : BForm) : Side s h w (branch t a) P N t (target t a) :=
    (e t (target t a)).choose_spec
  let π := fun x => (date s h x).elim root (fun t => branch t (tag t x) x)
  have start : π h=root := by dsimp only [π];rw [date_self m];rfl
  have off (x : H) (t : Nat) (l : Leaves s h x t) : π x=branch t (tag t x) x := by
    dsimp only [π];rw [date_of m l];rfl
  have same (t : Nat) (x y : H) (q : s (t+1) x y) : tag t x=tag t y := by
    have i : s (t+1) (X t) x ↔ s (t+1) (X t) y :=
      ⟨fun z => (m.eqv _).trans z q,fun z => (m.eqv _).trans z ((m.eqv _).symm q)⟩
    simp only [tag,i]
  have sequel (x : H) (j t : Nat) (l : Leaves s h x j) (lt : j<t)
      (y : H) (q : s t x y) : π y=branch j (tag j x) y := by
    rw [off _ _ (shares m l lt q),same _ x y (earlier m q lt)]
  have stem (t : Nat) (x : H) (q : s t h x) : T t root (π x) := by
    by_cases o : ∃ j, Leaves s h x j
    · obtain ⟨j,r⟩ := o
      have l : t≤j := Nat.le_of_not_gt (fun a => r.2 (earlier m q a))
      rw [off _ _ r]
      exact earlier Tmem ((Tmem.eqv _).trans (good _ _).1
        ((side j (tag j x)).range x (earlier m q (Nat.zero_le _)))) l
    dsimp only [π,date]
    rw [dif_neg o]
    exact (Tmem.eqv _).refl _
  have take (t : Nat) (x : H) (l : Leaves s h x t) :
      ∃ y, s t h y ∧ π y=target t (tag t x) := by
    obtain ⟨y,q,d⟩ := (side t (tag t x)).entry x (earlier m l.1 (Nat.zero_le _))
    exact ⟨y,(m.eqv _).trans l.1 (m.back _ _ _ q),
      (sequel x t (t+1) l (Nat.lt_succ_self _) y q).trans d⟩
  have ask (t : Nat) (x : H) (q : s t h x) : Reply s w π (B++N) t x := by
    intro a k w'
    have entry : ∃ y, s t h y ∧ π y=target t a := by
      rcases c a k with rfl|rfl
      · have g := take t (X t) (p t).1
        rw [show tag t (X t)=a from if_pos ((m.eqv _).refl _)] at g
        exact g
      have g := take t (Y t) (p t).2.1
      rw [show tag t (Y t)=a from if_neg (p t).2.2] at g
      exact g
    obtain ⟨y,r,d⟩ := entry
    refine ⟨y,(m.eqv _).trans ((m.eqv _).symm q) r,?_⟩
    rw [d]
    exact fun p' => w' ((equal Tmem (stem t x q) a w).mp ((good t a).2.2 a rfl p'))
  refine ⟨π,⟨?_,?_⟩,start,?_,?_⟩
  · intro t _ x z y q
    by_cases r : s t h x
    · have st := (Tmem.eqv _).trans ((Tmem.eqv _).symm (stem t x r))
        (stem t y ((m.eqv _).trans r q))
      exact fun _ _ => equal Tmem st _ _
    obtain ⟨j,l,d⟩ := left z r
    rw [off _ _ d,sequel x j t d l y q]
    exact (side j (tag j x)).pos t l x z y q
  · intro t _ x z a k q
    by_cases r : s t h x
    · exact ask t x r a (List.mem_append_of_mem_right _ k) q
    obtain ⟨j,l,d⟩ := left z r
    rw [off _ _ d] at q
    obtain ⟨y,b',p'⟩ := (side j (tag j x)).neg t l x z a k q
    exact ⟨y,b',by rw [sequel x j t d l y b'];exact p'⟩
  · intro t y l f _
    rw [start]
    exact equal Tmem (stem t y l) f w
  · exact fun t a k => ask t h ((m.eqv _).refl _) a (List.mem_append_of_mem_left _ k)

end Foundations.Higher
