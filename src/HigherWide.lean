import HigherFour
/-!
# One strictly inner positive occurrence

Keep the source prefix along the stem. At each departure the next truth
value of the inner scope partitions the candidates into at most two
classes. A local lift supplies every history of either class, even if
arbitrarily many negative scopes are requested at the same time.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
open FibExt (Leaves date date_of date_self shares left)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {P N A B : List BForm} {n t : Nat} {a f : BForm} {d : Tree}

theorem both_colours (m : Memory s) (z : Supply s h v) (u : Split s h) (w : Val Tree)
    (A B N : List BForm) (c : P.length≤1) : ∃ π, Route s h w π A B P N := by
  obtain ⟨f,p⟩ := at_most_one _ c
  let colour := fun t a => decide (dst T w (box f) (t+1) a)
  let exists_at := fun t b => ∃ a, T t root a ∧ colour t a=b
  let target := fun t b => if d : exists_at t b then d.choose else root
  have good (t b) : T t root (target t b) := by
    dsimp only [target];split
    · next e => exact e.choose_spec.1
    exact (Tmem.eqv _).refl _
  have hit (t : Nat) (a : Tree) (q : T t root a) :
      grouped w P t (t+1) (target t (colour t a)) a := by
    let b := colour t a
    have l : exists_at t b := ⟨a,q,rfl⟩
    have g := (Tmem.eqv _).trans ((Tmem.eqv _).symm (good t b)) q
    refine ⟨g,fun j k u e => ?_⟩
    by_cases r : j=t+1
    · rw [p _ e,r]
      have h' : colour t (target t b)=colour t a := by
        dsimp only [target];rw [dif_pos l];exact l.choose_spec.2
      exact decide_eq_decide.mp h'
    exact equal Tmem (earlier Tmem g (by omega)) _ _
  let X := fun t => (u t).choose
  let Y := fun t => (u t).choose_spec.choose
  have l (t : Nat) : Leaves s h (X t) t ∧ Leaves s h (Y t) t ∧ ¬s (t+1) (X t) (Y t) :=
    (u t).choose_spec.choose_spec
  let tag := fun t x => decide (s (t+1) (X t) x)
  have exit_at (t : Nat) (b : Bool) : ∃ x, Leaves s h x t ∧ tag t x=b := by
    cases b with
    | false => exact ⟨Y t,(l t).2.1,decide_eq_false (l t).2.2⟩
    | true => exact ⟨X t,(l t).1,decide_eq_true ((m.eqv _).refl _)⟩
  let give := fun t b =>
    Lift.exists_map m z (grouped_mem w P t) (grouped_bin w t c) (t+1) (target t b)
  let branch := fun t b => (give t b).choose
  have side (t b) : Lift s h (grouped w P t) (t+1) (target t b) (branch t b) :=
    (give t b).choose_spec.1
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
      exact earlier Tmem ((Tmem.eqv _).trans (good _ _)
        ((side j (tag j x)).first x (earlier m q (Nat.zero_le _))).1) l
    dsimp only [π,date]
    rw [dif_neg o]
    exact (Tmem.eqv _).refl _
  have ask (t : Nat) (x : H) (q : s t h x) (L : List BForm) : Reply s w π L t x := by
    intro a _ b
    apply Classical.byContradiction
    intro bad
    apply b
    intro y e
    have h' := hit t y ((Tmem.eqv _).trans (stem t x q) e)
    obtain ⟨r,o,k⟩ := exit_at t (colour t y)
    have d := side t (colour t y)
    have rel := (grouped_mem w P t).eqv (t+1)
    obtain ⟨y',w',f'⟩ := d.up r (earlier m o.1 (Nat.zero_le _)) _ (Nat.le_refl _) y
      (rel.trans (rel.symm (d.first _ (earlier m o.1 (Nat.zero_le _)))) h')
    apply Classical.byContradiction
    intro ny
    refine bad ⟨y',(m.eqv _).trans ((m.eqv _).symm q)
      ((m.eqv _).trans o.1 (m.back _ _ _ w')),?_⟩
    rw [sequel r t (t+1) o (Nat.lt_succ_self _) y' w',k,f']
    exact ny
  refine ⟨π,⟨?_,?_⟩,start,?_,?_⟩
  · intro t _ x z y q
    by_cases r : s t h x
    · have st := (Tmem.eqv _).trans ((Tmem.eqv _).symm (stem t x r))
        (stem t y ((m.eqv _).trans r q))
      exact fun _ _ => equal Tmem st _ _
    obtain ⟨j,l,d⟩ := left z r
    rw [off _ _ d,sequel x j t d l y q]
    exact (grouped_local (N:=N) (side j (tag j x)) (Nat.le_succ _)).pos t l x z y q
  · intro t _ x z a k q
    by_cases r : s t h x
    · exact ask t x r N a k q
    obtain ⟨j,l,d⟩ := left z r
    rw [off _ _ d] at q
    obtain ⟨y,b',p'⟩ := (grouped_local (N:=N) (side j (tag j x)) (Nat.le_succ _)).neg t l x z a k q
    exact ⟨y,b',by rw [sequel x j t d l y b'];exact p'⟩
  · intro t y l f _
    rw [start]
    exact equal Tmem (stem t y l) f w
  · exact fun t => ask t h ((m.eqv _).refl _) B

theorem wide (m : Memory s) (e : Four s h) (b : (inner false a).length≤1)
    (u : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨⟨_,g⟩,p⟩ := (criterion m _).mp e
  obtain ⟨w,z⟩ := FoundationsCheck.universal _ u
  obtain ⟨_,c⟩ := both_colours m (supply m g) p w (outer false a) (outer true a) (inner true a) b
  exact transfer m c z

theorem wide_iff (m : Memory s) (h : H) :
    Four s h ↔ ∀ a, (inner false a).length≤1 → FibExt.Sat a → ∃ v, dst s v a 0 h := by
  refine ⟨fun e _ b => wide m e b,?_⟩
  intro e
  obtain ⟨_,g⟩ := e exits (Nat.le_refl _) exits_sat
  exact (criterion m _).mpr ⟨e _ (Nat.le_refl _) reserve_sat,split g⟩

end Foundations.Higher
