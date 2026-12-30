import SevenExits
import PowerTest
/-!
# Arbitrary numbers of inner positive scopes

D possible colours for the inner positive scopes and D distinct exits
at each stem class suffice for any number of counterexample requests.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
open FibExt (Leaves date date_of date_self shares left)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {P N A B : List BForm} {n t d k p : Nat} {a f : BForm}

theorem shrink (b : Exits s h k) (e : d≤k) : Exits s h d := by
  intro t
  obtain ⟨x,q,r⟩ := b t
  let g := fun i : Fin d => (⟨i.val,Nat.lt_of_lt_of_le i.isLt e⟩ : Fin k)
  exact ⟨fun i => x (g i),fun _ => q _,fun i j z =>
    Fin.ext (congrArg (@Fin.val k) (r (g i) (g j) z))⟩

theorem tags_at (m : Memory s) (u : Exits s h d) (l : 0<d) :
    ∃ tag : Nat → H → Fin d,
      (∀ t x y, s (t+1) x y → tag t x=tag t y) ∧
      ∀ t i, ∃ x, Leaves s h x t ∧ tag t x=i := by
  let X := fun t => (u t).choose
  let tag := fun t x => if z : ∃ i, s (t+1) (X t i) x then z.choose else ⟨0,l⟩
  have unique (t x i) (a : s (t+1) (X t i) x) : tag t x=i := by
    have z : ∃ i, s (t+1) (X t i) x := ⟨i,a⟩
    dsimp only [tag];rw [dif_pos z]
    exact (u t).choose_spec.2 _ _ ((m.eqv _).trans z.choose_spec ((m.eqv _).symm a))
  refine ⟨tag,?_,fun t i => ⟨X t i,(u t).choose_spec.1 i,unique t _ i ((m.eqv _).refl _)⟩⟩
  intro t x y e
  by_cases b : ∃ i, s (t+1) (X t i) x
  · obtain ⟨i,g⟩ := b
    exact (unique t _ i g).trans (unique t _ i ((m.eqv _).trans g e)).symm
  have c : ¬∃ i, s (t+1) (X t i) y :=
    fun ⟨i,g⟩ => b ⟨i,(m.eqv _).trans g ((m.eqv _).symm e)⟩
  dsimp only [tag];rw [dif_neg b,dif_neg c]

theorem lift_later (m : Memory s) (z : Power.Rich s h v d) (w : Val Tree)
    (l : 2^P.length≤d) (n : Nat) (a : Tree) :
    ∃ π, Lift s h (grouped w P n) (n+1) a π := by
  obtain ⟨B⟩ := Power.color_bound w P n l
  obtain ⟨G⟩ := B.build z (grouped_mem w P n)
  obtain ⟨π,b,_⟩ := G.exists_map m z.base (grouped_mem w P n) (n+1) a
  exact ⟨π,b⟩

theorem many_fill (m : Memory s) (z : Power.Rich s h v d)
    (l : 2^P.length≤d) (w : Val Tree) (N : List BForm) : Fill s h w P N := by
  intro n a
  obtain ⟨π,g⟩ := lift_later m z w l n a
  exact ⟨π,grouped_local g (Nat.le_succ _),fun x u => (g.first x u).1,
    fun x u => g.up x u _ (Nat.le_refl _) a
      (((grouped_mem w P n).eqv _).symm (g.first x u))⟩

theorem many_colours (m : Memory s) (z : Power.Rich s h v d) (u : Exits s h d) (w : Val Tree)
    (A B N : List BForm) (c : 2^P.length≤d) : ∃ π, Route s h w π A B P N := by
  obtain ⟨tag,same,exit_at⟩ := tags_at m u (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) c)
  let colour := fun t => (LogCheck.pack c w (t+1)).choose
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
    refine ⟨g,fun j k => ?_⟩
    by_cases r : j=t+1
    · rw [r]
      have h' : colour t (target t b)=colour t a := by
        dsimp only [target];rw [dif_pos l];exact l.choose_spec.2
      exact ((LogCheck.pack c w (t+1)).choose_spec _ _).mp h'
    exact fun _ _ => equal Tmem (earlier Tmem g (by omega)) _ _
  let give := fun t b => lift_later m z w c t (target t b)
  let branch := fun t b => (give t b).choose
  have side (t b) : Lift s h (grouped w P t) (t+1) (target t b) (branch t b) :=
    (give t b).choose_spec
  let π := fun x => (date s h x).elim root (fun t => branch t (tag t x) x)
  have start : π h=root := by dsimp only [π];rw [date_self m];rfl
  have off (x : H) (t : Nat) (l : Leaves s h x t) : π x=branch t (tag t x) x := by
    dsimp only [π];rw [date_of m l];rfl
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


theorem many (m : Memory s) (z : Power.Rich s h v d) (u : Exits s h d)
    (l : 2^(inner false a).length≤d) (e : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨w,q⟩ := FoundationsCheck.universal _ e
  obtain ⟨_,c⟩ := many_colours m z u w (outer false a) (outer true a) (inner true a) l
  exact transfer m c q

end Foundations.Higher
