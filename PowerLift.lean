import HigherBranches
import LogFrontier
/-! Multicolour version of the least-rank lift. One edge names the
default continuation. An independent final pulse names a source history. -/
set_option autoImplicit false
namespace Foundations.Power
open Recall FoundationsCheck TreeRank Classical Higher Higher.Lift
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H}
  {r : Slice Tree} {a b d : Tree} {n t i : Nat}

structure Guide (s : Slice H) (h : H) (v : Val H) (r : Slice Tree) where
  turn : Nat → Tree → H → Tree
  same : ∀ t x, s 0 h x → ∀ y, s (t+1) x y → ∀ a, turn t a x=turn t a y
  sound : ∀ t a x, Minimum r t a → r t a (turn t a x) ∧ Minimum r (t+1) (turn t a x)
  ask : ∀ t a b, Minimum r t a → Alternate r t a b → ∀ x, s 0 h x →
    ∃ y, s t x y ∧ v 0 (t+1) y ∧ r (t+1) (turn t a y) b ∧ rank a < rank (turn t a y)

namespace Guide
variable (G : Guide s h v r)
noncomputable def predict (n : Nat) (d : Tree) (x : H) :
    Nat → Tree
  | 0 => d
  | j+1 => let a := predict n d x j
           if n≤j ∧ v 0 (j+1) x then G.turn j a x else a

theorem begin_at (l : t≤n) : predict G n d x t=d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [predict,if_neg (fun e => Nat.not_le.mpr l e.1)]
    exact ih (Nat.le_of_succ_le l)

theorem pred_min (m : Memory r) (w : Minimum r n d) (l : n≤t) :
    Minimum r t (predict G n d x t) := by
  induction l with
  | refl => rw [G.begin_at (Nat.le_refl _)];exact w
  | step _ ih =>
    rw [predict]
    split
    · exact (G.sound _ _ _ ih).2
    exact fun _ z => ih _ (m.back _ _ _ z)

theorem trail (m : Memory r) (w : Minimum r n d) (l : n≤t) (p : t≤i) :
    r t (predict G n d x t) (predict G n d x i) := by
  induction p with
  | refl => exact (m.eqv _).refl _
  | @step j p ih =>
    rw [predict]
    split
    · exact (m.eqv _).trans ih (earlier m (G.sound _ _ _ (G.pred_min m w (Nat.le_trans l p))).1 p)
    exact ih

theorem together (m : Memory s) (z : Supply s h v) (u : s 0 h x) (e : s t x y) :
    predict G n d x t=predict G n d y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have f : v 0 (t+1) x ↔ v 0 (t+1) y :=
      ⟨z.same x u t y e,z.same y (FibSplit.root m u e) t x ((m.eqv _).symm e)⟩
    rw [predict,predict.eq_2 G n d y,ih (m.back _ _ _ e),propext f]
    simp only [G.same _ _ u _ e]

theorem unmarked (e : ∀ j, t≤j → ¬v 0 (j+1) x) (l : t≤i) :
    predict G n d x i=predict G n d x t := by
  induction l with
  | refl => rfl
  | @step j u ih =>
    rw [predict,if_neg (fun p => e j u p.2)]
    exact ih

def Matches (n : Nat) (d : Tree) (x : H) (a : Tree) :=
  ∀ t, n≤t → r t (predict G n d x t) a

noncomputable def output (n : Nat) (d : Tree) (x : H) :=
  if u : ∃ a, Named v x a ∧ Matches G n d x a then u.choose
  else if u : ∃ k, ∀ j, k≤j → ¬v 0 (j+1) x then predict G n d x (n+u.choose) else d

theorem aligned (z : Supply s h v) (m : Memory r) (w : Minimum r n d) (u : s 0 h x) :
    Matches G n d x (output G n d x) := by
  unfold output
  split
  · next b => exact b.choose_spec.2
  have e := z.stop x u
  rw [dif_pos e]
  intro t l
  rw [G.unmarked e.choose_spec (show e.choose≤n+e.choose by omega),
      ←G.unmarked e.choose_spec (show e.choose≤t+e.choose by omega)]
  exact G.trail m w l (by omega)

theorem at_root (z : Supply s h v) : output G n root h=root := by
  have b : ¬∃ a, Named v h a ∧ Matches G n root h a := by
    rintro ⟨_,⟨_,e,_⟩,_⟩
    exact z.quiet _ e
  have e : ∃ k, ∀ j, k≤j → ¬v 0 (j+1) h := ⟨0,fun j _ => z.main j⟩
  rw [output,dif_neg b,dif_pos e]
  exact G.unmarked (t:=0) (fun j _ => z.main j) (Nat.zero_le _)

theorem realize (m : Memory s) (z : Supply s h v) (q : Memory r)
    (w : Minimum r n d) (u : s 0 h x) (l : n≤t) (p : r t (predict G n d x t) b) :
    ∃ y, s t x y ∧ output G n d y=b := by
  suffices ∀ k, rank b < rank (predict G n d x t)+k → ∃ y, s t x y ∧ output G n d y=b from
    this (rank b+1) (by omega)
  intro k
  induction k generalizing x t with
  | zero =>
    have h' := G.pred_min q w l _ p
    omega
  | succ k ih =>
    intro bound
    obtain ⟨g,e,f,o⟩ := name m z u t b
    have fixed (j : Nat) (l' : t≤j) :
        predict G n d g j=predict G n d x t :=
      (G.unmarked o l').trans (G.together m z u e).symm
    by_cases all : ∀ j, t≤j → r j (predict G n d x t) b
    · have a : Matches G n d g b := by
        intro j a
        rcases Nat.le_total t j with b'|b'
        · rw [fixed _ b'];exact all _ b'
        have d' := G.trail (x:=g) q w a b'
        rw [fixed _ (Nat.le_refl _)] at d'
        exact (q.eqv _).trans d' (earlier q p b')
      have b' : ∃ y, Named v g y ∧ Matches G n d g y := ⟨b,f,a⟩
      refine ⟨g,e,?_⟩
      rw [output,dif_pos b']
      exact unique b'.choose_spec.1 f
    apply Classical.byContradiction
    intro bad
    apply all
    intro i hi
    apply Classical.byContradiction
    intro stop
    obtain ⟨j,tj,p₁,p₂⟩ := first_break (P:=fun j => r j (predict G n d x t) b) p hi stop
    have jn := Nat.le_trans l tj
    have ug := FibSplit.root m u e
    have min' : Minimum r j (predict G n d x t) := by
      rw [←fixed _ tj]
      exact G.pred_min q w jn
    obtain ⟨y,a,mark,next',inc⟩ := G.ask _ _ b min' ⟨p₁,p₂⟩ g ug
    have step : predict G n d y (j+1)=G.turn j (predict G n d x t) y := by
      rw [predict,if_pos ⟨jn,mark⟩,←G.together (n:=n) (d:=d) m z ug a,fixed _ tj]
    rw [←step] at next' inc
    have bnd : rank b < rank (predict G n d y (j+1))+k := by omega
    obtain ⟨w',c,g'⟩ := ih (FibSplit.root m ug a) (Nat.le.step jn) next' bnd
    exact bad ⟨w',(m.eqv _).trans e ((m.eqv _).trans (earlier m a tj)
      (earlier m c (Nat.le.step tj))),g'⟩

theorem exists_map (m : Memory s) (z : Supply s h v) (q : Memory r)
    (n : Nat) (a : Tree) :
    ∃ π, Lift s h r n a π ∧ (a=root → π h=root) := by
  obtain ⟨d,p,f⟩ := least (r n a) ⟨a,(q.eqv _).refl _⟩
  have w : Minimum r n d := fun _ u => f _ ((q.eqv _).trans p u)
  refine ⟨output G n d,⟨?_,?_,?_⟩,?_⟩
  · intro x u
    have g := G.aligned z q w u n (Nat.le_refl _)
    rw [G.begin_at (Nat.le_refl _)] at g
    exact (q.eqv _).trans p g
  · intro x u t l y e
    have g := G.aligned z q w u t l
    rw [G.together (r:=r) (n:=n) (d:=d) m z u e] at g
    exact (q.eqv _).trans ((q.eqv _).symm g) (G.aligned z q w (FibSplit.root m u e) t l)
  · intro x u t l b e
    exact G.realize m z q w u l ((q.eqv _).trans (G.aligned z q w u t l) e)
  · rintro rfl
    have e := rank_inj d root (Nat.le_antisymm (f _ ((q.eqv _).refl _))
      (by rw [rank_root];exact Nat.zero_le _))
    rw [e]
    exact G.at_root z

end Guide
end Foundations.Power
