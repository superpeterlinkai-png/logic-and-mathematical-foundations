import HigherMarks
/-!
# Lifting a countable binary source

At each node keep the least-ranked history compatible with the choices so
far. Only a marked edge may change that prediction. To realize a specified
source history, change only when it first disagrees with the prediction.
Every such change increases the rank without passing the specified rank.
When all future classes agree, a last pulse identifies the history itself.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall FoundationsCheck TreeRank Classical
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H}
  {r : Slice Tree} {a b d : Tree} {n t i : Nat}

/-- The source may already have split at the starting level. -/
structure Lift (s : Slice H) (h : H) (r : Slice Tree) (n : Nat) (d : Tree)
    (π : H → Tree) : Prop where
  first : ∀ x, s 0 h x → r n d (π x)
  down : ∀ x, s 0 h x → ∀ t, n≤t → ∀ y, s t x y → r t (π x) (π y)
  up : ∀ x, s 0 h x → ∀ t, n≤t → ∀ z, r t (π x) z → ∃ y, s t x y ∧ π y=z

namespace Lift
def Minimum (r : Slice Tree) (t : Nat) (a : Tree) :=
  ∀ b, r t a b → rank a ≤ rank b

def Alternate (r : Slice Tree) (t : Nat) (a b : Tree) := r t a b ∧ ¬r (t+1) a b

noncomputable def turn (r : Slice Tree) (t : Nat) (a : Tree) :=
  if u : ∃ b, Alternate r t a b then (least _ u).choose else a

theorem turn_spec (m : Memory r) (w : Minimum r t a) :
    r t a (turn r t a) ∧ Minimum r (t+1) (turn r t a) := by
  unfold turn
  split
  · next u =>
      obtain ⟨⟨p,q⟩,e⟩ := (least _ u).choose_spec
      exact ⟨p,fun b z => e b ⟨(m.eqv _).trans p (m.back _ _ _ z),
        fun f => q ((m.eqv _).trans f ((m.eqv _).symm z))⟩⟩
  exact ⟨(m.eqv _).refl _,fun _ z => w _ (m.back _ _ _ z)⟩

theorem turn_match (m : Memory r) (bin : ThreeProbe.Binary r) (w : Minimum r t a)
    (e : Alternate r t a b) : r (t+1) (turn r t a) b ∧ rank a < rank (turn r t a) := by
  have u : ∃ z, Alternate r t a z := ⟨b,e⟩
  have p : Alternate r t a (turn r t a) := by
    rw [turn,dif_pos u]
    exact (least _ u).choose_spec.1
  refine ⟨((bin _ _ _ _ p.1 e.1).resolve_left p.2).resolve_left e.2,?_⟩
  have l := w _ p.1
  have z : rank a≠rank (turn r t a) := fun f =>
    p.2 (rank_inj _ _ f ▸ (m.eqv _).refl _)
  omega

noncomputable def predict (v : Val H) (r : Slice Tree) (n : Nat) (d : Tree) (x : H) :
    Nat → Tree
  | 0 => d
  | j+1 => let a := predict v r n d x j
           if n≤j ∧ v 0 (j+1) x then turn r j a else a

theorem begin_at (l : t≤n) : predict v r n d x t=d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [predict,if_neg (fun e => Nat.not_le.mpr l e.1)]
    exact ih (Nat.le_of_succ_le l)

theorem pred_min (m : Memory r) (w : Minimum r n d) (l : n≤t) :
    Minimum r t (predict v r n d x t) := by
  induction l with
  | refl => rw [begin_at (Nat.le_refl _)];exact w
  | step _ ih =>
    rw [predict]
    split
    · exact (turn_spec m ih).2
    exact fun _ z => ih _ (m.back _ _ _ z)

theorem trail (m : Memory r) (w : Minimum r n d) (l : n≤t) (p : t≤i) :
    r t (predict v r n d x t) (predict v r n d x i) := by
  induction p with
  | refl => exact (m.eqv _).refl _
  | @step j p ih =>
    rw [predict]
    split
    · exact (m.eqv _).trans ih (earlier m (turn_spec m
        (pred_min m w (Nat.le_trans l p))).1 p)
    exact ih

theorem together (m : Memory s) (z : Supply s h v) (u : s 0 h x) (e : s t x y) :
    predict v r n d x t=predict v r n d y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have f : v 0 (t+1) x ↔ v 0 (t+1) y :=
      ⟨z.same x u t y e,z.same y (FibSplit.root m u e) t x ((m.eqv _).symm e)⟩
    rw [predict,predict.eq_2 v r n d y,ih (m.back _ _ _ e),propext f]

theorem unmarked (e : ∀ j, t≤j → ¬v 0 (j+1) x) (l : t≤i) :
    predict v r n d x i=predict v r n d x t := by
  induction l with
  | refl => rfl
  | @step j u ih =>
    rw [predict,if_neg (fun p => e j u p.2)]
    exact ih

def Last (v : Val H) (x : H) (j : Nat) := v 1 j x ∧ ∀ k, j≤k → ¬v 1 (k+1) x

def Named (v : Val H) (x : H) (a : Tree) := ∃ i, Last v x (Repair.pair (rank a) i)

theorem unique (p : Named v x a) (q : Named v x b) : a=b := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,w⟩ := q
  have mono (f g : Nat) (c : Last v x f) (e : Last v x g) : g≤f := by
    cases g with
    | zero => exact Nat.zero_le _
    | succ g => exact Nat.le_of_not_gt (fun l => c.2 g (Nat.le_of_lt_succ l) e.1)
  exact rank_inj _ _ (Repair.pair_injective
    (Nat.le_antisymm (mono _ _ w u) (mono _ _ u w))).1

theorem name (m : Memory s) (z : Supply s h v) (u : s 0 h x) (t : Nat) (a : Tree) :
    ∃ y, s t x y ∧ Named v y a ∧ ∀ j, t≤j → ¬v 0 (j+1) y := by
  obtain ⟨g,b,_,p⟩ := z.fresh x u t
  let k := Repair.pair (rank a) t
  have l : t≤k := by
    dsimp [k,Repair.pair]
    by_cases o : 0<rank a+t
    · have f := Nat.le_mul_of_pos_right (rank a+t) o
      omega
    have f := Nat.zero_le ((rank a+t)*(rank a+t))
    omega
  obtain ⟨y,d,f,e⟩ := z.fresh g (FibSplit.root m u b) k
  refine ⟨y,(m.eqv _).trans b (earlier m d l),⟨t,f,fun j h' => (e j h').2⟩,?_⟩
  intro j q
  rcases Nat.lt_or_ge j k with w|w
  · exact fun c => (p j q).1 (z.same y (FibSplit.root m (FibSplit.root m u b) d)
      j g ((m.eqv _).symm (earlier m d w)) c)
  exact (e j w).1

def Matches (v : Val H) (r : Slice Tree) (n : Nat) (d : Tree) (x : H) (a : Tree) :=
  ∀ t, n≤t → r t (predict v r n d x t) a

noncomputable def output (v : Val H) (r : Slice Tree) (n : Nat) (d : Tree) (x : H) :=
  if u : ∃ a, Named v x a ∧ Matches v r n d x a then u.choose
  else if u : ∃ k, ∀ j, k≤j → ¬v 0 (j+1) x then predict v r n d x (n+u.choose) else d

theorem aligned (z : Supply s h v) (m : Memory r) (w : Minimum r n d) (u : s 0 h x) :
    Matches v r n d x (output v r n d x) := by
  unfold output
  split
  · next b => exact b.choose_spec.2
  have e := z.stop x u
  rw [dif_pos e]
  intro t l
  rw [unmarked e.choose_spec (show e.choose≤n+e.choose by omega),
      ←unmarked e.choose_spec (show e.choose≤t+e.choose by omega)]
  exact trail m w l (by omega)

theorem at_root (z : Supply s h v) : output v r n root h=root := by
  have b : ¬∃ a, Named v h a ∧ Matches v r n root h a := by
    rintro ⟨_,⟨_,e,_⟩,_⟩
    exact z.quiet _ e
  have e : ∃ k, ∀ j, k≤j → ¬v 0 (j+1) h := ⟨0,fun j _ => z.main j⟩
  rw [output,dif_neg b,dif_pos e]
  exact unmarked (t:=0) (fun j _ => z.main j) (Nat.zero_le _)

theorem first_break {P : Nat → Prop} (p : P t) (l : t≤i) (u : ¬P i) :
    ∃ j, t≤j ∧ P j ∧ ¬P (j+1) := by
  induction l with
  | refl => exact False.elim (u p)
  | @step j q ih =>
    by_cases e : P j
    · exact ⟨j,q,e,u⟩
    exact ih e

theorem realize (m : Memory s) (z : Supply s h v) (q : Memory r) (bin : ThreeProbe.Binary r)
    (w : Minimum r n d) (u : s 0 h x) (l : n≤t) (p : r t (predict v r n d x t) b) :
    ∃ y, s t x y ∧ output v r n d y=b := by
  suffices ∀ k, rank b < rank (predict v r n d x t)+k → ∃ y, s t x y ∧ output v r n d y=b from
    this (rank b+1) (by omega)
  intro k
  induction k generalizing x t with
  | zero =>
    have h' := pred_min q w l _ p
    omega
  | succ k ih =>
    intro bound
    obtain ⟨g,e,f,o⟩ := name m z u t b
    have fixed (j : Nat) (l' : t≤j) :
        predict v r n d g j=predict v r n d x t :=
      (unmarked o l').trans (together m z u e).symm
    by_cases all : ∀ j, t≤j → r j (predict v r n d x t) b
    · have a : Matches v r n d g b := by
        intro j a
        rcases Nat.le_total t j with b'|b'
        · rw [fixed _ b'];exact all _ b'
        have d' := trail (v:=v) (x:=g) q w a b'
        rw [fixed _ (Nat.le_refl _)] at d'
        exact (q.eqv _).trans d' (earlier q p b')
      have b' : ∃ y, Named v g y ∧ Matches v r n d g y := ⟨b,f,a⟩
      refine ⟨g,e,?_⟩
      rw [output,dif_pos b']
      exact unique b'.choose_spec.1 f
    apply Classical.byContradiction
    intro bad
    apply all
    intro i hi
    apply Classical.byContradiction
    intro stop
    obtain ⟨j,tj,p₁,p₂⟩ := first_break (P:=fun j => r j (predict v r n d x t) b) p hi stop
    have jn := Nat.le_trans l tj
    have ug := FibSplit.root m u e
    obtain ⟨y,a,mark,_⟩ := z.choose g ug j
    have step : predict v r n d y (j+1)=turn r j (predict v r n d x t) := by
      rw [predict,if_pos ⟨jn,mark⟩,←together (r:=r) (n:=n) (d:=d) m z ug a,fixed _ tj]
    have min' : Minimum r j (predict v r n d x t) := by
      rw [←fixed _ tj]
      exact pred_min q w jn
    obtain ⟨next',inc⟩ := turn_match q bin min' (b:=b) ⟨p₁,p₂⟩
    rw [←step] at next' inc
    have bnd : rank b < rank (predict v r n d y (j+1))+k := by omega
    obtain ⟨w',c,g'⟩ := ih (FibSplit.root m ug a) (Nat.le.step jn) next' bnd
    exact bad ⟨w',(m.eqv _).trans e ((m.eqv _).trans (earlier m a tj)
      (earlier m c (Nat.le.step tj))),g'⟩

theorem exists_map (m : Memory s) (z : Supply s h v) (q : Memory r)
    (bin : ThreeProbe.Binary r) (n : Nat) (a : Tree) :
    ∃ π, Lift s h r n a π ∧ (a=root → π h=root) := by
  obtain ⟨d,p,f⟩ := least (r n a) ⟨a,(q.eqv _).refl _⟩
  have w : Minimum r n d := fun _ u => f _ ((q.eqv _).trans p u)
  refine ⟨output v r n d,⟨?_,?_,?_⟩,?_⟩
  · intro x u
    have g := aligned z q w u n (Nat.le_refl _)
    rw [begin_at (Nat.le_refl _)] at g
    exact (q.eqv _).trans p g
  · intro x u t l y e
    have g := aligned z q w u t l
    rw [together (r:=r) (n:=n) (d:=d) m z u e] at g
    exact (q.eqv _).trans ((q.eqv _).symm g) (aligned z q w (FibSplit.root m u e) t l)
  · intro x u t l b e
    exact realize m z q bin w u l ((q.eqv _).trans (aligned z q w u t l) e)
  · rintro rfl
    have e := rank_inj d root (Nat.le_antisymm (f _ ((q.eqv _).refl _))
      (by rw [rank_root];exact Nat.zero_le _))
    rw [e]
    exact at_root z

end Lift
end Foundations.Higher
