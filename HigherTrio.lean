import HigherPorts
/-!
# Joining three exits with different obligations

Only the third exit has the reduced lists. All histories leaving the stem
through a given successor are processed by the same local map.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
open FibExt (Leaves date date_self date_of shares leaves_eq left)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N B R S : List BForm} {n t : Nat} {a f : BForm}

inductive Lane where
  | first | second | last
  deriving DecidableEq

def useList (A C : List BForm) (i : Lane) := if i=Lane.last then C else A

structure Plan (s : Slice H) (h : H) (w : Val Tree) (P N R S : List BForm) where
  id : Nat → H → Lane
  point : Nat → Lane → H
  same : ∀ t x y, s (t+1) x y → id t x=id t y
  here : ∀ t i, Leaves s h (point t i) t ∧ id t (point t i)=i
  ready : ∀ t i, Available s h w (useList P R i) (useList N S i) t (point t i)

theorem plan (m : Memory s) (u : Triple s h) (e : PairAt s h w P N) (b : Fill s h w R S) :
    Nonempty (Plan s h w P N R S) := by
  let X := fun t => (e t).choose
  let Y := fun t => (e t).choose_spec.choose
  let Z := fun t => (extra m u t (X t) (Y t)).choose
  have p (t : Nat) : Leaves s h (X t) t ∧ Leaves s h (Y t) t ∧ ¬s (t+1) (X t) (Y t) ∧
      Available s h w P N t (X t) ∧ Available s h w P N t (Y t) :=
    (e t).choose_spec.choose_spec
  have q (t : Nat) : Leaves s h (Z t) t ∧ ¬s (t+1) (X t) (Z t) ∧ ¬s (t+1) (Y t) (Z t) :=
    (extra m u t (X t) (Y t)).choose_spec
  let i := fun t x => if s (t+1) (X t) x then Lane.first
    else if s (t+1) (Y t) x then Lane.second else Lane.last
  let pos : Nat → Lane → H := fun t j => match j with
    | .first => X t
    | .second => Y t
    | .last => Z t
  refine ⟨i,pos,?_,?_,?_⟩
  · intro t x y v
    have r (a : H) : s (t+1) a x ↔ s (t+1) a y :=
      ⟨fun l => (m.eqv _).trans l v,fun l => (m.eqv _).trans l ((m.eqv _).symm v)⟩
    simp only [i,r]
  · rintro t (_|_|_)
    · exact ⟨(p t).1,if_pos ((m.eqv _).refl _)⟩
    · exact ⟨(p t).2.1,by simp [i,pos,(p t).2.2.1,(m.eqv (t+1)).refl]⟩
    exact ⟨(q t).1,by simp [i,pos,(q t).2.1,(q t).2.2]⟩
  · rintro t (_|_|_)
    · exact (p t).2.2.2.1
    · exact (p t).2.2.2.2
    exact available m b (q t).1

theorem assemble (m : Memory s) (D : Plan s h w P N R S)
    (l : f∈B) (len : B.length≤3) (incl : All (· ∈ B) N) :
    ∃ π G, Selective s h w π G P B N R S f := by
  obtain ⟨a,b,z⟩ := two_more l len
  let label : Lane → BForm
    | .first => a
    | .second => b
    | .last => f
  have hit (g : BForm) (p : g ∈ B) : ∃ i, label i=g := by
    rcases z _ p with rfl|rfl|rfl
    · exact ⟨.first,rfl⟩
    · exact ⟨.second,rfl⟩
    exact ⟨.last,rfl⟩
  let target := fun (t : Nat) (i : Lane) => (pick w Tmem t root (some (label i))).choose
  have good (t : Nat) (i : Lane) : Good T w t root (some (label i)) (target t i) :=
    (pick w Tmem t root (some (label i))).choose_spec
  let F := fun t i => (D.ready t i (target t i)).choose
  have side (t : Nat) (i : Lane) : Place s h w (F t i) (useList P R i) (useList N S i)
      t (D.point t i) (target t i) := (D.ready t i (target t i)).choose_spec
  let π := fun x => (date s h x).elim root (fun t => F t (D.id t x) x)
  let G := fun x => ∃ t, Leaves s h x t ∧ D.id t x=Lane.last
  have start : π h=root := by dsimp only [π];rw [date_self m];rfl
  have off (x : H) (t : Nat) (j : Leaves s h x t) : π x=F t (D.id t x) x := by
    dsimp only [π];rw [date_of m j];rfl
  have sequel (x : H) (j t : Nat) (l : Leaves s h x j) (lt : j<t)
      (y : H) (q : s t x y) : π y=F j (D.id j x) y := by
    rw [off _ _ (shares m l lt q),D.same _ x y (earlier m q lt)]
  have stem (t : Nat) (x : H) (q : s t h x) : T t root (π x) := by
    by_cases o : ∃ j, Leaves s h x j
    · obtain ⟨j,r⟩ := o
      have l : t≤j := Nat.le_of_not_gt (fun a => r.2 (earlier m q a))
      rw [off _ _ r]
      exact earlier Tmem ((Tmem.eqv _).trans (good _ _).1
        ((side j (D.id j x)).range x (earlier m q (Nat.zero_le _)))) l
    dsimp only [π,date]
    rw [dif_neg o]
    exact (Tmem.eqv _).refl _
  have branch (t : Nat) (x y : H) (u : Leaves s h x t) (q : s (t+1) x y) (g : G y) :
      D.id t x=Lane.last := by
    obtain ⟨j,p,r⟩ := g
    rw [D.same _ x y q,leaves_eq m (shares m u (Nat.lt_succ_self _) q) p,r]
  refine ⟨π,G,start,fun ⟨_,e,_⟩ => e.2 ((m.eqv _).refl _),?_,?_⟩
  · intro t x e y q g k allowed
    by_cases r : s t h x
    · have st := (Tmem.eqv _).trans ((Tmem.eqv _).symm (stem t x r))
        (stem t y ((m.eqv _).trans r q))
      exact equal Tmem st _ _
    obtain ⟨j,p,r'⟩ := left e r
    have h' : g ∈ useList P R (D.id j x) := by
      rw [useList]
      split
      · next w => exact allowed ⟨j,r',w⟩
      exact k.resolve_right fun eq => r (eq.symm ▸ (m.eqv _).refl _)
    rw [off _ _ r',sequel x j t r' p y q]
    exact (side j (D.id j x)).pos t p x e y q g h'
  intro t x e g k allowed fail
  by_cases r : s t h x
  · obtain ⟨i,o⟩ := hit g (k.elim (incl g) And.right)
    obtain ⟨d,eq⟩ := D.here t i
    obtain ⟨y,q,c⟩ := (side t i).entry
    have j := sequel _ t (t+1) d (Nat.lt_succ_self _) y q
    rw [eq,c] at j
    refine ⟨y,(m.eqv _).trans ((m.eqv _).symm r)
      ((m.eqv _).trans d.1 (m.back _ _ _ q)),?_,?_⟩
    · rw [j]
      exact fun p => fail ((equal Tmem (stem t x r) g w).mp
        ((good t i).2.2 g (congrArg some o) p))
    intro gy
    have i' := eq.symm.trans (branch _ _ _ d q gy)
    exact .inr (o.symm.trans (congrArg label i'))
  obtain ⟨j,p,d⟩ := left e r
  have k' : g ∈ useList N S (D.id j x) := by
    rw [useList]
    split
    · next w => exact allowed ⟨j,d,w⟩
    exact k.resolve_right fun p' => r (p'.1.symm ▸ (m.eqv _).refl _)
  rw [off _ _ d] at fail
  obtain ⟨y,q,c⟩ := (side j (D.id j x)).neg t p x e g k' fail
  refine ⟨y,q,?_,fun gy => .inl ⟨j,d,branch _ _ _ d (earlier m q p) gy⟩⟩
  rw [sequel x j t d p y q];exact c

end Foundations.Higher
