import HigherSlots
/-!
# Assembly with one additional exit

Use one option value per marked exit and none for the exit with reduced
obligations. Departures outside the chosen set may use the latter map too.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
open FibExt (Leaves date date_self date_of shares leaves_eq left)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N B R S : List BForm} {n t k : Nat} {a f : BForm}

def chooseList (A C : List BForm) (i : Option (Fin k)) := if i=none then C else A

structure Layout (s : Slice H) (h : H) (w : Val Tree) (P N R S : List BForm) (k : Nat) where
  id : Nat → H → Option (Fin k)
  point : Nat → Option (Fin k) → H
  same : ∀ t x y, s (t+1) x y → id t x=id t y
  here : ∀ t i, Leaves s h (point t i) t ∧ id t (point t i)=i
  ready : ∀ t i, Available s h w (chooseList P R i) (chooseList N S i) t (point t i)

theorem layout (m : Memory s) (u : Exits s h (k+1))
    (e : Enough s h w P N k) (b : Fill s h w R S) : Nonempty (Layout s h w P N R S k) := by
  let X := fun t => (e t).choose
  let Z := fun t => (spare m u t (X t)).choose
  have p (t : Nat) : (∀ i, Leaves s h (X t i) t) ∧ (∀ i j, s (t+1) (X t i) (X t j) → i=j) ∧
      ∀ i, Available s h w P N t (X t i) := (e t).choose_spec
  have q (t : Nat) : Leaves s h (Z t) t ∧ ∀ i, ¬s (t+1) (X t i) (Z t) :=
    (spare m u t (X t)).choose_spec
  let tag := fun t x => if z : ∃ i, s (t+1) (X t i) x then some z.choose else none
  have unique (t x i) (a : s (t+1) (X t i) x) : tag t x=some i := by
    have z : ∃ i, s (t+1) (X t i) x := ⟨i,a⟩
    dsimp only [tag];rw [dif_pos z]
    exact congrArg some ((p t).2.1 _ _ ((m.eqv _).trans z.choose_spec ((m.eqv _).symm a)))
  let pos := fun t (i : Option (Fin k)) => i.elim (Z t) (X t)
  refine ⟨tag,pos,?_,?_,?_⟩
  · intro t x y l
    by_cases z : ∃ i, s (t+1) (X t i) x
    · obtain ⟨i,g⟩ := z
      exact (unique t _ i g).trans (unique t _ i ((m.eqv _).trans g l)).symm
    have c : ¬∃ i, s (t+1) (X t i) y :=
      fun ⟨i,g⟩ => z ⟨i,(m.eqv _).trans g ((m.eqv _).symm l)⟩
    dsimp only [tag];rw [dif_neg z,dif_neg c]
  · rintro t (_|i)
    · have c : ¬∃ i, s (t+1) (X t i) (Z t) := fun ⟨i,g⟩ => (q t).2 i g
      exact ⟨(q t).1,dif_neg c⟩
    exact ⟨(p t).1 i,unique t _ i ((m.eqv _).refl _)⟩
  · rintro t (_|i)
    · exact available m b (q t).1
    exact (p t).2.2 i

theorem labels (l : f∈B) (b : B.length≤k+1) :
    ∃ label : Option (Fin k) → BForm, label none=f ∧ ∀ g∈B, ∃ i, label i=g := by
  have rem : ∃ L : List BForm, L.length+1=B.length ∧ All (fun g => g ∈ L ∨ g=f) B := by
    clear b
    induction l with
    | head => exact ⟨_,rfl,fun _ d => (List.mem_cons.mp d).symm⟩
    | @tail a j _ ih =>
      obtain ⟨L,q,w⟩ := ih
      refine ⟨a::L,by simp only [List.length_cons];omega,fun g p => ?_⟩
      rcases List.mem_cons.mp p with rfl|h
      · exact .inl (.head _)
      exact (w g h).imp_left (List.Mem.tail _)
  obtain ⟨L,q,w⟩ := rem
  let lab := fun i : Option (Fin k) => i.elim f (fun j => L.getD j.val f)
  refine ⟨lab,rfl,fun g p => ?_⟩
  rcases w g p with h|rfl
  · obtain ⟨i,d⟩ := List.mem_iff_get.mp h
    exact ⟨some ⟨i.val,by omega⟩,by simp [lab,List.getD,List.get?_eq_get i.isLt,d]⟩
  exact ⟨none,rfl⟩

theorem join_many (m : Memory s) (D : Layout s h w P N R S k)
    (l : f∈B) (len : B.length≤k+1) (incl : All (· ∈ B) N) :
    ∃ π G, Selective s h w π G P B N R S f := by
  obtain ⟨label,last,hit⟩ := labels l len
  let target := fun (t : Nat) (i : Option (Fin k)) => (pick w Tmem t root (some (label i))).choose
  have good (t : Nat) (i : Option (Fin k)) : Good T w t root (some (label i)) (target t i) :=
    (pick w Tmem t root (some (label i))).choose_spec
  let F := fun t i => (D.ready t i (target t i)).choose
  have side (t : Nat) (i : Option (Fin k)) : Place s h w (F t i) (chooseList P R i) (chooseList N S i)
      t (D.point t i) (target t i) := (D.ready t i (target t i)).choose_spec
  let π := fun x => (date s h x).elim root (fun t => F t (D.id t x) x)
  let G := fun x => ∃ t, Leaves s h x t ∧ D.id t x=none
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
      D.id t x=none := by
    obtain ⟨j,p,r⟩ := g
    rw [D.same _ x y q,leaves_eq m (shares m u (Nat.lt_succ_self _) q) p,r]
  refine ⟨π,G,start,fun ⟨_,e,_⟩ => e.2 ((m.eqv _).refl _),?_,?_⟩
  · intro t x e y q g k allowed
    by_cases r : s t h x
    · have st := (Tmem.eqv _).trans ((Tmem.eqv _).symm (stem t x r))
        (stem t y ((m.eqv _).trans r q))
      exact equal Tmem st _ _
    obtain ⟨j,p,r'⟩ := left e r
    have h' : g ∈ chooseList P R (D.id j x) := by
      rw [chooseList]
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
    exact .inr (o.symm.trans ((congrArg label i').trans last))
  obtain ⟨j,p,d⟩ := left e r
  have k' : g ∈ chooseList N S (D.id j x) := by
    rw [chooseList]
    split
    · next w => exact allowed ⟨j,d,w⟩
    exact k.resolve_right fun p' => r (p'.1.symm ▸ (m.eqv _).refl _)
  rw [off _ _ d] at fail
  obtain ⟨y,q,c⟩ := (side j (D.id j x)).neg t p x e g k' fail
  refine ⟨y,q,?_,fun gy => .inl ⟨j,d,branch _ _ _ d (earlier m q p) gy⟩⟩
  rw [sequel x j t d p y q];exact c

end Foundations.Higher
