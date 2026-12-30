import PyramidBank
set_option autoImplicit false
namespace Foundations.PyramidStore
open Recall Classical
open QuadStore (divide Divide)
variable {width : Nat}
variable {H : Type} {x y : (Path width)} {t i j : Nat}
variable (D : Task width H)

def settled (x : (Name width)) (a : H) :=
  ∃ n, ∀ k, n≤k → bank D x.bits k x.slot=a

noncomputable def read (x : (Name width)) :=
  if e : ∃ a, settled D x a then e.choose else bank D x.bits x.finite.choose 0

theorem value {x : (Name width)} {a : H} (b : settled D x a) : read D x=a := by
  have e : ∃ a, settled D x a := ⟨a,b⟩
  rw [read,dif_pos e]
  obtain ⟨n,k⟩ := b
  obtain ⟨m,l⟩ := e.choose_spec
  exact (l (m+n) (by omega)).symm.trans (k _ (by omega))

theorem initial : read D (base width)=D.start := value _ ⟨0,fun k _ => main D k⟩

theorem follow (j t : Nat) (x : (Path width)) (l : j<cap x t) :
    ∃ y : (Name width), through t x y.bits ∧ read D y=bank D x t j := by
  induction j using Nat.strongInductionOn generalizing t x with
  | ind j ih =>
    let z := pad x t 0
    have b : through t x z := before _ _ _
    have r : j<cap z t := (prior b) ▸ l
    by_cases d : ∀ n, t≤n → bank D z n j=bank D x t j
    · let y : (Name width) := ⟨z,j,⟨t+1,after _ _ _⟩,⟨t,r⟩⟩
      exact ⟨y,b,value D ⟨t,d⟩⟩
    apply Classical.byContradiction
    intro w
    apply d
    intro n e
    induction e with
    | refl => exact congrFun (bank_eq D b).symm _
    | @step n p u =>
      have a := Nat.lt_of_lt_of_le r (mono z p)
      have c : pool D n z (bank D z n) j=bank D x t j :=
        (if_pos a).trans u
      have v := (spec D z n).keep j (by have c := inc z n;omega)
      rcases v with ⟨_,v⟩|⟨d,k,_,g,h⟩
      · have un : z n=0 := by simp [z,pad,Nat.not_lt_of_le p]
        change out D z n (z n) j=_
        rw [un,v,c]
      · let q := pad z n d
        have eq : cap z (n+1)=cap q (n+1) := cap_eq (before _ _ _)
        have i : k<cap q (n+1) := by rw [←eq];exact Nat.lt_of_lt_of_le (Nat.lt_trans g a) (inc _ _)
        obtain ⟨y,m,f⟩ := ih k g (n+1) q i
        apply False.elim
        apply w
        refine ⟨y,fun i a => (b i a).trans (((before z n d) i (Nat.lt_of_lt_of_le a p)).trans
          (m i (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le a p)))),f.trans ?_⟩
        exact (congrFun (arrive D z n d) k).trans (h.trans c)

theorem at_child (x : (Path width)) (n : Nat) (b : Fin (width+1)) (i : Nat) (z : i<cap x (n+1)) :
    ∃ y : (Name width), through n x y.bits ∧ read D y=out D x n b i := by
  have e := before x n b
  obtain ⟨y,d,r⟩ := follow D i (n+1) (pad x n b) (by rw [←cap_eq e];exact z)
  exact ⟨y,((prefix_mem width).eqv n).trans e ((prefix_mem width).back _ _ _ d),
    r.trans (congrFun (arrive D x n b) _)⟩

theorem enter (x : (Path width)) (n j : Nat) (e : j<cap x (n+1)+width) :
    ∃ y : (Name width), through n x y.bits ∧ read D y=pool D n x (bank D x n) j := by
  rcases (spec D x n).keep j e with ⟨b,d⟩|⟨v,k,r,_,d⟩
  · obtain ⟨y,g,t⟩ := at_child D x n 0 j b
    exact ⟨y,g,t.trans d⟩
  obtain ⟨y,g,t⟩ := at_child D x n v k r
  exact ⟨y,g,t.trans d⟩

theorem add (x : (Name width)) (n i : Nat) (l : i<width) :
    ∃ y, (U width) n x y ∧ read D y=D.ask n (bank D x.bits n 0) i := by
  obtain ⟨y,f,d⟩ := enter D x.bits n (cap x.bits (n+1)+i) (by omega)
  have u := inc x.bits n
  refine ⟨y,f,d.trans ?_⟩
  rw [pool,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem take (n i : Nat) (l : i<width+1) :
    ∃ y, (U width) n (base width) y ∧ read D y=D.top n i := by
  have h : cap (line width) (n+1)=cap (line width) n+(width+1) := by
    rw [cap,if_pos (((prefix_mem width).eqv _).refl _)]
  obtain ⟨y,f,d⟩ := enter D (line width) n (cap (line width) n+i) (by omega)
  refine ⟨y,f,d.trans ?_⟩
  rw [pool,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

structure Sound : Prop where
  inner : ∀ t a k i, i≤t → D.col i (D.ask t a k)=D.col i a
  outer : ∀ t k i, i≤t → D.col i (D.top t k)=D.col i D.start

theorem history (d : Sound D) (x : (Path width)) (n j : Nat) (l : j<cap x n) :
    ∀ t, t≤n → D.col t (bank D x n j)=D.col t (bank D x t 0) := by
  induction n generalizing j with
  | zero => intro t e;rw [Nat.eq_zero_of_le_zero e];rfl
  | succ n ih =>
    intro t e
    change D.col t (out D x n (x n) j)=_
    by_cases z : t=n+1
    · subst t;exact (spec D x n).homogeneous _ j
    have a : t≤n := by omega
    obtain ⟨k,_,b⟩ := (spec D x n).source (x n) j
    rw [b,pool]
    split
    · next u => exact ih k u t a
    next u =>
      split
      · next g =>
          have w : through n (line width) x := by
            apply Classical.byContradiction
            intro w
            rw [cap,if_neg w] at g;exact u g
          have m : bank D x t 0=D.start :=
            (congrFun (bank_eq D (show through t x (line width) from
              fun i o => (w i (by omega)).symm)) 0).trans (main D t)
          rw [m]
          exact d.outer _ _ _ a
      rw [d.inner _ _ _ _ a]
      exact ih 0 (positive ..) t a

theorem read_correct (d : Sound D) (x : (Name width)) (t : Nat) :
    D.col t (read D x)=D.col t (bank D x.bits t 0) := by
  unfold read
  split
  · next z =>
      obtain ⟨n,b⟩ := z.choose_spec
      obtain ⟨k,u⟩ := x.fits
      rw [←b (k+t+n) (by omega)]
      exact history D d _ _ _ (Nat.lt_of_lt_of_le u (mono _ (by omega))) _ (by omega)
  · let n := x.finite.choose
    have p (j : Nat) (b : n≤j) : bank D x.bits j 0=bank D x.bits n 0 := by
      induction b with
      | refl => rfl
      | @step k l ih => exact (zero D _ k (x.finite.choose_spec _ l)).trans ih
    rw [←p (t+n) (by omega)]
    exact history D d _ _ _ (positive ..) _ (by omega)
end Foundations.PyramidStore
