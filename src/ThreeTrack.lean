import ThreeDivide
set_option autoImplicit false
namespace Foundations.ThreeStore
open Recall BinaryTree Classical
variable {H : Type} {x y : Path} {t i j : Nat}
variable (D : Task H)

def settled (x : Name) (a : H) :=
  ∃ n, ∀ k, n≤k → bank D x.bits k x.slot=a

noncomputable def read (x : Name) :=
  if e : ∃ a, settled D x a then e.choose else bank D x.bits x.finite.choose 0

theorem value {x : Name} {a : H} (b : settled D x a) : read D x=a := by
  have e : ∃ a, settled D x a := ⟨a,b⟩
  rw [read,dif_pos e]
  obtain ⟨n,k⟩ := b
  obtain ⟨m,l⟩ := e.choose_spec
  exact (l (m+n) (by omega)).symm.trans (k _ (by omega))

theorem initial : read D base=D.start := value _ ⟨0,fun k _ => main D k⟩

theorem follow (j t : Nat) (x : Path) (l : j<cap x t) :
    ∃ y : Name, through t x y.bits ∧ read D y=bank D x t j := by
  induction j using Nat.strongInductionOn generalizing t x with
  | ind j ih =>
    let z := pad x t false
    have b : through t x z := before _ _ _
    have r : j<cap z t := (prior b) ▸ l
    by_cases d : ∀ n, t≤n → bank D z n j=bank D x t j
    · let y : Name := ⟨z,j,⟨t+1,after _ _ _⟩,⟨t,r⟩⟩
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
      have v := (spec D z n).keep j (Nat.lt_of_lt_of_le a (inc z n))
      rcases v with v|⟨k,g,h⟩
      · have un : z n=false := by simp [z,pad,Nat.not_lt_of_le p]
        change out D z n (z n) j=_
        rw [un,v,c]
      · let q := pad z n true
        have eq : cap z (n+1)=cap q (n+1) := cap_eq (before _ _ _)
        have i : k<cap q (n+1) := by rw [←eq];exact Nat.lt_of_lt_of_le (Nat.lt_trans g a) (inc _ _)
        obtain ⟨y,m,f⟩ := ih k g (n+1) q i
        apply False.elim
        apply w
        refine ⟨y,fun i a => (b i a).trans (((before z n true) i (Nat.lt_of_lt_of_le a p)).trans
          (m i (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le a p)))),f.trans ?_⟩
        exact (congrFun (arrive D z n true) k).trans (h.trans c)

theorem at_child (x : Path) (n : Nat) (b : Bool) (i : Nat) (z : i<cap x (n+1)) :
    ∃ y : Name, through n x y.bits ∧ read D y=out D x n b i := by
  have e := before x n b
  obtain ⟨y,d,r⟩ := follow D i (n+1) (pad x n b) (by rw [←cap_eq e];exact z)
  exact ⟨y,(prefix_mem.eqv n).trans e (prefix_mem.back _ _ _ d),
    r.trans (congrFun (arrive D x n b) _)⟩

theorem add (x : Name) (n : Nat) :
    ∃ y, U n x y ∧ read D y=D.ask n (bank D x.bits n 0) := by
  obtain ⟨b,i,z,q⟩ := (spec D x.bits n).insert
  obtain ⟨y,a,r⟩ := at_child D x.bits n b i z
  exact ⟨y,a,r.trans q⟩

theorem enter (n j : Nat) (e : j<cap line n+2) :
    ∃ y, U n base y ∧ read D y=pool D n line (bank D line n) j := by
  have b : j<cap line (n+1) := by rw [cap,if_pos ((prefix_mem.eqv _).refl _)];exact e
  rcases (spec D line n).keep j b with d|⟨k,r,d⟩
  · obtain ⟨y,g,t⟩ := at_child D line n false j b
    exact ⟨y,g,t.trans d⟩
  · obtain ⟨y,g,t⟩ := at_child D line n true k (Nat.lt_trans r b)
    exact ⟨y,g,t.trans d⟩

theorem enter₁ (n : Nat) : ∃ y, U n base y ∧ read D y=D.first n := by
  obtain ⟨y,f,d⟩ := enter D n (cap line n) (by omega)
  exact ⟨y,f,d.trans (by simp [pool])⟩
theorem enter₂ (n : Nat) : ∃ y, U n base y ∧ read D y=D.second n := by
  obtain ⟨y,f,d⟩ := enter D n (cap line n+1) (by omega)
  exact ⟨y,f,d.trans (by rw [pool,if_neg (by omega),if_neg (by omega)])⟩

structure Sound : Prop where
  inner : ∀ t a i, i≤t → D.col i (D.ask t a)=D.col i a
  l : ∀ t i, i≤t → D.col i (D.first t)=D.col i D.start
  r : ∀ t i, i≤t → D.col i (D.second t)=D.col i D.start

theorem history (d : Sound D) (x : Path) (n j : Nat) (l : j<cap x n) :
    ∀ t, t≤n → D.col t (bank D x n j)=D.col t (bank D x t 0) := by
  induction n generalizing j with
  | zero => intro t e;rw [Nat.eq_zero_of_le_zero e];rfl
  | succ n ih =>
    intro t e
    change D.col t (out D x n (x n) j)=_
    by_cases z : t=n+1
    · subst t;exact (spec D x n).homogeneous _ j l
    have a : t≤n := by omega
    rcases (spec D x n).source (x n) j l with b|⟨k,g,b⟩
    · rw [b,d.inner _ _ _ a];exact ih 0 (positive ..) t a
    rw [b,pool]
    split
    · next u => exact ih k u t a
    next u =>
      have w : through n line x := by
        apply Classical.byContradiction
        intro w
        rw [cap,if_neg w] at g;exact u g
      have m : bank D x t 0=D.start :=
        (congrFun (bank_eq D (show through t x line from
          fun i o => (w i (by omega)).symm)) 0).trans (main D t)
      rw [m]
      split
      · exact d.l _ _ a
      · exact d.r _ _ a

theorem read_correct (d : Sound D) (x : Name) (t : Nat) :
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
end Foundations.ThreeStore
