import TightRelease
set_option autoImplicit false
namespace Foundations.Tight.Exact
open Recall BinaryTree Classical
open ThreeStore (line pad before bit after)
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

theorem follow (d : Sound D) (u : Passive D ∨ Locked D)
    (j t : Nat) (x : Path) (l : j<cap x t) :
    ∃ y : Name, through t x y.bits ∧ read D y=bank D x t j := by
  induction j using Nat.strongInductionOn generalizing t x with
  | ind j ih =>
    let z := pad x t false
    have b : through t x z := before _ _ _
    have a : j<cap z t := (prior b) ▸ l
    have left (n : Nat) (p : t≤n) : z n=false := by simp [z,ThreeStore.pad,Nat.not_lt_of_le p]
    apply Classical.byContradiction
    intro no
    have lower (n : Nat) (p : t≤n) (c : bank D z n j=bank D x t j) :
        ¬ Below (out D z n) j (bank D z n j) := by
      rintro ⟨e,k,g,h⟩
      let q := pad z n e
      have eq : cap z (n+1)=cap q (n+1) := cap_eq (before _ _ _)
      have i : k<cap q (n+1) := by
        rw [←eq]
        exact Nat.lt_of_lt_of_le (Nat.lt_trans g a) (mono _ (by omega))
      obtain ⟨y,m,f⟩ := ih k g (n+1) q i
      apply no
      refine ⟨y,fun i a => (b i a).trans (((before z n e) i (Nat.lt_of_lt_of_le a p)).trans
        (m i (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le a p)))),f.trans ?_⟩
      exact (congrFun (arrive D z n e) k).trans (h.trans c)
    have stable (n : Nat) (p : t≤n) : bank D z n j=bank D x t j := by
      induction p with
      | refl => exact congrFun (bank_eq D b).symm _
      | @step n p v =>
        have r := Nat.lt_of_lt_of_le a (mono z p)
        have g := inc z n
        have keep := (spec D z n).keep j (by omega)
        rw [pool,if_pos r] at keep
        change out D z n (z n) j=_
        rw [left _ p,keep.resolve_right (lower _ p v),v]
    by_cases h : ∃ n, j+1<cap z n
    · let y : Name := ⟨z,j,⟨t+1,after _ _ _⟩,h⟩
      exact no ⟨y,b,value D ⟨t,stable⟩⟩
    have sat (n : Nat) (p : t≤n) : cap z n=j+1 := by
      have w := Nat.lt_of_lt_of_le a (mono z p)
      have v : ¬j+1<cap z n := fun z => h ⟨n,z⟩
      omega
    have v : ¬through t line z := by
      intro e
      have g := sat (t+1) (Nat.le_succ t)
      rw [cap,if_pos e] at g
      have := sat t (Nat.le_refl _)
      omega
    have full : Full D z (t+2) := by
      intro m
      have jpos : 0<j := by
        have w := two z (t+1)
        rw [sat _ (by omega)] at w
        omega
      rw [sat (t+2) (by omega),Nat.add_sub_cancel] at m
      obtain ⟨y,e,w⟩ := ih 0 jpos (t+2) z (positive ..)
      exact no ⟨y,fun i l => (b _ l).trans (e _ (by omega)),
        w.trans (m.symm.trans (stable _ (by omega)))⟩
    have r : cap z t-1=j := by rw [sat t (Nat.le_refl _),Nat.add_sub_cancel]
    have m : bank D z (t+1) (cap z t-1)=bank D z t (cap z t-1) := by
      rw [r,stable _ (by omega),stable _ (by omega)]
    have g := release D d u v full (left _ (Nat.le_refl _)) m
    rw [r] at g
    exact lower t (Nat.le_refl _) (stable _ (Nat.le_refl _)) g

theorem at_child (d : Sound D) (u : Passive D ∨ Locked D)
    (x : Path) (n : Nat) (b : Bool) (i : Nat) (z : i<cap x (n+1)) :
    ∃ y : Name, through n x y.bits ∧ read D y=out D x n b i := by
  have e := before x n b
  obtain ⟨y,d,r⟩ := follow D d u i (n+1) (pad x n b) (by rw [←cap_eq e];exact z)
  exact ⟨y,(prefix_mem.eqv n).trans e (prefix_mem.back _ _ _ d),
    r.trans (congrFun (arrive D x n b) _)⟩

theorem add (d : Sound D) (u : Passive D ∨ Locked D)
    (x : Name) (n : Nat) :
    ∃ y, U n x y ∧ read D y=D.ask n (bank D x.bits n 0) := by
  obtain ⟨b,i,z,q⟩ := (spec D x.bits n).insert
  obtain ⟨y,a,r⟩ := at_child D d u x.bits n b i (by have := two x.bits n;omega)
  exact ⟨y,a,r.trans q⟩

theorem enter (d : Sound D) (u : Passive D ∨ Locked D)
    (n j : Nat) (e : j<cap line n+1) :
    ∃ y, U n base y ∧ read D y=pool D n line (bank D line n) j := by
  have b : j<cap line (n+1) := by rw [cap,if_pos ((prefix_mem.eqv _).refl _)];exact e
  rcases (spec D line n).keep j (by omega) with h|⟨e,k,r,h⟩
  · obtain ⟨y,g,t⟩ := at_child D d u line n false j b
    exact ⟨y,g,t.trans h⟩
  · obtain ⟨y,g,t⟩ := at_child D d u line n e k (Nat.lt_trans r b)
    exact ⟨y,g,t.trans h⟩

theorem enter₁ (d : Sound D) (u : Passive D ∨ Locked D)
    (n : Nat) : ∃ y, U n base y ∧ read D y=D.first n := by
  obtain ⟨y,f,d⟩ := enter D d u n (cap line n) (by omega)
  exact ⟨y,f,d.trans (by simp [pool])⟩

theorem read_correct (d : Sound D) (x : Name) (t : Nat) :
    D.col t (read D x)=D.col t (bank D x.bits t 0) := by
  unfold read
  split
  · next z =>
      obtain ⟨n,b⟩ := z.choose_spec
      obtain ⟨k,u⟩ := x.fits
      rw [←b (k+t+n) (by omega)]
      exact history D d _ _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt u) (mono _ (by omega))) _ (by omega)
  · let n := x.finite.choose
    have p (j : Nat) (b : n≤j) : bank D x.bits j 0=bank D x.bits n 0 := by
      induction b with
      | refl => rfl
      | @step k l ih => exact (zero D _ k (x.finite.choose_spec _ l)).trans ih
    rw [←p (t+n) (by omega)]
    exact history D d _ _ _ (positive ..) _ (by omega)
end Foundations.Tight.Exact
