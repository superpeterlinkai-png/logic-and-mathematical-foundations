import TightDivide
set_option autoImplicit false
namespace Foundations.Tight.Exact
open Recall BinaryTree ThreeProbe
open ThreeStore (line pad before bit after)
variable {H : Type} {x y : Path} {t i j : Nat}

theorem first_cap (x : Path) : 1<cap x 1 := by
  rw [cap,if_pos (show through 0 line x from fun _ l => by omega)]
  exact Nat.lt_succ_self _

theorem two (x : Path) (n : Nat) : 1<cap x (n+1) :=
  Nat.lt_of_lt_of_le (first_cap x) (mono x (Nat.succ_pos n))

structure Name where
  bits : Path
  slot : Nat
  finite : ∃ n, ∀ i, n≤i → bits i=false
  fits : ∃ n, slot+1<cap bits n

def base : Name := ⟨line,0,⟨0,fun _ _ => rfl⟩,⟨1,first_cap _⟩⟩
def U : Slice Name := fun n a b => through n a.bits b.bits
theorem mem : Memory U := Sample.memory prefix_mem Name.bits

def forget (x : Name) : ThreeStore.Name :=
  ⟨x.bits,0,x.finite,⟨0,ThreeStore.positive ..⟩⟩

theorem binary : Binary U :=
  fun t x y z => ThreeStore.binary t (forget x) (forget y) (forget z)

theorem slot_lt {a : Name} {k : Nat} (d : FibExt.Leaves U base a k) : a.slot<k+1 := by
  let N := k+1
  have g (a : Name) (d : FibExt.Leaves U base a k) (n : Nat) : cap a.bits n ≤ N+1 := by
    induction n with
    | zero => dsimp [N];rw [cap];omega
    | succ n ih =>
      by_cases e : n≤k
      · exact Nat.le_trans (small _ _) (by dsimp [N];omega)
      have b : ¬through n line a.bits := fun u => d.2 (fun i l => u i (by omega))
      rw [cap,if_neg b];exact ih
  obtain ⟨n,l⟩ := a.fits
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le l (g _ d n))

theorem limit (k : Nat) : Bound U base k (k+1) := by
  let N := k+1
  refine ⟨fun a => ⟨a.slot%N,Nat.mod_lt _ (by dsimp [N];omega)⟩,fun a b u v e w => ?_⟩
  have q : a.slot%N=b.slot%N := congrArg Fin.val w
  rw [Nat.mod_eq_of_lt (slot_lt u),Nat.mod_eq_of_lt (slot_lt v)] at q
  have z : a.bits=b.bits := funext fun i => e (i+1) i (Nat.lt_succ_self _)
  cases a;cases b;simp_all

theorem marked : ∃ v, dst U v ThreeSingle.probe 0 base := by
  let v : Val Name := fun _ j a => 0<j ∧ a.bits (j-1)=true
  refine ⟨v,(Blocks.glob ..).mpr ?_,?_⟩
  · intro n _;exact fun e => Bool.noConfusion e.2
  · intro x _
    obtain ⟨n,f⟩ := x.finite
    refine ⟨(Blocks.eventually ..).mpr ⟨n+1,Nat.zero_le _,(Blocks.glob ..).mpr ?_⟩,
      (Blocks.glob ..).mpr ?_⟩
    · intro j l
      change ¬ (0<j ∧ x.bits (j-1)=true)
      simp [f (j-1) (by omega)]
    intro j _
    refine ⟨(Blocks.imp ..).mpr ?_,?_⟩
    · intro e y p
      change 0<j ∧ x.bits (j-1)=true at e
      change 0<j ∧ y.bits (j-1)=true
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl _ e.1)
      | succ k => exact ⟨e.1,(p k (Nat.lt_succ_self _)).symm.trans e.2⟩
    · intro z
      let y : Name := ⟨pad x.bits j true,0,⟨j+1,after _ _ _⟩,⟨1,first_cap _⟩⟩
      apply z y (before _ _ _)
      refine ⟨⟨Nat.zero_lt_succ _,bit ..⟩,(Blocks.glob ..).mpr ?_⟩
      intro k l
      change ¬ (0<k ∧ pad x.bits j true (k-1)=true)
      simp [after _ _ _ _ (show j<k-1 by omega)]

variable (D : Task H)

noncomputable def act (N : Nat) (a : Nat → H) (b : H) (c : H → Bool) : Bool → Nat → H :=
  if e : 0<N-1 then (split_exists e a b c).choose else fun _ => a

noncomputable def bank (D : Task H) (x : Path) : Nat → Nat → H
  | 0 => fun _ => D.start
  | n+1 =>
    let a := bank D x n
    act (cap x (n+1)) (pool D n x a) (D.ask n (a 0)) (D.col (n+1)) (x n)

noncomputable def out (D : Task H) (x : Path) (n : Nat) :=
  act (cap x (n+1)) (pool D n x (bank D x n)) (D.ask n (bank D x n 0)) (D.col (n+1))

theorem spec (x : Path) (n : Nat) : Split (cap x (n+1)-1) (pool D n x (bank D x n))
    (D.ask n (bank D x n 0)) (D.col (n+1)) (out D x n) :=
  by
    unfold out act
    have e : 0<cap x (n+1)-1 := by have := two x n;omega
    rw [dif_pos e]
    exact (split_exists e ..).choose_spec

theorem bank_eq (e : through t x y) : bank D x t=bank D y t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have z := prefix_mem.back _ _ _ e
    change out D x n (x n)=out D y n (y n)
    rw [e n (Nat.lt_succ_self _)]
    have u : pool D n x (bank D x n)=pool D n y (bank D y n) := by
      funext j; simp only [pool,prior z,ih z]
    unfold out
    rw [u,ih z,cap_eq z]

theorem out_eq (e : through t x y) : out D x t=out D y t := by
  have u : pool D t x (bank D x t)=pool D t y (bank D y t) := by
    funext j;simp only [pool,prior e,bank_eq D e]
  unfold out
  rw [u,bank_eq D e,cap_eq e]

theorem arrive (x : Path) (t : Nat) (b : Bool) :
    bank D (pad x t b) (t+1)=out D x t b := by
  change out D (pad x t b) t (pad x t b t)=_
  rw [bit,←out_eq D (before x t b)]

theorem zero (x : Path) (n : Nat) (b : x n=false) :
    bank D x (n+1) 0=bank D x n 0 := by
  change out D x n (x n) 0=_
  rw [b,(spec D x n).zero]
  exact if_pos (positive x n)

theorem main (t : Nat) : bank D line t 0=D.start := by
  induction t with
  | zero => rfl
  | succ n ih => exact (zero D line n rfl).trans ih

theorem history (d : Sound D) (x : Path) (n j : Nat) (l : j<cap x n) :
    ∀ t, t≤n → D.col t (bank D x n j)=D.col t (bank D x t 0) := by
  induction n generalizing j with
  | zero => intro t e;rw [Nat.eq_zero_of_le_zero e];rfl
  | succ n ih =>
    intro t e
    change D.col t (out D x n (x n) j)=_
    by_cases z : t=n+1
    · subst t;exact (spec D x n).homogeneous _ j (by omega)
    have a : t≤n := by omega
    rcases (spec D x n).source (x n) j (by omega) with b|⟨k,g,b⟩
    · rw [b,d.inner _ _ _ a];exact ih 0 (positive ..) t a
    rw [b,pool]
    split
    · next u => exact ih k u t a
    next u =>
      have w : through n line x := by
        apply Classical.byContradiction
        intro w
        rw [cap,if_neg w] at g;have := positive x n;omega
      have m : bank D x t 0=D.start :=
        (congrFun (bank_eq D (show through t x line from
          fun i o => (w i (by omega)).symm)) 0).trans (main D t)
      rw [m]
      exact d.l _ _ a


end Foundations.Tight.Exact
