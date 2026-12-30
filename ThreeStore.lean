import ThreeProbeBase
set_option autoImplicit false
namespace Foundations.ThreeStore
open Recall BinaryTree ThreeProbe
variable {H : Type} {x y : Path} {t i j : Nat}

def line : Path := fun _ => false
noncomputable def cap (x : Path) : Nat → Nat
  | 0 => 1
  | n+1 => @ite Nat (through n line x) (Classical.propDecidable _) (cap x n+2) (cap x n)

theorem inc (x : Path) (n : Nat) : cap x n≤cap x (n+1) := by
  rw [cap];split <;> omega

theorem mono (x : Path) (a : i≤j) : cap x i≤cap x j := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ h => exact Nat.le_trans h (inc _ _)

theorem positive (x : Path) (n : Nat) : 0<cap x n := mono x (i:=0) (Nat.zero_le n)

theorem main_iff (e : through t x y) : through t line x ↔ through t line y :=
  ⟨fun a => (prefix_mem.eqv _).trans a e,fun a => (prefix_mem.eqv _).trans a ((prefix_mem.eqv _).symm e)⟩

theorem cap_eq (e : through t x y) : cap x (t+1)=cap y (t+1) := by
  induction t with
  | zero => rw [cap,cap.eq_2 y,propext (main_iff e)];rfl
  | succ n ih =>
    rw [cap,cap.eq_2 y (n+1),ih (prefix_mem.back _ _ _ e)]
    rw [propext (main_iff e)]

theorem small (x : Path) (n : Nat) : cap x n≤1+2*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cap];split <;> omega

structure Name where
  bits : Path
  slot : Nat
  finite : ∃ n, ∀ i, n≤i → bits i=false
  fits : ∃ n, slot<cap bits n

def base : Name := ⟨line,0,⟨0,fun _ _ => rfl⟩,⟨0,Nat.lt_succ_self 0⟩⟩
def U : Slice Name := fun n a b => through n a.bits b.bits
theorem mem : Memory U := Sample.memory prefix_mem Name.bits

theorem binary : Binary U := by
  intro t a b c u v
  have z (x y : Name) (e : U t x y) (w : x.bits t=y.bits t) : U (t+1) x y := by
    intro i l
    by_cases d : i=t
    · subst i;exact w
    exact e _ (by omega)
  by_cases d : a.bits t=b.bits t
  · exact .inl (z _ _ u d)
  by_cases g : a.bits t=c.bits t
  · exact .inr (.inl (z _ _ v g))
  refine .inr (.inr (z _ _ ((mem.eqv t).trans ((mem.eqv t).symm u) v) ?_))
  cases e : a.bits t <;> cases f : b.bits t <;> cases h : c.bits t <;> simp_all

theorem limit (k : Nat) : Bound U base k (1+2*(k+1)) := by
  let N := 1+2*(k+1)
  have g (a : Name) (d : FibExt.Leaves U base a k) (n : Nat) : cap a.bits n ≤ N := by
    induction n with
    | zero => dsimp [N];rw [cap];omega
    | succ n ih =>
      by_cases e : n≤k
      · exact Nat.le_trans (small _ _) (by dsimp [N];omega)
      have b : ¬through n line a.bits := fun u => d.2 (fun i l => u i (by omega))
      rw [cap,if_neg b];exact ih
  have p (a : Name) (d : FibExt.Leaves U base a k) : a.slot<N := by
    obtain ⟨n,l⟩ := a.fits
    exact Nat.lt_of_lt_of_le l (g _ d n)
  refine ⟨fun a => ⟨a.slot%N,Nat.mod_lt _ (by dsimp [N];omega)⟩,fun a b u v e w => ?_⟩
  have q : a.slot%N=b.slot%N := congrArg Fin.val w
  rw [Nat.mod_eq_of_lt (p _ u),Nat.mod_eq_of_lt (p _ v)] at q
  have z : a.bits=b.bits := funext fun i => e (i+1) i (Nat.lt_succ_self _)
  cases a;cases b;simp_all

def pad (x : Path) (n : Nat) (b : Bool) : Path :=
  fun j => if j<n then x j else if j=n then b else false

theorem before (x : Path) (n : Nat) (b : Bool) : through n x (pad x n b) :=
  fun _ z => (if_pos z).symm

theorem bit (x : Path) (n : Nat) (b : Bool) : pad x n b n=b := by simp [pad]

theorem after (x : Path) (n : Nat) (b : Bool) (i : Nat) (l : n<i) :
    pad x n b i=false := by simp [pad,show ¬i<n by omega,show i≠n by omega]

theorem rich : FibExt.Many U base := by
  intro x _ n L
  have h (l : List Name) : ∃ t, n≤t ∧ ∀ a ∈ l, ∀ j, t≤j → a.bits j=false := by
    induction l with
    | nil => exact ⟨n,Nat.le_refl _,fun _ e => by cases e⟩
    | cons a l ih =>
      obtain ⟨k,u,v⟩ := ih
      obtain ⟨m,w⟩ := a.finite
      refine ⟨k+m,by omega,fun b e j d => ?_⟩
      cases e with
      | head => exact w j (by omega)
      | tail _ e => exact v _ e j (by omega)
  obtain ⟨t,u,v⟩ := h L
  let y : Name := ⟨pad x.bits t true,0,⟨t+1,after _ _ _⟩,⟨0,positive ..⟩⟩
  refine ⟨y,fun i l => before _ _ _ i (Nat.lt_of_lt_of_le l u),fun b => ?_⟩
  have w := v y b t (Nat.le_refl _)
  simp [y,pad] at w

theorem strict : LinearSplit.Strict U base := by
  intro t
  let y : Name := ⟨pad line t true,0,⟨t+1,after _ _ _⟩,⟨0,positive ..⟩⟩
  refine ⟨y,before _ _ _,fun e => ?_⟩
  have w := e t (Nat.lt_succ_self _)
  simp [base,y,pad,line] at w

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
      let y : Name := ⟨pad x.bits j true,0,⟨j+1,after _ _ _⟩,⟨0,positive ..⟩⟩
      apply z y (before _ _ _)
      refine ⟨⟨Nat.zero_lt_succ _,bit ..⟩,(Blocks.glob ..).mpr ?_⟩
      intro k l
      change ¬ (0<k ∧ pad x.bits j true (k-1)=true)
      simp [after _ _ _ _ (show j<k-1 by omega)]
end Foundations.ThreeStore
