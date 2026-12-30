import HigherQuad
set_option autoImplicit false
namespace Foundations.QuadStore
open Recall ThreeProbe

abbrev Path := Nat → Fin 4
def through : Slice Path := fun n x y => ∀ i, i<n → x i=y i

theorem prefix_mem : Memory through :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun p _ b => (p _ b).symm,fun p q _ b => (p _ b).trans (q _ b)⟩,
    fun _ _ _ a j b => a j (Nat.lt_succ_of_lt b)⟩

variable {H : Type} {x y : Path} {t i j : Nat}

def line : Path := fun _ => 0
noncomputable def cap (x : Path) : Nat → Nat
  | 0 => 1
  | n+1 => @ite Nat (through n line x) (Classical.propDecidable _) (cap x n+4) (cap x n)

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

theorem small (x : Path) (n : Nat) : cap x n≤1+4*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cap];split <;> omega

structure Name where
  bits : Path
  slot : Nat
  finite : ∃ n, ∀ i, n≤i → bits i=0
  fits : ∃ n, slot<cap bits n

def base : Name := ⟨line,0,⟨0,fun _ _ => rfl⟩,⟨0,Nat.lt_succ_self 0⟩⟩
def U : Slice Name := fun n a b => through n a.bits b.bits
theorem mem : Memory U := Sample.memory prefix_mem Name.bits

theorem quad : Higher.Quad U := by
  intro t x
  refine ⟨fun y => y.bits t,fun y z e f b i l => ?_⟩
  by_cases q : i=t
  · subst i;exact b
  exact (e i (by omega)).symm.trans (f i (by omega))

theorem limit (k : Nat) : Bound U base k (1+4*(k+1)) := by
  let N := 1+4*(k+1)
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

def pad (x : Path) (n : Nat) (b : Fin 4) : Path :=
  fun j => if j<n then x j else if j=n then b else 0

theorem before (x : Path) (n : Nat) (b : Fin 4) : through n x (pad x n b) :=
  fun _ z => (if_pos z).symm

theorem bit (x : Path) (n : Nat) (b : Fin 4) : pad x n b n=b := by simp [pad]

theorem after (x : Path) (n : Nat) (b : Fin 4) (i : Nat) (l : n<i) :
    pad x n b i=0 := by simp [pad,show ¬i<n by omega,show i≠n by omega]

end Foundations.QuadStore
