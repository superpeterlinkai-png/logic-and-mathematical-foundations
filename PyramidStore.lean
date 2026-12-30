import HigherQuad
set_option autoImplicit false
namespace Foundations.PyramidStore
open Recall ThreeProbe
variable {width : Nat}

abbrev Path (width : Nat) := Nat → Fin (width+1)
def through : Slice (Path width) := fun n x y => ∀ i, i<n → x i=y i

theorem prefix_mem (width : Nat) : Memory (through (width:=width)) :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun p _ b => (p _ b).symm,fun p q _ b => (p _ b).trans (q _ b)⟩,
    fun _ _ _ a j b => a j (Nat.lt_succ_of_lt b)⟩

variable {H : Type} {x y : (Path width)} {t i j : Nat}

def line (width : Nat) : (Path width) := fun _ => 0
noncomputable def cap (x : (Path width)) : Nat → Nat
  | 0 => 1
  | n+1 => @ite Nat (through n (line width) x) (Classical.propDecidable _) (cap x n+(width+1)) (cap x n)

theorem inc (x : (Path width)) (n : Nat) : cap x n≤cap x (n+1) := by
  rw [cap];split <;> omega

theorem mono (x : (Path width)) (a : i≤j) : cap x i≤cap x j := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ h => exact Nat.le_trans h (inc _ _)

theorem positive (x : (Path width)) (n : Nat) : 0<cap x n := mono x (i:=0) (Nat.zero_le n)

theorem main_iff (e : through t x y) : through t (line width) x ↔ through t (line width) y :=
  ⟨fun a => ((prefix_mem width).eqv _).trans a e,fun a => ((prefix_mem width).eqv _).trans a (((prefix_mem width).eqv _).symm e)⟩

theorem cap_eq (e : through t x y) : cap x (t+1)=cap y (t+1) := by
  induction t with
  | zero => rw [cap,cap.eq_2 y,propext (main_iff e)];rfl
  | succ n ih =>
    rw [cap,cap.eq_2 y (n+1),ih ((prefix_mem width).back _ _ _ e)]
    rw [propext (main_iff e)]

theorem small (x : (Path width)) (n : Nat) : cap x n≤1+(width+1)*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cap,Nat.mul_succ];split <;> omega

structure Name (width : Nat) where
  bits : (Path width)
  slot : Nat
  finite : ∃ n, ∀ i, n≤i → bits i=0
  fits : ∃ n, slot<cap bits n

def base (width : Nat) : (Name width) := ⟨(line width),0,⟨0,fun _ _ => rfl⟩,⟨0,Nat.lt_succ_self 0⟩⟩
def U (width : Nat) : Slice (Name width) := fun n a b => through n a.bits b.bits
theorem mem (width : Nat) : Memory (U width) := Sample.memory (prefix_mem width) Name.bits

theorem branches (width : Nat) : ∀ t x, ∃ c : Name width → Fin (width+1), ∀ y z, U width t x y → U width t x z → c y=c z → U width (t+1) y z := by
  intro t x
  refine ⟨fun y => y.bits t,fun y z e f b i l => ?_⟩
  by_cases q : i=t
  · subst i;exact b
  exact (e i (by omega)).symm.trans (f i (by omega))

theorem limit (width k : Nat) : Bound (U width) (base width) k (1+(width+1)*(k+1)) := by
  let N := 1+(width+1)*(k+1)
  have g (a : (Name width)) (lvs : FibExt.Leaves (U width) (base width) a k) (n : Nat) : cap a.bits n ≤ N := by
    induction n with
    | zero => dsimp [N];rw [cap];exact Nat.le_add_right _ _
    | succ n ih =>
      by_cases e : n≤k
      · exact Nat.le_trans (small _ _) (by dsimp [N];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ e)) _)
      have b : ¬through n (line width) a.bits := fun u => lvs.2 (fun i l => u i (by omega))
      rw [cap,if_neg b];exact ih
  have p (a : (Name width)) (lvs : FibExt.Leaves (U width) (base width) a k) : a.slot<N := by
    obtain ⟨n,l⟩ := a.fits
    exact Nat.lt_of_lt_of_le l (g _ lvs n)
  refine ⟨fun a => ⟨a.slot%N,Nat.mod_lt _ (Nat.add_pos_left (by decide) _)⟩,fun a b u v e w => ?_⟩
  have q : a.slot%N=b.slot%N := congrArg Fin.val w
  rw [Nat.mod_eq_of_lt (p _ u),Nat.mod_eq_of_lt (p _ v)] at q
  have z : a.bits=b.bits := funext fun i => e (i+1) i (Nat.lt_succ_self _)
  cases a;cases b;simp_all

def pad (x : (Path width)) (n : Nat) (b : Fin (width+1)) : (Path width) :=
  fun j => if j<n then x j else if j=n then b else 0

theorem before (x : (Path width)) (n : Nat) (b : Fin (width+1)) : through n x (pad x n b) :=
  fun _ z => (if_pos z).symm

theorem bit (x : (Path width)) (n : Nat) (b : Fin (width+1)) : pad x n b n=b := by simp [pad]

theorem after (x : (Path width)) (n : Nat) (b : Fin (width+1)) (i : Nat) (l : n<i) :
    pad x n b i=0 := by simp [pad,show ¬i<n by omega,show i≠n by omega]

end Foundations.PyramidStore
