import SixDemand
set_option autoImplicit false
namespace Foundations.SixProbe
open Recall Recall.BForm BinaryTree Blocks
open Higher (Quad third request may)
open ThreeProbe (Bound)
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {n k t : Nat}

/-- The selected histories use just one nonzero edge. The frame itself
    allows every sequence and gives every ray exactly n+1 names. -/
abbrev Hist (n : Nat) := (Nat → Fin 4) × Fin (n+1)

def frame (n : Nat) : Slice (Hist n) := fun t x y => ∀ j, j<t → x.1 j=y.1 j

theorem memory (n : Nat) : Memory (frame n) :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun p j b => (p j b).symm,
    fun p q j b => (p j b).trans (q j b)⟩,fun _ _ _ p j b => p j (Nat.lt_succ_of_lt b)⟩

theorem quad (n : Nat) : Quad (frame n) := by
  intro t x
  refine ⟨fun a => a.1 t,fun y z u w e i l => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|a
  · exact e
  exact (u i a).symm.trans (w i a)

theorem bound (d : n+1≤k) (x : Hist n) (j : Nat) : Bound (frame n) x j k :=
  ⟨fun z => ⟨z.2.val,Nat.lt_of_lt_of_le z.2.isLt d⟩,
    fun _ _ _ _ u e => Prod.ext (funext fun i => u (i+1) i (Nat.lt_succ_self _))
      (Fin.ext (congrArg (@Fin.val k) e))⟩

def point (n : Nat) : Hist n := (fun i => if i=n then 3 else 0,0)
def stem (i : Fin (n+1)) : Hist n := (fun _ => 0,i)
def child (n t : Nat) (d : Fin 4) : Hist n := (fun j => if j=t then d else 0,0)

def values (n : Nat) : Val (Hist n) := fun i t x =>
  if i=2 then t=x.2.val else ∀ j, j<t → x.1 j=0 ∨ (x.1 j).val=i+1

theorem shares (i : Fin (n+1)) (t : Nat) (d : Fin 4) :
    frame n t (stem i) (child n t d) :=
  fun _ l => (if_neg (Nat.ne_of_lt l)).symm

theorem provide (i : Fin (n+1)) (t j l : Nat) (d : Fin 4) (p : d.val=j+1)
    (u : j≠2) (r : l≠2) (a : j≠l) :
    dst (frame n) (values n) (request j l) t (stem i) := by
  refine (may ..).mpr ⟨child n t d,shares i t d,(glob ..).mpr ?_,?_⟩
  · intro k _ y e
    change values n j k y
    rw [values,if_neg u]
    intro m b
    rw [←e m b]
    by_cases z : m=t
    · exact .inr (by simp [child,z,p])
    exact .inl (by simp [child,z])
  intro z
  change values n l (t+1) (child n t d) at z
  rw [values,if_neg r] at z
  have w := z t (Nat.lt_succ_self _)
  simp [child] at w
  rcases w with w|w
  · subst d;exact Nat.succ_ne_zero _ p.symm
  exact a (Nat.succ.inj (p.symm.trans w))

theorem marked (i : Fin (n+1)) : dst (frame n) (values n) pulsePath i.val (stem i) := by
  refine ⟨rfl,(glob ..).mpr ?_,(glob ..).mpr ?_⟩
  · intro t l
    change t≠i.val
    omega
  intro t _
  refine ⟨provide i t 0 1 1 rfl (by decide) (by decide) (by decide),
    provide i t 1 0 2 rfl (by decide) (by decide) (by decide),
    (may ..).mpr ⟨child n t 3,shares i t 3,?_,?_⟩⟩
  all_goals
    intro z
    have r := z t (Nat.lt_succ_self _)
    simp [child] at r
    revert r
    decide

theorem model (n : Nat) : dst (frame n) (values n) (demand n) 0 (point n) := by
  have cut : ¬values n 0 (n+1) (point n) := by
    intro z
    have r := z n (Nat.lt_succ_self _)
    simp [point] at r
    revert r
    decide
  refine ⟨(clock_iff ..).mpr ?_,n+1,Nat.zero_le _,cut,?_⟩
  · simp only [Nat.zero_add]
    refine ⟨cut,fun i l j b => .inl ?_⟩
    simp [point,show j≠n by omega]
  intro i _ l
  exact (may ..).mpr ⟨stem ⟨i,l⟩,fun _ b => if_neg (by omega),marked ⟨i,l⟩⟩

theorem demand_sat (n : Nat) : FibExt.Sat (demand n) :=
  ⟨_,_,_,_,memory n,model n⟩

theorem fails (m : Memory s) (z : Quad s) (b : Bound s h n k) (d : k<n+1) :
    ¬Universal s h := by
  intro u
  obtain ⟨_,e⟩ := u _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)
  exact Nat.not_le_of_lt d (necessary m z b e)

theorem exact_bound (n k : Nat) :
    (∃ (A : Type) (r : Slice A) (x : A) (w : Val A),
      Memory r ∧ Quad r ∧ (∀ i, Bound r x i k) ∧ dst r w (demand n) 0 x) ↔ n+1≤k :=
  ⟨fun ⟨_,_,_,_,m,z,b,d⟩ => necessary m z (b n) d,
    fun e => ⟨_,_,_,_,memory n,quad n,bound e _,model n⟩⟩

end Foundations.SixProbe
