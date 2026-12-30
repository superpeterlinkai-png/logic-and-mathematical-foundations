import ThreeProbeDemand
/-!
# Exact multiplicity for each three-box demand on binary frames

The continuing ray has n+1 copies, marked once each at times 0 through n.
A single departing ray per step supplies the required signals. The bound
on names holds at every exit, not just the one used in the lower bound.
-/
set_option autoImplicit false
namespace Foundations.ThreeProbe.DemandSharp
open Recall Recall.BForm Blocks
open LinearSplit (fan HoldsTo)
variable {n k t : Nat}

abbrev Histories (n : Nat) := Option Nat × Fin (n+1)
def frame (n : Nat) : Slice (Histories n) := Sample.pull fan Prod.fst
def values (n : Nat) : Val (Histories n) :=
  Sample.atoms marks (fun x => (x.1,x.2.val))
def point (n : Nat) : Histories n := (some n,0)

theorem memory (n : Nat) : Memory (frame n) := Sample.memory LinearSplit.memory Prod.fst

theorem step {x y : Histories n} (a : frame n t x y)
    (b : HoldsTo (t+1) x.1 ↔ HoldsTo (t+1) y.1) : frame n (t+1) x y := by
  intro j d
  by_cases z : j=t+1
  · subst j;exact b
  exact a _ (by omega)

theorem binary (n : Nat) : Binary (frame n) := by
  intro t x y z a b
  by_cases d : HoldsTo (t+1) x.1 ↔ HoldsTo (t+1) y.1
  · exact .inl (step a d)
  by_cases e : HoldsTo (t+1) x.1 ↔ HoldsTo (t+1) z.1
  · exact .inr (.inl (step b e))
  apply Or.inr
  apply Or.inr
  apply step (((memory n).eqv t).trans (((memory n).eqv t).symm a) b)
  by_cases p : HoldsTo (t+1) x.1 <;> simp [p] at d e <;> simp [d,e]

theorem bound (l : n+1≤k) (h : Histories n) (j : Nat) : Bound (frame n) h j k := by
  let c (x : Histories n) : Fin k := ⟨x.2.val,Nat.lt_of_lt_of_le x.2.isLt l⟩
  exact ⟨c,fun x y _ _ a b => Prod.ext (FibExt.fan_dist _ _ a)
    (Fin.ext (congrArg (@Fin.val k) b))⟩

theorem signal_iff (n j t : Nat) : dst (frame n) (values n) signal t (some j,0) ↔ j<t :=
  pulse j t

theorem mark (i : Fin (n+1)) : dst (frame n) (values n) pulsePath i.val (none,i) := by
  refine ⟨rfl,(glob ..).mpr ?_,(glob ..).mpr ?_⟩
  · intro t l
    change t≠i.val
    omega
  · intro t _
    constructor
    · rintro ⟨x,k⟩ d e
      cases x with
      | none =>
        change (t=k.val ∧ t+1=k.val) at e
        omega
      | some j =>
        have l : t≤j := (d t (Nat.le_refl _)).mp trivial
        exact Nat.not_lt_of_le l e.1
    · intro p
      exact p (some t,0) (fun _ l => ⟨fun _ => l,fun _ => trivial⟩)
        ((signal_iff n t (t+1)).mpr (Nat.lt_succ_self _))

theorem model (n : Nat) : dst (frame n) (values n) (demand n) 0 (point n) := by
  refine ⟨(clock_iff ..).mpr ?_,n+1,Nat.zero_le _,(signal_iff ..).mpr (Nat.lt_succ_self _),?_⟩
  · simp only [point,Nat.zero_add,signal_iff]
    exact ⟨Nat.lt_succ_self _,fun i l => by omega⟩
  intro i _ l p
  exact p (none,⟨i,l⟩) (fun j b => ⟨fun _ => trivial,fun _ => show j≤n by omega⟩)
    (mark ⟨i,l⟩)

theorem necessary {H : Type} {s : Slice H} {h : H} {v : Val H}
    (m : Memory s) (z : Binary s) (b : Bound s h n k)
    (d : dst s v (demand n) 0 h) : n+1≤k := by
  obtain ⟨f,a,g,u⟩ := one_ray m z d
  obtain ⟨c,e⟩ := b
  exact LinearSplit.limit_of_injection (fun i => c (f i))
    fun i j w => u i j (e _ _ (a i) (a j) (g i j) w)

theorem exact_bound (n k : Nat) :
    (∃ (H : Type) (s : Slice H) (h : H) (v : Val H),
      Memory s ∧ Binary s ∧ Bound s h n k ∧ dst s v (demand n) 0 h) ↔ n+1≤k :=
  ⟨fun ⟨_,_,_,_,m,z,b,d⟩ => necessary m z b d,
    fun l => ⟨_,_,_,_,memory n,binary n,bound l _ _,model n⟩⟩

theorem all_exits (n k : Nat) :
    (∃ (H : Type) (s : Slice H) (h : H) (v : Val H),
      Memory s ∧ Binary s ∧ (∀ j, Bound s h j k) ∧ dst s v (demand n) 0 h) ↔ n+1≤k :=
  ⟨fun ⟨_,_,_,_,m,z,b,d⟩ => necessary m z (b n) d,
    fun l => ⟨_,_,_,_,memory n,binary n,bound l _,model n⟩⟩

end Foundations.ThreeProbe.DemandSharp
