import SevenWidth
import SevenInfinite
import PyramidDemand
import StrictHierarchy
/-!
# Exact branching budgets with and without repeated histories

A positive bound d on the number of immediate successor classes permits
d + floor(log₂ d) boxes. If histories are determined by the classes
they belong to, the sharp logarithm for d ≥ 2 is floor(log₂(d−1)).
-/
set_option autoImplicit false
namespace Foundations.Branching
open Recall ThreeProbe
open Spectrum (Ray R memory zero flat flat_mem)
open Pyramid (Branches)
variable {H : Type} {s : Slice H} {h : H} {d k p j : Nat}

def Supports (d k : Nat) :=
  ∃ (A : Type) (s : Slice A) (h : A), Memory s ∧ Branches d s ∧ LogCheck.Universal k s h

def SeparatedSupports (d k : Nat) :=
  ∃ (A : Type) (s : Slice A) (h : A),
    Memory s ∧ Branches d s ∧ FibExt.Distinct s ∧ LogCheck.Universal k s h

def separatedMax (d : Nat) := if d=1 then 0 else d+(d-1).log2

theorem positive (h : H) (q : Branches d s) : 0<d := by
  obtain ⟨c,_⟩ := q 0 h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (c h).isLt

theorem branch_two (m : Memory s) : Binary s ↔ Branches 2 s := by
  constructor
  · intro b t x
    let f : H → Fin 2 := fun y =>
      @ite (Fin 2) (s (t+1) x y) (Classical.propDecidable _) 0 1
    refine ⟨f,?_⟩
    intro y z u v e
    rcases b t x y z u v with q|q|q
    · have a : s (t+1) x z := by
        apply Classical.byContradiction
        intro r
        simp [f,q,r] at e
      exact (m.eqv _).trans ((m.eqv _).symm q) a
    · have a : s (t+1) x y := by
        apply Classical.byContradiction
        intro r
        simp [f,q,r] at e
      exact (m.eqv _).trans ((m.eqv _).symm a) q
    exact q
  intro a t x y z u v
  obtain ⟨c,f⟩ := a t x
  have e : c x=c y ∨ c x=c z ∨ c y=c z := by omega
  rcases e with l|l|l
  · exact .inl (f _ _ ((m.eqv _).refl _) u l)
  · exact .inr (.inl (f _ _ ((m.eqv _).refl _) v l))
  exact .inr (.inr (f _ _ u v l))

theorem ray_max (l : 2≤d) :
    LogCheck.Universal (d+(d-1).log2) (R d) (zero (by omega : 0<d)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have u := (interval (p:=j.log2) (j:=j) (Nat.log2_self_le (by omega))
    (Nat.lt_log2_self (n:=j))).1
  rwa [show j+1-1=j by omega,show j+1+j.log2=j+j.log2+1 by omega]

theorem same_log (l : 0<d) (n : 2^d.log2≠d) : (d-1).log2=d.log2 := by
  have b := Nat.log2_self_le (n:=d) (Nat.ne_of_gt l)
  have a := Nat.lt_log2_self (n:=d)
  exact Spectrum.logarithm (by omega) (by omega)

theorem power_model (p : Nat) : Supports (2^p) (2^p+p) := by
  cases p with
  | zero =>
    have a : Fresh (flat Nat) 0 := ⟨Nat.succ,fun _ => ⟨trivial,Nat.succ_ne_zero _⟩,
      fun _ _ => Nat.succ.inj⟩
    exact ⟨Nat,flat Nat,0,flat_mem _,fun _ _ => ⟨fun _ => 0,fun _ _ _ _ _ => trivial⟩,available a⟩
  | succ p =>
    cases p with
    | zero =>
      exact ⟨_,_,_,ThreeStore.mem,(branch_two ThreeStore.mem).mp ThreeStore.binary,ThreeStore.universal⟩
    | succ p =>
      have b : 2^(p+2)=2^(p+2)-1+1 := Eq.symm (Nat.sub_add_cancel (Nat.pow_pos (by decide)))
      have z : Branches (2^(p+2)) (PyramidStore.U (2^(p+2)-1)) := by
        exact (congrArg (fun d => Branches d (PyramidStore.U (2^(p+2)-1))) b).mpr
          (PyramidStore.branches _)
      exact ⟨_,_,_,PyramidStore.mem _,z,PyramidStore.universal (by omega : 2≤p+2) b⟩

theorem maximum (l : 0<d) : Supports d (d+d.log2) := by
  by_cases t : 2^d.log2=d
  · exact (congrArg (fun m => Supports m (m+d.log2)) t).mp (power_model _)
  have b := Nat.log2_self_le (n:=d) (Nat.ne_of_gt l)
  have a := Nat.pow_pos (n:=d.log2) (by decide : 0<2)
  rw [←same_log l t]
  exact ⟨_,_,_,memory _,ray_degree _,ray_max (by omega)⟩

theorem supports_iff (d k : Nat) : Supports d k ↔ 0<d ∧ k≤d+d.log2 := by
  constructor
  · rintro ⟨_,_,h,m,c,u⟩
    exact ⟨positive h c,bound m (positive h c) c u⟩
  rintro ⟨l,b⟩
  obtain ⟨A,r,o,m,c,u⟩ := maximum l
  exact ⟨A,r,o,m,c,smaller u b⟩

/-- The same pulse argument applies at p=0 once the depth is omitted. -/
theorem power_multiplicity (m : Memory s) (z : Branches (2^(p+1)) s)
    (u : LogCheck.Universal (2^(p+1)+(p+1)) s h) (n c : Nat)
    (q : Bound s h n c) : n+1≤c := by
  have t := (Pyramid.alarm_shape (Higher.extraCheck p (Pyramid.lowCount p))
    p (p+1) n (Nat.lt_succ_self _) (Higher.extra_extent p _)).1
  rw [Higher.extra_cost] at t
  have b := Pyramid.slots p
  obtain ⟨x,e⟩ := Pyramid.model p n
  have l : (BinaryTree.scopes (Pyramid.demand (p+1) n)).length≤2^(p+1)+(p+1) := by
    simp only [Pyramid.demand,Nat.succ_sub_one]
    omega
  obtain ⟨_,g⟩ := u _ l ⟨_,_,_,x,Pyramid.copy_memory (memory _) _,e⟩
  exact Pyramid.multiplicity m (Pyramid.test_guard m z) q g

theorem power_excludes_distinct (m : Memory s) (z : Branches (2^(p+1)) s)
    (a : FibExt.Distinct s) : ¬LogCheck.Universal (2^(p+1)+(p+1)) s h := by
  intro u
  exact Nat.not_succ_le_self 1 (power_multiplicity m z u 1 1
    ⟨fun _ => 0,fun x y _ _ e _ => a x y e⟩)

theorem unary (m : Memory s) (z : Branches 1 s) (a : FibExt.Distinct s) :
    ¬LogCheck.Universal 1 s h := by
  intro u
  obtain ⟨_,v⟩ := u _ (Nat.le_of_eq fresh_cost.1) fresh_sat
  obtain ⟨f,g,_⟩ := ThreeProbe.necessary v
  apply (g 0).2
  apply a
  intro t
  apply (m.eqv _).symm
  induction t with
  | zero => exact (g 0).1
  | succ t ih =>
    obtain ⟨c,w⟩ := z t h
    exact w _ _ ((m.eqv _).refl _) ih (Fin.ext (by omega))

theorem previous_log (p : Nat) : (2^(p+1)-1).log2=p := by
  have b := Nat.pow_pos (n:=p) (by decide : 0<2)
  rw [Nat.pow_succ]
  exact Spectrum.logarithm (by omega) (by rw [Nat.pow_succ];omega)

theorem separated_bound (m : Memory s) (z : Branches d s) (a : FibExt.Distinct s)
    (u : LogCheck.Universal k s h) : k≤separatedMax d := by
  have l := positive h z
  unfold separatedMax
  by_cases w : d=1
  · subst d
    rw [if_pos rfl]
    exact Nat.le_of_not_gt fun b => unary m z a (smaller u b)
  rw [if_neg w]
  by_cases t : 2^d.log2=d
  · cases e : d.log2 with
    | zero => rw [e] at t;exact False.elim (w t.symm)
    | succ p =>
      rw [e] at t
      subst d
      rw [previous_log]
      exact Nat.le_of_not_gt fun b => power_excludes_distinct m z a (smaller u b)
  rw [same_log l t]
  exact bound m l z u

theorem separated_maximum (l : 0<d) : SeparatedSupports d (separatedMax d) := by
  unfold separatedMax
  by_cases w : d=1
  · subst d
    rw [if_pos rfl]
    exact ⟨Unit,flat Unit,(),flat_mem _,fun _ _ => ⟨fun _ => 0,fun _ _ _ _ _ => trivial⟩,
      fun x y _ => Subsingleton.elim x y,fun a e => positive_only _ _ _
        (by have b := ThreePolarity.total a true;omega)⟩
  rw [if_neg w]
  exact ⟨_,_,_,memory _,ray_degree _,separated _,ray_max (by omega)⟩

theorem separated_iff (d k : Nat) :
    SeparatedSupports d k ↔ 0<d ∧ k≤separatedMax d := by
  constructor
  · rintro ⟨_,_,h,m,c,a,u⟩
    exact ⟨positive h c,separated_bound m c a u⟩
  rintro ⟨l,b⟩
  obtain ⟨A,r,o,m,c,a,u⟩ := separated_maximum l
  exact ⟨A,r,o,m,c,a,smaller u b⟩

theorem widen (q : Branches j s) (b : j≤d) : Branches d s := by
  intro t x
  obtain ⟨c,g⟩ := q t x
  refine ⟨fun y => ⟨(c y).val,Nat.lt_of_lt_of_le (c y).isLt b⟩,?_⟩
  exact fun y z a f e => g y z a f (Fin.ext (congrArg (@Fin.val d) e))

theorem interval_minima (r : 2^p≤j) (q : j<2^(p+1)) (d : Nat) :
    (Supports d (j+p+1) ↔ j+1≤d) ∧ (SeparatedSupports d (j+p+1) ↔ j+1≤d) := by
  obtain ⟨u,a,b,w⟩ := interval r q
  constructor
  · exact ⟨fun ⟨_,_,_,m,c,g⟩ => w _ _ m g 0 d (c 0 _),
      fun l => ⟨_,_,_,memory _,widen b l,u⟩⟩
  exact ⟨fun ⟨_,_,_,m,c,_,g⟩ => w _ _ m g 0 d (c 0 _),
    fun l => ⟨_,_,_,memory _,widen b l,a,u⟩⟩

theorem power_minima (p d : Nat) :
    (Supports d (2^p+p) ↔ 2^p≤d) ∧ (SeparatedSupports d (2^p+p) ↔ 2^p+1≤d) := by
  have z : 0<2^p := Nat.pow_pos (by decide)
  have f : Supports d (2^p+p) ↔ 2^p≤d := by
    constructor
    · intro u
      obtain ⟨l,w⟩ := (supports_iff ..).mp u
      have b := Nat.log2_self_le (n:=d) (Nat.ne_of_gt l)
      exact Nat.le_of_not_gt fun a => by
        have t : d.log2<p := Nat.lt_of_not_ge fun c =>
          (Nat.not_le_of_lt a) (Nat.le_trans (Nat.pow_le_pow_of_le_right (by decide) c) b)
        omega
    intro l
    obtain ⟨A,s,h,m,c,u⟩ := power_model p
    exact ⟨A,s,h,m,widen c l,u⟩
  refine ⟨f,?_,?_⟩
  · rintro ⟨A,s,h,m,c,a,u⟩
    have l := f.mp ⟨A,s,h,m,c,u⟩
    by_cases e : 2^p=d
    · subst d
      cases p with
      | zero => exact False.elim (unary m c a u)
      | succ p => exact False.elim (power_excludes_distinct m c a u)
    omega
  intro w
  have t : 2^p<2^(p+1) := by rw [Nat.pow_succ];omega
  obtain ⟨A,s,h,m,c,a,u⟩ := (interval_minima (Nat.le_refl (2^p)) t d).2.mpr w
  exact ⟨A,s,h,m,c,a,smaller u (Nat.le_succ _)⟩

/-- A common finite bound on departing ray multiplicities costs just as much
branching as separation at every positive power boundary. -/
theorem bounded_power (p d : Nat) :
    (∃ (A : Type) (s : Slice A) (h : A) (c : Nat), Memory s ∧ Branches d s ∧
      LogCheck.Universal (2^(p+1)+(p+1)) s h ∧ ∀ n, Bound s h n c) ↔ 2^(p+1)+1≤d := by
  constructor
  · rintro ⟨A,s,h,c,m,z,u,b⟩
    have g := (power_minima (p+1) d).1.mp ⟨A,s,h,m,z,u⟩
    by_cases a : 2^(p+1)=d
    · subst d
      exact False.elim (Nat.not_succ_le_self c (power_multiplicity m z u c c (b c)))
    omega
  intro l
  obtain ⟨A,s,h,m,z,e,u⟩ := (power_minima (p+1) d).2.mpr l
  exact ⟨A,s,h,1,m,z,u,fun _ => ⟨fun _ => 0,fun x y _ _ w _ => e x y w⟩⟩

/-- The first budget above a positive power boundary forces recurrent
branching on each ray without an infinite family of names. -/
theorem recurrent (m : Memory s) (l : 0<p) (q : 2^p+p+1≤k) (u : LogCheck.Universal k s h)
    (x : H) (a : s 0 h x) (e : ¬Power.InfiniteFibre s x) (n : Nat) :
    ∃ t, n≤t ∧ Power.Successors s x t (2^p+1) := by
  obtain ⟨_,v⟩ := smaller u q _ (Nat.le_of_eq (Power.cost p).1) (Power.possible p)
  obtain ⟨r⟩ := Power.resources m l v
  exact Power.late_successors m r a e n

end Foundations.Branching
