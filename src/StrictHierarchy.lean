import PowerFrontier
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall ThreeProbe BinaryTree FoundationsCheck
variable {H : Type} {s : Slice H} {h : H} {p j k : Nat}

def Gap (k : Nat) := ∃ p, 0<p ∧ k=edge p

theorem mono (l : p≤j) : edge p≤edge j :=
  Nat.add_le_add (Nat.pow_le_pow_of_le_right (by decide) l) l

theorem region (l : 3≤k) : ∃ p, 0<p ∧ edge p≤k ∧ k<edge (p+1) := by
  induction l with
  | refl => exact ⟨1,by decide,by decide,by decide⟩
  | @step k _ ih =>
    obtain ⟨p,b,u,v⟩ := ih
    by_cases e : k+1=edge (p+1)
    · have i := Nat.pow_le_pow_of_le_right (by decide : 0<2) (Nat.le_succ (p+1))
      refine ⟨p+1,by omega,by omega,?_⟩
      unfold edge at e ⊢;omega
    exact ⟨p,b,by omega,by omega⟩

theorem between (a : edge p<k) (b : k<edge (p+1)) :
    ¬Gap k ∧ ∃ j, 2^p≤j ∧ j<2^(p+1) ∧ k=j+p+1 := by
  constructor
  · rintro ⟨q,_,rfl⟩
    rcases Nat.lt_or_ge p q with d|d
    · exact Nat.not_le_of_lt b (mono d)
    exact Nat.not_le_of_lt a (mono d)
  unfold edge at a b
  exact ⟨k-p-1,by omega,by omega,by omega⟩

theorem logarithm (a : 2^p≤j) (b : j<2^(p+1)) : j.log2=p := by
  have pos : 0<2^p := Nat.pow_pos (by decide)
  rcases Nat.lt_trichotomy j.log2 p with u|u|u
  · have v := Nat.pow_le_pow_of_le_right (by decide : 0<2) u
    have z := Nat.lt_log2_self (n:=j)
    omega
  · exact u
  have v := Nat.pow_le_pow_of_le_right (by decide : 0<2) u
  have z := Nat.log2_self_le (n:=j) (by omega)
  omega

def SharpStep (k : Nat) := ∃ (K : Type) (r : Slice K) (o : K) (a : BForm),
  Memory r ∧ LogCheck.Universal k r o ∧ FibExt.Sat a ∧
    (scopes a).length=k+1 ∧ Encoding.depth a≤2 ∧ ¬∃ v, dst r v a 0 o

theorem ordinary (l : 0<j) : SharpStep (j+j.log2+1) := by
  refine ⟨_,_,_,_,LogCheck.mem j,LogCheck.supports j l,
    LogCheck.possible j (j.log2+1),?_,(LogCheck.resources ..).2.2.1,?_⟩
  · rw [(LogCheck.resources ..).1];omega
  exact fun e => LogCheck.fails l ((LogCheck.iff_negative (LogCheck.mem _) _
    (Nat.lt_log2_self (n:=j))).mpr e)

theorem exceptional (a : 0<p) : SharpStep (edge p) := by
  have prob : ¬(∀ {K : Type} (r : Slice K) (o : K), Memory r →
      LogCheck.Universal (edge p) r o → Power.Anchored p r o) :=
    fun b => Nat.not_succ_le_self _ ((power_frontier a _).mp b)
  apply Classical.byContradiction
  intro e
  apply prob
  intro K r o m u
  apply (Power.anchored_iff m o a).mpr
  exact Classical.byContradiction fun z => e ⟨K,r,o,_,m,u,Power.possible p,
    (Power.cost p).1,(Power.cost p).2.2.1,z⟩

def flat (H : Type) : Slice H := fun _ _ _ => True
theorem flat_mem (H : Type) : Memory (flat H) :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩

theorem zero_step : SharpStep 0 := by
  refine ⟨_,_,(),_,flat_mem Unit,fun a l => positive_only _ _ a
    (by have u := ThreePolarity.total a true;omega),fresh_sat,fresh_cost.1,by decide,?_⟩
  rintro ⟨v,w⟩
  obtain ⟨f,e,_⟩ := ThreeProbe.necessary w
  exact (e 0).2 (Subsingleton.elim _ _)

theorem one_step : SharpStep 1 := by
  have a : Fresh (flat Nat) 0 := ⟨Nat.succ,fun _ => ⟨trivial,Nat.succ_ne_zero _⟩,
    fun _ _ => Nat.succ.inj⟩
  refine ⟨_,_,0,FibExt.formula,flat_mem Nat,available a,
    ⟨_,_,_,_,FibExt.repeated_mem,FibExt.repeated_model⟩,
    FibExt.shape.1,Nat.le_of_eq FibExt.shape.2.1,?_⟩
  rintro ⟨_,e⟩
  obtain ⟨_,_,f⟩ := FibExt.strict (flat_mem Nat) e 0
  exact f trivial

theorem all_steps (k : Nat) : SharpStep k := by
  by_cases b : 3≤k
  · obtain ⟨p,a,l,u⟩ := region b
    rcases Nat.eq_or_lt_of_le l with e|e
    · exact e ▸ exceptional a
    obtain ⟨_,j,x,y,rfl⟩ := between e u
    rw [←logarithm x y]
    exact ordinary (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) x)
  match k with
  | 0 => exact zero_step
  | 1 => exact one_step
  | 2 => exact ordinary (j:=1) (by decide)
  | _+3 => omega

theorem strict (k : Nat) :
    ∃ (K : Type) (r : Slice K) (o : K), Memory r ∧
      LogCheck.Universal k r o ∧ ¬LogCheck.Universal (k+1) r o := by
  obtain ⟨K,r,o,a,m,u,z,c,_,b⟩ := all_steps k
  exact ⟨K,r,o,m,u,fun t => b (t a (Nat.le_of_eq c) z)⟩

end Foundations.Spectrum
