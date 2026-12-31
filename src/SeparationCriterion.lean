import SevenSpectrum
import ExactAlphabet
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall Branching ThreeProbe
variable {k d p : Nat}

/-- Holding a finite bound on branching fixed, can every positive
    instance be replaced by a separated positive instance? -/
def CanSeparate (k : Nat) := ∀ d, 0<d → Branching.Supports d k →
  Branching.SeparatedSupports d k

theorem impossible (l : 0<p) : ¬Branching.SeparatedSupports (2^p) (edge p) := by
  rintro ⟨A,r,o,m,b,u,v⟩
  have z : ThreeProbe.Bound r o 1 1 := ⟨fun _ => 0,fun x y _ _ e _ => u x y e⟩
  by_cases t : p=1
  · subst p
    have g := Tight.Exact.necessary m ((Branching.branch_two m).mpr b) v z
    omega
  have g := needed (p:=p) (by omega) r o m b v _ _ z
  omega

theorem at_width {j : Nat} (a : 2^p≤j) (b : j<2^(p+1)) : CanSeparate (j+p+1) := by
  rintro d _ ⟨A,r,o,m,c,u⟩
  obtain ⟨w,q,z,y⟩ := Branching.interval a b
  have l := y r o m u 0 d (c 0 o)
  refine ⟨_,_,_,memory _,?_,q,w⟩
  intro t x
  obtain ⟨f,e⟩ := z t x
  exact ⟨fun a => ⟨(f a).val,Nat.lt_of_lt_of_le (f a).isLt l⟩,
    fun i j g k h => e _ _ g k (Fin.ext (congrArg (@Fin.val d) h))⟩

theorem bridge (l : 2≤k) : FiniteRecognition k ↔ CanSeparate k := by
  rw [finite_iff]
  constructor
  · intro h
    by_cases e : k=2
    · subst k;exact at_width (p:=0) (j:=1) (by decide) (by decide)
    obtain ⟨p,a,b,c⟩ := region (show 3≤k by omega)
    have n : edge p≠k := fun z => h ⟨_,a,z.symm⟩
    obtain ⟨_,j,u,v,rfl⟩ := between (Nat.lt_of_le_of_ne b n) c
    exact at_width u v
  rintro h ⟨p,a,rfl⟩
  exact impossible a (h _ (Nat.pow_pos (by decide)) (power_model p))


/-- For a fixed degree, this is the entire loss caused by forbidding
    multiple names. The one-child case is included at p=0. -/
theorem loss (d k : Nat) :
    (Branching.Supports d k ∧ ¬Branching.SeparatedSupports d k) ↔
      ∃ p, d=2^p ∧ k=d+p := by
  rw [supports_iff,separated_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have q : separatedMax d<k := Nat.lt_of_not_ge fun e => c ⟨a,e⟩
    by_cases t : d=1
    · subst d
      have u : (1:Nat).log2=0 := by decide
      have z : separatedMax 1=0 := by decide
      exact ⟨0,rfl,by omega⟩
    rw [separatedMax,if_neg t] at q
    have i : 2^d.log2=d := by
      apply Classical.byContradiction
      intro g
      rw [same_log a g] at q
      omega
    have l : 0<d.log2 := Nat.pos_of_ne_zero fun e => t (by rw [e] at i;exact i.symm)
    have f : d.log2-1≤(d-1).log2 := by
      by_cases h : d.log2-1≤(d-1).log2
      · exact h
      have e : (d-1).log2+1<d.log2 := by omega
      have w := Nat.pow_lt_pow_of_lt (by decide : 1<2) e
      have m := Nat.lt_log2_self (n:=d-1)
      omega
    exact ⟨_,i.symm,by omega⟩
  rintro ⟨p,rfl,rfl⟩
  refine ⟨(supports_iff ..).mp (power_model p),fun e => ?_⟩
  cases p with
  | zero => exact (by decide : ¬1≤separatedMax 1) e.2
  | succ p => exact impossible (Nat.succ_pos p) ((separated_iff ..).mpr e)

end Foundations.Spectrum
