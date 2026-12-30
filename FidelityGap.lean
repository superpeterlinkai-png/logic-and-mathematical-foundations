import Fidelity
import Breakpoint
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Fidelity
open Singleton Singleton.F Guarded Knowledge
variable {A : Scope} {S T U : Profile A} {m x y z : RowB A}

def same (m x y : RowB A) : Bool :=
  A.all.all fun i => !m i || x i == y i

theorem same_iff (m x y : RowB A) : same m x y=true ↔ Same m x y := by
  rw [same,List.all_eq_true]
  refine ⟨fun e i a => ?_,fun h i _ => ?_⟩
  · have q := e i (A.cover i)
    simpa [a] using q
  · cases d : m i
    · rfl
    · simp [h i d]

variable [DecidableEq A.val]

def covers (S T : Profile A) (m : RowB A) : Bool :=
  (patterns A).all fun x => !S x || (patterns A).any fun y => T y && same m x y

theorem covers_iff (S T : Profile A) (m : RowB A) :
    covers S T m=true ↔ Extends S T m := by
  simp only [covers,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,
    Bool.and_eq_true,same_iff]
  constructor
  · intro h x e
    rcases h x (exhaustive _) with a|⟨y,_,t,s⟩
    · rw [e] at a;contradiction
    · exact ⟨y,t,s⟩
  · intro h x _
    cases e : S x
    · exact .inl rfl
    · obtain ⟨y,t,s⟩ := h x e
      exact .inr ⟨y,exhaustive _,t,s⟩

def audit (lo hi output : Profile A) (m : RowB A) :=
  covers lo output m && covers output hi m

theorem audit_iff (lo hi output : Profile A) (m : RowB A) :
    audit lo hi output m=true ↔ Fits lo hi output m := by
  rw [audit,Bool.and_eq_true,covers_iff,covers_iff];rfl

def lost (S T : Profile A) (m : RowB A) :=
  (patterns A).filter fun x => S x && !(patterns A).any fun y => T y && same m x y

theorem lost_iff : x ∈ lost S T m ↔ S x=true ∧ ∀ y, T y=true → ¬Same m x y := by
  simp only [lost,List.mem_filter,exhaustive,true_and,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,List.any_eq_true,same_iff]
  simp [exhaustive]

def size (m : RowB A) := (A.all.eraseDups.filter m).length

/-- Only masks contained in the available observation set may compete. -/
def eligible (m v : RowB A) := A.all.all fun i => !v i || m i

theorem eligible_iff (m v : RowB A) :
    eligible m v=true ↔ ∀ i, v i=true → m i=true := by
  rw [eligible,List.all_eq_true]
  refine ⟨fun h i e => ?_,fun h i _ => ?_⟩
  · simpa [e] using h i (A.cover i)
  · cases d : v i
    · rfl
    · simp [h i d]

def gaps (S T : Profile A) (m : RowB A) :=
  (patterns A).filter fun v => eligible m v && !covers S T v

theorem gap_iff {v : RowB A} : v ∈ gaps S T m ↔
    (∀ i, v i=true → m i=true) ∧ ¬Extends S T v := by
  simp only [gaps,List.mem_filter,exhaustive,true_and,Bool.and_eq_true,eligible_iff,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,covers_iff]

def shortest (S T : Profile A) (m : RowB A) :=
  let l := gaps S T m
  l.filter fun v => l.all fun w => decide (size v ≤ size w)

theorem shortest_iff {v : RowB A} : v ∈ shortest S T m ↔
    v ∈ gaps S T m ∧ ∀ w ∈ gaps S T m, size v ≤ size w := by
  simp only [shortest,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem diagnose : ¬ Extends S T m ↔ ∃ v ∈ shortest S T m, ∃ x, x ∈ lost S T v := by
  constructor
  · intro h
    have e : ∃ k, ∃ v ∈ gaps S T m, size v=k :=
      ⟨_,m,gap_iff.mpr ⟨fun _ => id,h⟩,rfl⟩
    obtain ⟨k,⟨v,a,rfl⟩,q⟩ := Breakpoint.least _ e
    refine ⟨v,shortest_iff.mpr ⟨a,fun w t => q _ ⟨w,t,rfl⟩⟩,?_⟩
    apply Classical.byContradiction
    intro u
    apply (gap_iff.mp a).2
    intro x s
    apply Classical.byContradiction
    exact fun b => u ⟨x,lost_iff.mpr ⟨s,fun y t f => b ⟨y,t,f⟩⟩⟩
  · rintro ⟨v,a,x,z⟩ b
    obtain ⟨s,t⟩ := lost_iff.mp z
    obtain ⟨y,q,g⟩ := b x s
    exact t y q (fun i e => g i ((gap_iff.mp (shortest_iff.mp a).1).1 i e))

end Foundations.Fidelity
