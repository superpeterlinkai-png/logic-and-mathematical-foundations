import FidelityGap
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Fidelity
open Singleton Singleton.F Guarded Knowledge
variable {A : Scope} {S T U : Profile A} {m x y z : RowB A}

/-- Emit the actual literals that a particular target theory cannot realize. -/
def literals (q : A.val → F) (m x : RowB A) :=
  (A.all.filter m).map fun i => sign (q i) (x i)

theorem literals_iff {r : Bool} (q : A.val → F) (m x : RowB A) (w : World r) :
    models (literals q m x) w ↔ ∀ i, m i=true → (holds w (q i) ↔ x i=true) := by
  have k (i : A.val) : holds w (sign (q i) (x i)) ↔ (holds w (q i) ↔ x i=true) := by
    cases x i <;> simp [sign,holds,w.val.no]
  constructor
  · intro h i e
    exact (k i).mp (h _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨A.cover i,e⟩,rfl⟩))
  · intro h a e
    obtain ⟨i,z,rfl⟩ := List.mem_map.mp e
    exact (k i).mpr (h i (List.mem_filter.mp z).2)

variable [DecidableEq A.val]

theorem refutation (r : Bool) (L : List F) (q : A.val → F) :
    x ∈ lost S (table r L q) m ↔
      S x=true ∧ ¬∃ w : World r, models L w ∧ models (literals q m x) w := by
  rw [lost_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro h ⟨w,k,b⟩
    apply h (row q w) ((table_iff ..).mpr ⟨w,k,row_reads _ _⟩)
    exact fun i a => Bool.eq_iff_iff.mpr
      ((((literals_iff q m x w).mp b i a).symm).trans (row_reads q w i))
  · intro h y t e
    obtain ⟨w,k,b⟩ := (table_iff ..).mp t
    exact h ⟨w,k,(literals_iff q m x w).mpr (fun i a => by rw [e i a];exact b i)⟩

theorem mismatch (r s : Bool) (L R : List F) (q u : A.val → F) :
    x ∈ lost (table r L q) (table s R u) m ↔
      (∃ w : World r, models L w ∧ reads q w x) ∧
      ¬∃ v : World s, models R v ∧ models (literals u m x) v := by
  rw [refutation,table_iff]

/-- Above the observational quotient, an externally designated pairing
    still has to match point by point. -/
def Anchored {I : Type} (m : RowB A) (src dst : I → RowB A) :=
  ∀ i, Same m (src i) (dst i)

theorem roundtrip_blind :
    ∃ e d : Bool → Bool, (∀ i, d (e i)=i ∧ e (d i)=i) ∧
      (∀ b, (∃ i, i=b) ↔ ∃ i, e i=b) ∧
      ¬ Anchored (A:=Knowledge.Tests.one) (fun _ => true)
        (fun i _ => i) (fun i _ => e i) := by
  refine ⟨Bool.not,Bool.not,fun i => by cases i <;> decide,
    fun b => ⟨fun _ => ⟨!b,by cases b <;> decide⟩,fun _ => ⟨b,rfl⟩⟩,fun g => ?_⟩
  exact Bool.noConfusion (g true () rfl)

end Foundations.Fidelity
