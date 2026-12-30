import ConservativeHistoryProjection
/-!
# Executable old-language separators

The procedure retains each old description realized by the base but by no
model of the extension, then negates it. A returned formula is a semantic
separator even outside the window. Completeness of the list uses the window
hypothesis on the extension alone.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open Window (within)
variable {A : Vocabulary} {i : Nat} {p f a : BForm}

def separators (i : Nat) (A : Vocabulary) (p f : BForm) :=
  ((exclusions i A f).filter fun d => sat (conj p d)).map neg

def checkConservative (i : Nat) (A : Vocabulary) (p f : BForm) : Bool :=
  (separators i A p f).isEmpty

theorem separators_iff :
    a ∈ separators i A p f ↔
    ∃ d ∈ exclusions i A f, FibExt.Sat (conj p d) ∧ neg d=a := by
  simp only [separators,List.mem_map,List.mem_filter,sat_iff,and_assoc]

theorem separator (l : A i=true) (e : a ∈ separators i A p f) :
    uses A a=true ∧ Entails (join (single p) (single f)) a ∧ ¬Entails (single p) a := by
  obtain ⟨d,z,⟨D,r,w,h,m,u,k⟩,rfl⟩ := separators_iff.mp e
  obtain ⟨b,c⟩ := excluded.mp z
  refine ⟨descriptions_old l (columns_old A f) d b,?_,fun y =>
    y r h m w (single_iff.mpr u) k⟩
  intro H s x n v q j
  exact c ⟨H,s,v,x,n,single_iff.mp (join_iff.mp q).2,j⟩

theorem empty_list_iff {D : Type} (L : List D) : L.isEmpty=true ↔ ∀ a, a ∉ L := by
  cases L with
  | nil => exact ⟨fun _ => List.not_mem_nil,fun _ => rfl⟩
  | cons a l => exact ⟨(fun p => by cases p),fun z => False.elim (z a (.head _))⟩

theorem check_projection (i : Nat) (A : Vocabulary) (p f : BForm) :
    checkConservative i A p f=true ↔ Entails (single p) (project i A f) := by
  rw [checkConservative,empty_list_iff]
  constructor
  · intro e D s h m v w
    exact (project_iff ..).mpr fun d z k => e (neg d)
      (separators_iff.mpr ⟨d,z,⟨D,s,v,h,m,single_iff.mp w,k⟩,rfl⟩)
  · intro e a k
    obtain ⟨d,z,⟨D,s,v,h,m,j,k⟩,_⟩ := separators_iff.mp k
    exact (project_iff ..).mp (e s h m v (single_iff.mpr j)) d z k

theorem check_conservative_iff (l : A i=true) (o : uses A p=true)
    (z : within 0 f=true) :
    checkConservative i A p f=true ↔ Conservative A (single p) (single f) :=
  (check_projection ..).trans (conservative_iff l ((single_over ..).mpr o) z).symm

theorem diagnosis (l : A i=true) (o : uses A p=true) (z : within 0 f=true) :
    ¬Conservative A (single p) (single f) ↔
    ∃ a ∈ separators i A p f, uses A a=true ∧
      Entails (join (single p) (single f)) a ∧ ¬Entails (single p) a := by
  constructor
  · intro e
    have d : ¬ ∀ a, a ∉ separators i A p f :=
      fun b => e ((check_conservative_iff l o z).mp ((empty_list_iff ..).mpr b))
    obtain ⟨a,k⟩ := Classical.not_forall.mp d
    have j := Classical.byContradiction k
    exact ⟨a,j,separator l j⟩
  · rintro ⟨a,_,u,b,d⟩ q
    exact d ((q a u).mp b)

/-- An unguarded call to checkConservative assumes the three displayed
    checks. This variant rejects inputs outside its completeness statement. -/
def audit (i : Nat) (A : Vocabulary) (p f : BForm) : Option (List BForm) :=
  if A i && uses A p && within 0 f then some (separators i A p f) else none

theorem audit_iff (i : Nat) (A : Vocabulary) (p f : BForm) :
    audit i A p f=some [] ↔ A i=true ∧ uses A p=true ∧ within 0 f=true ∧
      Conservative A (single p) (single f) := by
  have e (L : List BForm) : L=[] ↔ L.isEmpty=true := by cases L <;> simp [List.isEmpty]
  rw [audit]
  split
  · rename_i b
    simp only [Bool.and_eq_true] at b
    rw [Option.some.injEq,e]
    simp only [b.1.1,b.1.2,b.2,true_and]
    exact check_conservative_iff b.1.1 b.1.2 b.2
  · rename_i b
    simp only [Bool.and_eq_true] at b
    exact ⟨(fun w => by cases w),fun e => False.elim (b ⟨⟨e.1,e.2.1⟩,e.2.2.1⟩)⟩

end Foundations.ConservativeHistory
