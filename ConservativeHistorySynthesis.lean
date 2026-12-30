import ConservativeHistoryTables
/-!
# Synthesizing expansions of old histories

Enumerate the possible old descriptions of p. For each one, enumerate
Boolean assignments to the finite cells from Tables.grid. A successful
assignment gives the new atom values on the original frame. The test avoids
generating the additional boxes in the equivalent uniformity formula.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open Window (Key Profile keys within unique)
variable {H : Type} {s : Slice H} {v : Val H} {h : H}
  {A : Vocabulary} {i : Nat} {p f : BForm} {b : Profile}

namespace Tables

def shapes (i : Nat) (A : Vocabulary) (p f : BForm) : List Profile :=
  let tests := observations i (columns A (conj p f))
  (Tableau.Enum.assignments tests).filter fun b => sat (conj p (cube i b tests))

def works (i : Nat) (A : Vocabulary) (p f : BForm) (b : Profile) (d : Layout) :=
  eval i A (columns A (conj p f)) b d b 0 f

def check (i : Nat) (A : Vocabulary) (p f : BForm) :=
  let L := columns A (conj p f)
  (shapes i A p f).all fun b => (layouts i A L f).any (works i A p f b)

theorem check_iff (o : uses A p=true) (z : within 0 p=true) (l : within 0 f=true) (i : Nat) :
    check i A p f=true ↔ ModelConservative A (single p) (single f) := by
  simp only [check,List.all_eq_true,List.any_eq_true]
  constructor
  · intro e H s h m v a
    let L := columns A (conj p f)
    obtain ⟨b,u,d⟩ := fit s v h (observations i L)
    have q : b ∈ shapes i A p f := List.mem_filter.mpr ⟨u,(sat_iff _).mpr
      ⟨H,s,v,h,m,single_iff.mp a,fits_iff.mp d⟩⟩
    obtain ⟨w,_,k⟩ := e b q
    have r := fill_agrees i A L s v w
    exact ⟨_,r,join_iff.mpr ⟨single_iff.mpr ((same_frame r o _ _).mp (single_iff.mp a)),
      single_iff.mpr ((start m d w l).mp k)⟩⟩
  · intro e b d
    obtain ⟨D,s,v,h,m,a,t⟩ := (sat_iff _).mp (List.mem_filter.mp d).2
    obtain ⟨w,r,u⟩ := force_uniform i o z l e s h m v (single_iff.mpr a)
    have y := single_iff.mp (join_iff.mp u).2
    obtain ⟨g,x,j⟩ := realize m i (columns_old A (conj p f)) r ((uniform_iff ..).mp y.2) l y.1
    exact ⟨g,x,(start m (fits_iff.mpr t) g l).mpr j⟩

theorem agrees (a : A i=true) (o : uses A p=true) (z : within 0 p=true)
    (l : within 0 f=true) : check i A p f=checkModel i A p f :=
  Bool.eq_iff_iff.mpr ((check_iff o z l i).trans (check_model_iff a o z l).symm)

/-- Select a table or report that no table works for this old description. -/
def first (test : Layout → Bool) : List Layout → Option Layout
  | [] => none
  | d::l => if test d then some d else first test l

theorem first_some {test : Layout → Bool} {l : List Layout} {d : Layout}
    (e : first test l=some d) : d ∈ l ∧ test d=true := by
  induction l with
  | nil => cases e
  | cons x L ih =>
    rw [first] at e
    split at e
    · cases e
      exact ⟨.head _,by assumption⟩
    · exact ⟨.tail _ (ih e).1,(ih e).2⟩

theorem first_none (test : Layout → Bool) (l : List Layout) :
    first test l=none ↔ ¬∃ d ∈ l, test d=true := by
  induction l with
  | nil => simp [first]
  | cons x L ih =>
    rw [first]
    split
    · rename_i p
      exact ⟨(fun e => by cases e),fun z => False.elim (z ⟨x,.head _,p⟩)⟩
    · rename_i p
      rw [ih]
      constructor
      · rintro e ⟨d,j,k⟩
        rcases List.mem_cons.mp j with rfl|v
        · exact p k
        · exact e ⟨d,v,k⟩
      · exact fun e ⟨d,j,k⟩ => e ⟨d,.tail _ j,k⟩

def choose (i : Nat) (A : Vocabulary) (p f : BForm) (b : Profile) :=
  first (works i A p f b) (layouts i A (columns A (conj p f)) f)

/-- The displayed profile can be supplied by any old model with this
    description, even one with many copies of each old history. -/
theorem chosen {d : Layout} (m : Memory s)
    (e : Fits (observations i (columns A (conj p f))) s v h b)
    (z : within 0 f=true) (a : choose i A p f b=some d) :
    Agrees A v (fill i A (columns A (conj p f)) s v d) ∧
    dst s (fill i A (columns A (conj p f)) s v d) f 0 h :=
  ⟨fill_agrees i A _ s v d,(start m e d z).mp (first_some a).2⟩

theorem failed (o : uses A p=true) (z : within 0 p=true) (l : within 0 f=true) (i : Nat) :
    ¬ModelConservative A (single p) (single f) ↔
    ∃ b ∈ shapes i A p f, choose i A p f b=none := by
  rw [← check_iff o z l i]
  simp only [check,List.all_eq_true,List.any_eq_true,choose,first_none]
  constructor
  · intro h
    obtain ⟨b,p⟩ := Classical.not_forall.mp h
    exact ⟨b,Classical.byContradiction (fun z => p fun v => False.elim (z v)),fun e => p fun _ => e⟩
  · exact fun ⟨b,p,q⟩ e => q (e b p)

/-- Diagnostic columns are ordered as in the observation and cell lists.
    For each possible old point list the designated tuple and either a
    selected table of (old tuple, new tuple) pairs or a failure. -/
def examples (i : Nat) (A : Vocabulary) (p f : BForm) :=
  let L := columns A (conj p f)
  let N := unique ((keys 0 f).filter fun k => !(A k.1))
  (shapes i A p f).map fun b =>
    (L.map b, (rows i L b).map (fun c => L.map c),
     (choose i A p f b).map fun d => (rows i L b).map fun c =>
       (L.map c,N.map fun k => d (cube i c L,k)))

end Tables

def analyze (i : Nat) (A : Vocabulary) (p f : BForm) : Option (Bool × Bool) :=
  if A i && uses A p && within 0 p && within 0 f then
    some (checkConservative i A p f,Tables.check i A p f)
  else none

theorem analyze_eq (i : Nat) (A : Vocabulary) (p f : BForm) :
    analyze i A p f=both i A p f := by
  unfold analyze both
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := z
    rw [Tables.agrees a b c d]
  · rfl

theorem analyze_iff {a b : Bool} :
    analyze i A p f=some (a,b) ↔ A i=true ∧ uses A p=true ∧ within 0 p=true ∧ within 0 f=true ∧
      (a=true ↔ Conservative A (single p) (single f)) ∧
      (b=true ↔ ModelConservative A (single p) (single f)) := by
  rw [analyze_eq,both_iff]

end Foundations.ConservativeHistory
