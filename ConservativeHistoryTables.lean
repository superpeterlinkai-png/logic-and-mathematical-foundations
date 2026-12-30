import ConservativeHistoryModel
/-!
# Finite tables of values for new letters

A cell contains one old tuple and one new letter/time pair. A table may be
chosen separately for each old point together with its initial class. The
choice is shared by all histories of that class. No single definition is
assumed to work independently of the underlying model.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open FibArity (possible possible_iff)
open Window (Key Profile keys within unique mem_unique)
variable {H : Type} {s : Slice H} {v w : Val H}
  {h x : H} {A : Vocabulary} {i t : Nat} {p f a : BForm}
  {L : List BForm} {b c : Profile}

namespace Tables

abbrev Cell := BForm × Key
abbrev Layout := Cell → Bool

def Fits (L : List BForm) (s : Slice H) (v : Val H) (x : H) (b : Profile) :=
  ∀ a ∈ L, b a=true ↔ dst s v a 0 x

theorem fits_iff : Fits L s v x b ↔ dst s v (cube i b L) 0 x := (cube_iff ..).symm

theorem fit (s : Slice H) (v : Val H) (x : H) (L : List BForm) :
    ∃ b ∈ Tableau.Enum.assignments L, Fits L s v x b := by
  obtain ⟨a,e,d⟩ := covered s v x 0 L
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp e
  exact ⟨b,k,fits_iff.mpr d⟩

theorem cube_eq (i : Nat) (e : Fits L s v x b) (z : Fits L s v x c) :
    cube i b L=cube i c L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have q := Bool.eq_iff_iff.mpr ((e g (.head _)).trans (z g (.head _)).symm)
    have d := ih (fun _ p => e _ (.tail _ p)) (fun _ p => z _ (.tail _ p))
    rw [cube,cube,q,d]

noncomputable def label (i : Nat) (L : List BForm) (s : Slice H) (v : Val H) (x : H) :=
  cube i (fit s v x L).choose L

theorem label_mem (i : Nat) (L : List BForm) (s : Slice H) (v : Val H) (x : H) :
    label i L s v x ∈ cubes i L :=
  List.mem_map.mpr ⟨_,(fit s v x L).choose_spec.1,rfl⟩

theorem label_holds (i : Nat) (L : List BForm) (s : Slice H) (v : Val H) (x : H) :
    dst s v (label i L s v x) 0 x := fits_iff.mp (fit s v x L).choose_spec.2

def grid (i : Nat) (A : Vocabulary) (L : List BForm) (f : BForm) : List Cell :=
  Tableau.Enum.cross Prod.mk (cubes i L)
    (unique ((keys 0 f).filter fun k => !(A k.1)))

def layouts (i : Nat) (A : Vocabulary) (L : List BForm) (f : BForm) : List Layout :=
  Tableau.Enum.assignments (grid i A L f)

noncomputable def fill (i : Nat) (A : Vocabulary) (L : List BForm) (s : Slice H)
    (v : Val H) (d : Layout) : Val H :=
  fun j t x => if A j then v j t x else d (label i L s v x,(j,t))=true

theorem fill_agrees (i : Nat) (A : Vocabulary) (L : List BForm) (s : Slice H)
    (v : Val H) (d : Layout) : Agrees A v (fill i A L s v d) :=
  fun _ z _ _ => by simp [fill,z]

/-- Encode one uniform expansion by a finite table, without any choices
    about the infinitely many atom/time pairs outside the formula. -/
theorem represent (i : Nat) (o : Over A (listed L)) (e : Agrees A v w)
    (u : Uniform L (columns (complement A) f) s w h) :
    ∃ d ∈ layouts i A L f, ∀ x, s 0 h x → ∀ k ∈ keys 0 f,
      fill i A L s v d k.1 k.2 x ↔ w k.1 k.2 x := by
  let B (j : Cell) := ∃ y, s 0 h y ∧ dst s v j.1 0 y ∧ w j.2.1 j.2.2 y
  letI : ∀ j, Decidable (B j) := fun _ => Classical.propDecidable _
  obtain ⟨d,l,q⟩ := Tableau.Enum.assignments_agree (fun j => decide (B j)) (grid i A L f)
  refine ⟨d,l,?_⟩
  intro x r k t
  by_cases z : A k.1=true
  · rw [fill,if_pos z]
    exact e _ z _ _
  · have j : complement A k.1=true := (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr z)
    have a := label_mem i L s v x
    have g : (label i L s v x,k) ∈ grid i A L f :=
      Tableau.Enum.cross_mem Prod.mk a ((mem_unique ..).mpr (List.mem_filter.mpr ⟨t,j⟩))
    rw [fill,if_neg z,q _ g,decide_eq_true_eq]
    have c := label_holds i L s v x
    refine ⟨?_,fun d => ⟨x,r,c,d⟩⟩
    rintro ⟨y,b,m,d⟩
    have eq := ((agrees_match e o s x).symm.trans (matching a c m)).trans
      (agrees_match e o s y)
    exact (column_match (u _ _ r b eq) t j).mpr d

theorem realize (m : Memory s) (i : Nat) (o : Over A (listed L)) (e : Agrees A v w)
    (u : Uniform L (columns (complement A) f) s w h)
    (l : within 0 f=true) (z : dst s w f 0 h) :
    ∃ d ∈ layouts i A L f, dst s (fill i A L s v d) f 0 h := by
  obtain ⟨d,k,g⟩ := represent i o e u
  let R (x y : H) := s 0 h x ∧ x=y
  have a : Initial s s R := by
    constructor <;> rintro x _ ⟨b,rfl⟩ y p <;> exact ⟨y,p,(m.eqv 0).trans b p,rfl⟩
  refine ⟨d,k,(window_transfer a l ?_ (show R h h from ⟨(m.eqv 0).refl _,rfl⟩)).mpr z⟩
  rintro x _ ⟨b,rfl⟩
  exact g _ b

/-- Finite values are indexed by the currently observed old tuple. -/
def rows (i : Nat) (L : List BForm) (b : Profile) : List Profile :=
  (Tableau.Enum.assignments L).filter fun c => b (possible (cube i c L))

theorem rows_iff (e : Fits (observations i L) s v h b)
    (z : c ∈ Tableau.Enum.assignments L) :
    c ∈ rows i L b ↔ ∃ x, s 0 h x ∧ Fits L s v x c := by
  have k := e (possible (cube i c L)) (List.mem_append_of_mem_right _
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨c,z,rfl⟩,rfl⟩))
  rw [rows,List.mem_filter,and_iff_right z,k,possible_iff]
  exact exists_congr fun _ => and_congr Iff.rfl fits_iff.symm

def eval (i : Nat) (A : Vocabulary) (L : List BForm) (b : Profile) (d : Layout) :
    Profile → Nat → BForm → Bool
  | c,t,atom j => if A j then c (column (j,t)) else d (cube i c L,(j,t))
  | c,t,neg a => !(eval i A L b d c t a)
  | c,t,conj a f => eval i A L b d c t a && eval i A L b d c t f
  | c,t,next a => eval i A L b d c (t+1) a
  | _,t,box a => (rows i L b).all fun z => eval i A L b d z t a
  | _,_,untilF _ _ => false

theorem eval_iff (m : Memory s) (e : Fits (observations i L) s v h b)
    (d : Layout) (z : within t a=true)
    (o : ∀ k ∈ keys t a, A k.1=true → column k ∈ L)
    (j : s 0 h x) (q : Fits L s v x c) :
    eval i A L b d c t a=true ↔ dst s (fill i A L s v d) a t x := by
  induction a generalizing t x c with
  | atom k =>
    simp only [eval,dst,fill]
    split
    · exact (q _ (o (k,t) (.head _) (by assumption))).trans (column_iff ..)
    · rw [label,cube_eq i (fit s v x L).choose_spec.2 q]
  | neg _ ih =>
    rw [eval,Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (ih z o j q)
  | next _ ih => exact ih z o j q
  | conj a f ih jh =>
    obtain ⟨p,k⟩ := (Bool.and_eq_true ..).mp z
    rw [eval,Bool.and_eq_true]
    exact and_congr (ih p (fun _ w => o _ (List.mem_append_of_mem_left _ w)) j q)
      (jh k (fun _ w => o _ (List.mem_append_of_mem_right _ w)) j q)
  | box a ih =>
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at z
    obtain ⟨rfl,k⟩ := z
    rw [eval,List.all_eq_true]
    constructor
    · intro g y r
      obtain ⟨p,l,u⟩ := fit s v y L
      have t := (m.eqv 0).trans j r
      exact (ih k o t u).mp (g p ((rows_iff e l).mpr ⟨y,t,u⟩))
    · intro g p l
      obtain ⟨y,t,u⟩ := (rows_iff e (List.mem_filter.mp l).1).mp l
      exact (ih k o t u).mpr (g y ((m.eqv 0).trans ((m.eqv 0).symm j) t))
  | untilF _ _ _ _ => cases z

theorem start (m : Memory s) (e : Fits (observations i (columns A (conj p f))) s v h b)
    (d : Layout) (z : within 0 f=true) :
    eval i A (columns A (conj p f)) b d b 0 f=true ↔
      dst s (fill i A (columns A (conj p f)) s v d) f 0 h :=
  eval_iff m e d z (fun _ w t => column_mem (List.mem_append_of_mem_right _ w) t)
    ((m.eqv 0).refl _) (fun _ a => e _ (List.mem_append_of_mem_left _ a))

end Tables
end Foundations.ConservativeHistory
