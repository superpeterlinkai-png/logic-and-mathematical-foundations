import Agency
import Recall
/- A finite decision test for interpreted systems. Representative choice
   is needed only in the proof, not in the test. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Tableau

open Agency Recall
deriving instance DecidableEq for Mode
deriving instance DecidableEq for Formula

variable {A B I H : Type}

/-- Repetitions are harmless. Length gives an explicit upper bound. -/
class Enum (A : Type) where
  vals : List A
  all : ∀ a, a ∈ vals

namespace Enum

def cross (g : A → B → H) : List A → List B → List H
  | [], _ => []
  | a :: xs, ys => ys.map (g a) ++ cross g xs ys

theorem cross_length (g : A → B → H) (xs : List A) (ys : List B) :
    (cross g xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    rw [cross, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem cross_mem (g : A → B → H) {x : A} {y : B} {xs : List A} {ys : List B}
    (hx : x ∈ xs) (hy : y ∈ ys) : g x y ∈ cross g xs ys := by
  induction hx with
  | head => exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  | tail _ _ ih => exact List.mem_append_of_mem_right _ ih

instance bool : Enum Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

instance prod [Enum A] [Enum B] : Enum (A × B) :=
  ⟨cross Prod.mk vals vals, fun x => cross_mem Prod.mk (all x.1) (all x.2)⟩

def select (P : A → Prop) [DecidablePred P] : List A → List (Subtype P)
  | [] => []
  | x :: xs => if h : P x then ⟨x, h⟩ :: select P xs else select P xs

theorem select_mem (P : A → Prop) [DecidablePred P] {x : A} (h : P x)
    {xs : List A} (m : x ∈ xs) : (⟨x, h⟩ : Subtype P) ∈ select P xs := by
  induction m with
  | head => rw [select, dif_pos h]; exact .head _
  | tail a _ ih =>
    rw [select]
    split
    · exact .tail _ ih
    · exact ih

theorem select_length (P : A → Prop) [DecidablePred P] (xs : List A) :
    (select P xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [select, List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

instance subtype [Enum A] {P : A → Prop} [DecidablePred P] : Enum (Subtype P) :=
  ⟨select P vals, fun x => select_mem P x.property (all _)⟩

def columns [DecidableEq A] (xs : List A) : Enum {x // x ∈ xs} :=
  ⟨select (fun a => a ∈ xs) xs, fun x => select_mem (fun a => a ∈ xs) x.property x.property⟩

def assignments [DecidableEq A] [Enum B] [Inhabited B] : List A → List (A → B)
  | [] => [fun _ => default]
  | a :: xs => cross (fun b f i => if i = a then b else f i) vals (assignments xs)

theorem assignments_length [DecidableEq A] [Enum B] [Inhabited B] (xs : List A) :
    (assignments (B := B) xs).length = (vals (A := B)).length ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [assignments, cross_length, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem assignments_agree [DecidableEq A] [Enum B] [Inhabited B] (f : A → B)
    (xs : List A) : ∃ g ∈ assignments xs, ∀ i, i ∈ xs → g i = f i := by
  induction xs with
  | nil => exact ⟨_, .head _, fun _ h => by cases h⟩
  | cons a xs ih =>
    obtain ⟨g, m, eq⟩ := ih
    refine ⟨_, cross_mem (fun b (t : A → B) i => if i = a then b else t i) (all (f a)) m, ?_⟩
    intro i hi
    by_cases ia : i = a
    · subst i; exact if_pos rfl
    · exact (if_neg ia).trans (eq i ((List.mem_cons.mp hi).resolve_left ia))

instance arrow [DecidableEq A] [Enum A] [Enum B] [Inhabited B] : Enum (A → B) where
  vals := assignments vals
  all f := by
    obtain ⟨g, m, eq⟩ := assignments_agree f vals
    have e : g = f := funext (fun i => eq i (all i))
    rw [← e]; exact m

local instance allDec [Enum A] (P : A → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ x ∈ vals, P x)
    ⟨fun h x => h x (all x), fun h x _ => h x⟩

local instance someDec [Enum A] (P : A → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ x ∈ vals, P x)
    ⟨fun ⟨x, _, p⟩ => ⟨x, p⟩, fun ⟨x, p⟩ => ⟨x, all x, p⟩⟩

local instance eqDec [Enum A] [DecidableEq B] : DecidableEq (A → B) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) ⟨funext, fun e => congrFun e⟩

end Enum

attribute [local instance] Enum.allDec Enum.someDec Enum.eqDec

def parts : Formula I → List (Formula I)
  | .atom a => [.atom a]
  | .neg p => .neg p :: parts p
  | .both p q => .both p q :: (parts p ++ parts q)
  | .modal a p => .modal a p :: parts p
  | .next p => .next p :: parts p
  | .untilF p q => .untilF p q :: (parts p ++ parts q)

theorem self_part (p : Formula I) : p ∈ parts p := by
  cases p <;> exact .head _

abbrev Col (f : Formula I) := {p // p ∈ parts f}

local instance columnEnum [DecidableEq I] {f : Formula I} : Enum (Col f) :=
  Enum.columns (parts f)

abbrev Bits (f : Formula I) := Col f → Bool
abbrev Core (f : Formula I) := Bits f × (I → Bool)
def top : Formula I → Option (Mode I)
  | .modal a _ => some a
  | _ => none

abbrev Grand (f : Formula I) := {j : Col f // top j.val = some .grand}
abbrev Mask (f : Formula I) := Grand f → Bool
abbrev Row (f : Formula I) := Core f × (Mask f × Mask f)
abbrev Table (f : Formula I) := Row f → Bool

structure Holders (I : Type) where
  l : I
  r : I
  alone : l = r → ∀ i, i = l

def other [DecidableEq I] (i : I) : (is : List I) → {k : I // i = k → ∀ j ∈ is, j = i}
  | [] => ⟨i, fun _ _ h => by cases h⟩
  | j :: js =>
    if h : j = i then
      ⟨(other i js).val, by
        intro eq u hu
        cases List.mem_cons.mp hu with
        | inl e => exact e.trans h
        | inr m => exact (other i js).property eq u m⟩
    else ⟨j, fun e => False.elim (h e.symm)⟩

def holders [DecidableEq I] [Enum I] (i : I) : Holders I :=
  ⟨i, (other i Enum.vals).val, fun e j => (other i Enum.vals).property e j (Enum.all j)⟩

/-- Any subtree contributes its entire list. -/
theorem downward {p f : Formula I} (h : p ∈ parts f) :
    ∀ q ∈ parts p, q ∈ parts f := by
  have split {x : Formula I} {xs ys : List (Formula I)} (hx : x ∈ xs ++ ys) :
      x ∈ xs ∨ x ∈ ys := by
    induction xs with
    | nil => exact .inr hx
    | cons y xs ih =>
      cases hx with
      | head => exact .inl (.head _)
      | tail _ m =>
        cases ih m with
        | inl e => exact .inl (.tail _ e)
        | inr e => exact .inr e
  induction f with
  | atom a =>
    cases h with
    | head => exact fun _ m => m
    | tail _ e => cases e
  | neg a ih | next a ih | modal _ a ih =>
    cases h with
    | head => exact fun _ m => m
    | tail _ e => exact fun q m => .tail _ (ih e q m)
  | both a b ih jh | untilF a b ih jh =>
    cases h with
    | head => exact fun _ m => m
    | tail _ e =>
      cases split e with
      | inl ha => exact fun q m => .tail _ (List.mem_append_of_mem_left _ (ih ha q m))
      | inr hb => exact fun q m => .tail _ (List.mem_append_of_mem_right _ (jh hb q m))

/-- Interpreted-system semantics on the unmodified frame of Recall. -/
structure Model (I H : Type) where
  slice : Slice H
  frame : Expansion I slice
  atom : Val H

namespace Model

def Rel (M : Model I H) (n : Nat) : Mode I → H → H → Prop
  | .box => M.slice n
  | .stit i => M.frame.act i n
  | .grand => fun h g => ∀ i, M.frame.act i n h g
  | .ought i => M.frame.ought i n

def Holds (M : Model I H) : Formula I → H → Nat → Prop
  | .atom p, h, n => M.atom p n h
  | .neg p, h, n => ¬ Holds M p h n
  | .both p q, h, n => Holds M p h n ∧ Holds M q h n
  | .modal a p, h, n => ∀ g, M.Rel n a h g → Holds M p g n
  | .next p, h, n => Holds M p h (n+1)
  | .untilF p q, h, n => Until (Holds M p h) (Holds M q h) n

theorem until_step (M : Model I H) (h : H) (n : Nat) (p q : Formula I) :
    M.Holds (.untilF p q) h n ↔
      M.Holds p h n ∨ (M.Holds q h n ∧ M.Holds (.untilF p q) h (n+1)) := by
  simp only [Holds, Until]
  constructor
  · rintro ⟨k, le, hit, ok⟩
    cases Nat.eq_or_lt_of_le le with
    | inl e => exact .inl (e.symm ▸ hit)
    | inr lt => exact .inr ⟨ok n (Nat.le_refl _) lt, k, lt, hit,
        fun j hj => ok j (Nat.le_trans (Nat.le_succ n) hj)⟩
  · rintro (hit | ⟨now, k, le, hit, ok⟩)
    · exact ⟨n, Nat.le_refl _, hit, fun j lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩
    · refine ⟨k, by omega, hit, ?_⟩
      intro j lo hi
      cases Nat.eq_or_lt_of_le lo with
      | inl e => exact e ▸ now
      | inr lt => exact ok j lt hi

end Model

def Sat (f : Formula I) : Prop :=
  ∃ (H : Type) (M : Model I H) (h : H) (n : Nat), M.Holds f h n

variable [DecidableEq I] {f : Formula I}

def readBit (x : Row f) (p : Formula I) : Prop :=
  (if h : p ∈ parts f then x.1.1 ⟨p,h⟩ else false) = true

def code (a : Mode I) (x : Core f) : Bits f :=
  fun j => if top j.val = some a then x.1 j else false

def color (x : Core f) : Mask f := fun j => x.1 j.val

theorem color_iff (x y : Core f) :
    color x = color y ↔ code .grand x = code .grand y := by
  constructor
  · intro h
    funext j
    unfold code
    by_cases e : top j.val = some .grand
    · rw [if_pos e,if_pos e]
      exact congrFun h ⟨j,e⟩
    · rw [if_neg e,if_neg e]
  · intro h
    funext j
    have eq := congrFun h j.val
    unfold code at eq
    rw [if_pos j.property,if_pos j.property] at eq
    exact eq

def action (i : I) (x : Core f) := (x.2 i, code (.stit i) x)

def Act (d : Holders I) (i : I) (x y : Row f) : Prop :=
  action i x.1 = action i y.1 ∧
    (i = d.l → x.2.1 = y.2.1) ∧ (i = d.r → x.2.2 = y.2.2)

theorem actEq (d : Holders I) (i : I) : Equivalence (Act (f := f) d i) :=
  ⟨fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩,
   fun e => ⟨e.1.symm, fun h => (e.2.1 h).symm, fun h => (e.2.2 h).symm⟩,
   fun e k => ⟨e.1.trans k.1, fun h => (e.2.1 h).trans (k.2.1 h),
     fun h => (e.2.2 h).trans (k.2.2 h)⟩⟩

def Dom (d : Holders I) : Mode I → Row f → Row f → Prop
  | .box, _, _ => True
  | .stit i, x, y => Act d i x y
  | .grand, x, y => ∀ i, Act d i x y
  | .ought i, _, y => y.1.2 i = true

def Test (d : Holders I) (T : Table f) (x : Row f) : Formula I → Prop
  | .neg p => readBit x (.neg p) ↔ ¬ readBit x p
  | .both p q => readBit x (.both p q) ↔ readBit x p ∧ readBit x q
  | .modal a p => readBit x (.modal a p) ↔
      ∀ y, T y = true → Dom d a x y → readBit y p
  | _ => True

def Good (d : Holders I) (T : Table f) : Prop :=
  (∀ i : I, ∃ x, T x = true ∧ x.1.2 i = true) ∧
  (∀ u : I → Row f, (∀ i, T (u i) = true) →
    ∃ y, T y = true ∧ ∀ i, Act d i (u i) y) ∧
  ∀ x, T x = true → ∀ j : Col f, Test d T x j.val

def Link (x y : Row f) : Formula I → Prop
  | .next p => readBit x (.next p) ↔ readBit y p
  | .untilF p q => readBit x (.untilF p q) ↔
      readBit x p ∨ (readBit x q ∧ readBit y (.untilF p q))
  | _ => True

abbrev Point (d : Holders I) (f : Formula I) :=
  {z : Table f × Row f // Good d z.1 ∧ z.1 z.2 = true}

variable {d : Holders I}

def cells (d : Holders I) (f : Formula I) : Cells (Point d f) where
  same x y := x.val.1 = y.val.1
  joint x y := x.val.1 = y.val.1 ∧ ∀ i, Act d i x.val.2 y.val.2
  eqM := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  eqG := ⟨fun _ => ⟨rfl, fun i => (actEq d i).refl _⟩,
    fun e => ⟨e.1.symm, fun i => (actEq d i).symm (e.2 i)⟩,
    fun e k => ⟨e.1.trans k.1, fun i => (actEq d i).trans (e.2 i) (k.2 i)⟩⟩
  refines := fun h => h.1

def Coherent (x y : Point d f) := ∀ j : Col f, Link x.val.2 y.val.2 j.val

def Discharge (x : Row f) : Formula I → Prop
  | .untilF p q => ¬ readBit x (.untilF p q) ∨ readBit x p
  | _ => True

def pass (j : Col f) (x : Point d f) := Discharge x.val.2 j.val

def edge (d : Holders I) (f : Formula I) := (cells d f).MaxEdge Coherent

def stage (d : Holders I) (f : Formula I) := Elim.Stage (cells d f) (edge d f) pass

def Accept (d : Holders I) (f : Formula I) (n : Nat) : Prop :=
  ∃ x : Point d f, stage d f n x ∧ readBit x.val.2 f


local instance readDec (x : Row f) (p : Formula I) : Decidable (readBit x p) := by
  unfold readBit; infer_instance

local instance actDec (d : Holders I) (i : I) (x y : Row f) : Decidable (Act d i x y) := by
  unfold Act; infer_instance

local instance domDec [Enum I] (d : Holders I) (a : Mode I) (x y : Row f) :
    Decidable (Dom d a x y) := by
  cases a <;> unfold Dom <;> infer_instance

local instance testDec [Enum I] (d : Holders I) (T : Table f) (x : Row f) (p : Formula I) :
    Decidable (Test d T x p) := by
  cases p <;> unfold Test <;> infer_instance

local instance goodDec [Enum I] (d : Holders I) (T : Table f) : Decidable (Good d T) := by
  unfold Good; infer_instance

local instance linkDec (x y : Row f) (p : Formula I) : Decidable (Link x y p) := by
  cases p <;> unfold Link <;> infer_instance

local instance passDec (j : Col f) (x : Point d f) : Decidable (pass j x) := by
  unfold pass; cases j.val <;> unfold Discharge <;> infer_instance

local instance sameDec [Enum I] (x y : Point d f) : Decidable ((cells d f).same x y) := by
  change Decidable (x.val.1 = y.val.1); infer_instance

local instance jointDec [Enum I] (x y : Point d f) : Decidable ((cells d f).joint x y) := by
  change Decidable (x.val.1 = y.val.1 ∧ ∀ i, Act d i x.val.2 y.val.2)
  infer_instance

local instance cohDec (x y : Point d f) : Decidable (Coherent x y) := by
  unfold Coherent; infer_instance

local instance edgeDec [Enum I] (x y : Point d f) : Decidable (edge d f x y) := by
  unfold edge Cells.MaxEdge; infer_instance

def points [Enum I] (d : Holders I) (f : Formula I) : List (Point d f) := Enum.vals

theorem points_cover [Enum I] (x : Point d f) : x ∈ points d f := Enum.all x


namespace Search

variable [DecidableEq A] [Enum A]

def scan (P : A → Prop) [DecidablePred P] : List A := Enum.vals.filter (fun x => decide (P x))

theorem scan_iff (P : A → Prop) [DecidablePred P] (x : A) : x ∈ scan P ↔ P x := by
  rw [scan, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Enum.all x,h⟩⟩

def grow (R : A → A → Prop) [DecidableRel R] (G : A → Prop) [DecidablePred G] :
    Nat → List A
  | 0 => scan G
  | n+1 =>
    let prev := grow R G n
    scan (fun x => x ∈ prev ∨ ∃ y, R x y ∧ y ∈ prev)

variable (R : A → A → Prop) [DecidableRel R] (G : A → Prop) [DecidablePred G]

theorem grow_step (n : Nat) (x : A) :
    x ∈ grow R G (n+1) ↔ x ∈ grow R G n ∨ ∃ y, R x y ∧ y ∈ grow R G n :=
  scan_iff _ x

theorem grow_le (x : A) {n m : Nat} (le : n ≤ m) :
    x ∈ grow R G n → x ∈ grow R G m := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun e => (grow_step _ _ _ _).mpr (.inl (ih e))

theorem grow_sound (n : Nat) (x : A) : x ∈ grow R G n → Reach R G x := by
  induction n generalizing x with
  | zero => exact fun e => .hit ((scan_iff _ _).mp e)
  | succ n ih =>
    intro e
    cases (grow_step _ _ _ _).mp e with
    | inl h => exact ih _ h
    | inr h =>
      obtain ⟨y,xy,hy⟩ := h
      exact .step xy (ih y hy)

theorem grow_exact (x : A) :
    x ∈ grow R G (Enum.vals (A := A)).length ↔ Reach R G x := by
  let L := Enum.vals (A := A)
  refine ⟨grow_sound R G _ x, ?_⟩
  intro r
  have lower : ∀ n, x ∉ grow R G n → n ≤ Elim.count (fun y => y ∈ grow R G n) L := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro missed
      have sub : ∀ y, y ∈ grow R G n → y ∈ grow R G (n+1) :=
        fun y => grow_le R G y (Nat.le_succ _)
      have prev := ih (fun h => missed (sub _ h))
      obtain ⟨le,eq⟩ := Elim.count_compare (P := fun y => y ∈ grow R G (n+1))
        (Q := fun y => y ∈ grow R G n) sub L
      by_cases e : Elim.count (fun y => y ∈ grow R G n) L =
          Elim.count (fun y => y ∈ grow R G (n+1)) L
      · have incl : ∀ a, Reach R G a → a ∈ grow R G n := by
          intro a ha
          induction ha with
          | hit h => exact grow_le R G _ (Nat.zero_le _) ((scan_iff G _).mpr h)
          | step xy _ ih =>
            exact eq e _ (Enum.all _) ((grow_step R G _ _).mpr (.inr ⟨_,xy,ih⟩))
        exact False.elim (missed (sub x (incl x r)))
      · exact Nat.lt_of_le_of_lt prev (Nat.lt_of_le_of_ne le e)
  by_cases inL : x ∈ grow R G L.length
  · exact inL
  · let P := fun y => y ∈ grow R G L.length
    have upper := Elim.count_le (fun _ : A => True) L
    have low := lower _ inL
    obtain ⟨le,eq⟩ := Elim.count_compare (P := fun _ : A => True) (Q := P)
      (fun _ _ => True.intro) L
    exact eq (Nat.le_antisymm le (Nat.le_trans upper low)) x (Enum.all x) True.intro

def decReach (x : A) : Decidable (Reach R G x) :=
  if e : G x then isTrue (.hit e) else decidable_of_iff _ (grow_exact R G x)

end Search

attribute [local instance] Search.decReach

variable [Enum I]

local instance withinDec (P : Point d f → Prop) [DecidablePred P] (x y : Point d f) :
    Decidable (Elim.Within (edge d f) P x y) := by
  unfold Elim.Within; infer_instance

local instance worksDec (P : Point d f → Prop) [DecidablePred P] (x : Point d f) :
    Decidable (Elim.Works (edge d f) pass P x) := by
  unfold Elim.Works; infer_instance

local instance pruneDec (P : Point d f → Prop) [DecidablePred P] (x : Point d f) :
    Decidable (Elim.Prune (cells d f) (edge d f) pass P x) := by
  unfold Elim.Prune; infer_instance

/-- Materialize the previous stage once, outside the loop over vertices. -/
def survivors (d : Holders I) (f : Formula I) : Nat → List (Point d f)
  | 0 => points d f
  | n+1 =>
    let prev := survivors d f n
    Search.scan (Elim.Prune (cells d f) (edge d f) pass (fun x => x ∈ prev))

theorem survivors_iff (n : Nat) (x : Point d f) :
    x ∈ survivors d f n ↔ stage d f n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => True.intro, fun _ => points_cover x⟩
  | succ n ih =>
    have eq : (fun y => y ∈ survivors d f n) = stage d f n := funext fun y => propext (ih y)
    rw [survivors, Search.scan_iff, eq]
    exact Iff.rfl

def rounds (d : Holders I) (f : Formula I) : Nat := (points d f).length

theorem stable (d : Holders I) (f : Formula I) :
    ∀ x, stage d f (rounds d f) x → stage d f (rounds d f + 1) x := by
  obtain ⟨k, le, keep⟩ :=
    Elim.finite_stop (cells d f) (edge d f) pass (points d f) points_cover
  change k ≤ rounds d f at le
  generalize rounds d f = n at le ⊢
  induction le with
  | refl => exact keep
  | step _ ih => exact Elim.prune_mono _ _ _ ih

def run (d : Holders I) (f : Formula I) : Bool :=
  (survivors d f (rounds d f)).any (fun x => decide (readBit x.val.2 f))

theorem run_iff (d : Holders I) (f : Formula I) :
    run d f = true ↔ Accept d f (rounds d f) := by
  rw [run, List.any_eq_true]
  simp only [Accept, survivors_iff, decide_eq_true_eq]


/- Soundness. Any stable collection gives a D0–D8 frame. -/
namespace Realize

variable {P : Point d f → Prop}
  (keep : ∀ x, P x → Elim.Prune (cells d f) (edge d f) pass P x)

def path (keep : ∀ x, P x → Elim.Prune (cells d f) (edge d f) pass P x) :
    Paths (Subtype P) (Col f) :=
  Elim.livePaths (cells d f) (edge d f) pass ((cells d f).max_lifts Coherent)
    Enum.vals Enum.all P keep

def label (keep : ∀ x, P x → Elim.Prune (cells d f) (edge d f) pass P x) :
    Labels (path keep) I where
  bit x := readBit x.val.val.2
  act i x y := Act d i x.val.val.2 y.val.val.2
  allowed i x := x.val.val.2.1.2 i = true

theorem domain (a : Mode I) (x y : Subtype P) :
    (label keep).domain a x y ↔
      x.val.val.1 = y.val.val.1 ∧ Dom d a x.val.val.2 y.val.val.2 := by
  cases a with
  | box => exact ⟨fun h => ⟨h,True.intro⟩,And.left⟩
  | stit _ | grand | ought _ => exact Iff.rfl

theorem member (x : Subtype P) (y : Row f) (m : x.val.val.1 y = true) :
    ∃ z : Subtype P, z.val.val.1 = x.val.val.1 ∧ z.val.val.2 = y := by
  let u : Point d f := ⟨(x.val.val.1,y), x.val.property.1,m⟩
  exact ⟨⟨u,(keep _ x.property u rfl).1⟩,rfl,rfl⟩

theorem checked (p : Formula I) (hs : p ∈ parts f) : (label keep).Checked p := by
  have ok (x : Subtype P) : Test d x.val.val.1 x.val.val.2 p :=
    x.val.property.1.2.2 _ x.val.property.2 ⟨p,hs⟩
  induction p with
  | atom _ => exact True.intro
  | neg p ih =>
    exact ⟨ih (downward hs p (.tail _ (self_part p))) (fun x =>
      x.val.property.1.2.2 _ x.val.property.2 ⟨p,downward hs p (.tail _ (self_part p))⟩), ok⟩
  | both p q ih jh =>
    have a := downward hs p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
    have b := downward hs q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))
    exact ⟨ih a (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨p,a⟩),
      jh b (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨q,b⟩),ok⟩
  | modal a p ih =>
    have b := downward hs p (.tail _ (self_part p))
    refine ⟨ih b (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨p,b⟩), fun x => ?_⟩
    have k := ok x
    rw [Test] at k
    refine k.trans ⟨?_,?_⟩
    · intro all y hy
      obtain ⟨same,dom⟩ := (domain keep _ _ _).mp hy
      exact all _ (same.symm ▸ y.val.property.2) dom
    · intro all y m dom
      obtain ⟨z,eq,r⟩ := member keep x y m
      have bit : readBit z.val.val.2 p :=
        all z ((domain keep _ _ _).mpr ⟨eq.symm,r.symm ▸ dom⟩)
      exact r ▸ bit
  | next p ih =>
    have b := downward hs p (.tail _ (self_part p))
    exact ⟨ih b (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨p,b⟩),
      fun _ _ e => e.1 ⟨_,hs⟩⟩
  | untilF p q ih jh =>
    have a := downward hs p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
    have b := downward hs q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))
    exact ⟨ih a (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨p,a⟩),
      jh b (fun x => x.val.property.1.2.2 _ x.val.property.2 ⟨q,b⟩),
      fun _ _ e => e.1 ⟨_,hs⟩, ⟨⟨_,hs⟩,fun _ h => h⟩⟩


theorem sameEq (n : Nat) :
    Equivalence (fun h g => (path keep).Same h g n) := by
  let c := (path keep).cells
  exact ⟨fun _ => ⟨c.eqM.refl _,fun _ _ => c.eqG.refl _⟩,
    fun h => ⟨c.eqM.symm h.1,fun k hk => c.eqG.symm (h.2 k hk)⟩,
    fun h q => ⟨c.eqM.trans h.1 q.1,fun k hk => c.eqG.trans (h.2 k hk) (q.2 k hk)⟩⟩

theorem independent (x : Subtype P) (u : I → Subtype P)
    (same : ∀ i, (path keep).cells.same x (u i)) :
    ∃ y : Subtype P, (path keep).cells.same x y ∧ ∀ i, (label keep).act i (u i) y := by
  have p (i : I) : x.val.val.1 (u i).val.val.2 = true := by
    have e : x.val.val.1 = (u i).val.val.1 := same i
    rw [e]; exact (u i).val.property.2
  obtain ⟨y,m,a⟩ := x.val.property.1.2.1 (fun i => (u i).val.val.2) p
  obtain ⟨z,eq,r⟩ := member keep x y m
  exact ⟨z,eq.symm,fun i => show Act d i (u i).val.val.2 z.val.val.2 from r.symm ▸ a i⟩

def system (keep : ∀ x, P x → Elim.Prune (cells d f) (edge d f) pass P x) :
    Model I (path keep).History where
  slice n h g := (path keep).Same h g n
  atom p n h := (label keep).bit (h.atTime n) (.atom p)
  frame := {
    act := fun i n h g =>
      (path keep).Same h g n ∧ (label keep).act i (h.atTime n) (g.atTime n)
    ought := fun i n h g =>
      (path keep).Same h g n ∧ (label keep).allowed i (g.atTime n)
    boxEq := sameEq keep
    actEq := fun i n =>
      ⟨fun _ => ⟨(sameEq keep n).refl _,(actEq d i).refl _⟩,
       fun h => ⟨(sameEq keep n).symm h.1,(actEq d i).symm h.2⟩,
       fun h e => ⟨(sameEq keep n).trans h.1 e.1,(actEq d i).trans h.2 e.2⟩⟩
    d1 := fun _ _ _ _ h => h.1
    d2 := (fun n h u hy =>
      (path keep).independent (label keep).act (independent keep) h n u hy)
    d4 := fun n h k e i =>
      ⟨((path keep).d4 h k n e).1,((path keep).d4 h k n e).2.2 i⟩
    d5 := fun _ _ _ _ h => h.1
    d6 := by
      intro i n h
      obtain ⟨y, m, a⟩ := (h.atTime n).val.property.1.1 i
      obtain ⟨z, eq, r⟩ := member keep (h.atTime n) y m
      obtain ⟨g,hg,atG⟩ := (path keep).back h n z eq.symm
      refine ⟨g,hg,?_⟩
      change (g.atTime n).val.val.2.1.2 i = true
      rw [atG, r]; exact a
    d7 := by
      intro i n h k u o a
      refine ⟨(sameEq keep n).trans o.1 a.1,?_⟩
      have eq : (k.atTime n).val.val.2.1.2 i = (u.atTime n).val.val.2.1.2 i :=
        congrArg Prod.fst a.2.1
      exact eq.symm.trans o.2
    d8 := fun _ n _ _ _ s a => ⟨(sameEq keep n).trans s a.1,a.2⟩
  }

theorem rel (a : Mode I) (n : Nat) (h g : (path keep).History) :
    (system keep).Rel n a h g ↔
      (path keep).Same h g n ∧ (label keep).domain a (h.atTime n) (g.atTime n) := by
  cases a with
  | box => exact ⟨fun e => ⟨e,e.1⟩,And.left⟩
  | stit i | ought i => exact ⟨fun e => ⟨e.1,e.1.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  | grand =>
    exact ⟨fun e => ⟨(e d.l).1,(e d.l).1.1,fun i => (e i).2⟩,
      fun e i => ⟨e.1,e.2.2 i⟩⟩

theorem holds (p : Formula I) : (system keep).Holds p = (label keep).Holds p := by
  induction p with
  | atom _ => rfl
  | neg _ ih | next _ ih => simp only [Model.Holds,Labels.Holds,ih]
  | both _ _ ih jh | untilF _ _ ih jh => simp only [Model.Holds,Labels.Holds,ih,jh]
  | modal a p ih =>
    funext h n
    simp only [Model.Holds,Labels.Holds,ih,rel,and_imp]

theorem sat_of_stable (x : Point d f) (hx : P x) (yes : readBit x.val.2 f) :
    ∃ (H : Type) (M : Model I H) (h : H), M.Holds f h 0 := by
  obtain ⟨h,ok⟩ := (label keep).realized f (checked keep f (self_part f))
    (x := ⟨x,hx⟩) yes
  exact ⟨_,system keep,h,by rw [holds]; exact ok⟩

end Realize

theorem sound (h : run d f = true) : Sat f := by
  obtain ⟨x,hx,yes⟩ := (run_iff _ _).mp h
  obtain ⟨H,M,g,hg⟩ := Realize.sat_of_stable (P := stage d f (rounds d f))
    (stable d f) x hx yes
  exact ⟨H,M,g,0,hg⟩


/- Completeness. Compress a real moment, preserving every required copy. -/
namespace Compress

open Classical
noncomputable section

variable (M : Model I H)

def record (f : Formula I) (h : H) (n : Nat) : Core f :=
  (fun j => decide (M.Holds j.val h n), fun i => decide (M.frame.ought i n h h))

def colors (f : Formula I) (h : H) (n : Nat) (c : Mask f) : Prop :=
  ∃ g, M.slice n h g ∧
    (∀ i, action i (record M f h n) = action i (record M f g n)) ∧
    color (record M f g n) = c

/-- Uniform fallback on each nonempty set of colors. There is no dependence
    on the identity of a history or a representative of an action. -/
def pick (C : Mask f → Prop) (c : Mask f) : Mask f :=
  if C c then c else if h : ∃ t, C t then Classical.choose h else c

theorem pick_exact {C : Mask f → Prop} {c : Mask f} (h : C c) : pick C c = c := by
  rw [pick,if_pos h]

theorem pick_in (C : Mask f → Prop) (h : ∃ t, C t) (c : Mask f) : C (pick C c) := by
  unfold pick
  split
  · assumption
  · exact Classical.choose_spec h

def Stamp (h : H) (n : Nat) (x : Row f) : Prop :=
  x.1 = record M f h n ∧
    pick (colors M f h n) (Coding.mix x.2.1 x.2.2) = color (record M f h n)

def table (f : Formula I) (h : H) (n : Nat) : Table f :=
  fun x => decide (∃ g, M.slice n h g ∧ Stamp M g n x)

variable {M} {h g : H} {n : Nat} {x y : Row f}

theorem member : table M f h n x = true ↔ ∃ g, M.slice n h g ∧ Stamp M g n x := by
  unfold table; exact decide_eq_true_iff _

theorem same_table (e : M.slice n h g) : table M f h n = table M f g n := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [member,member]
  have s := M.frame.boxEq n
  exact ⟨fun ⟨u,a,m⟩ => ⟨u,s.trans (s.symm e) a,m⟩,
    fun ⟨u,a,m⟩ => ⟨u,s.trans e a,m⟩⟩

theorem stamp_mem (s : Stamp M h n x) : table M f h n x = true :=
  member.mpr ⟨h,(M.frame.boxEq n).refl h,s⟩

theorem bit (s : Stamp M h n x) {p : Formula I} (hp : p ∈ parts f) :
    readBit x p ↔ M.Holds p h n := by
  rw [readBit, dif_pos hp,s.1]
  exact decide_eq_true_iff _

theorem duty (s : Stamp M g n y) (e : M.slice n h g) (i : I) :
    y.1.2 i = true ↔ M.frame.ought i n h g := by
  rw [s.1]
  have b : (record M f g n).2 i = true ↔ M.frame.ought i n g g := decide_eq_true_iff _
  exact b.trans ⟨M.frame.d8 i n h g g e,
    M.frame.d8 i n g h g ((M.frame.boxEq n).symm e)⟩

theorem permit_eq (i : I) (a : M.frame.act i n h g) :
    M.frame.ought i n h h ↔ M.frame.ought i n g g := by
  have e := M.frame.d1 i n h g a
  exact ⟨fun b => M.frame.d8 i n g h g ((M.frame.boxEq n).symm e)
    (M.frame.d7 i n h h g b a),
    fun b => M.frame.d8 i n h g h e (M.frame.d7 i n g g h b ((M.frame.actEq i n).symm a))⟩

theorem code_eq {a : Mode I} (eq : ∀ u, M.Rel n a h u ↔ M.Rel n a g u) :
    code a (record M f h n) = code a (record M f g n) := by
  funext j
  unfold code
  by_cases e : top j.val = some a
  · rw [if_pos e,if_pos e]
    apply Bool.eq_iff_iff.mpr
    change decide (M.Holds j.val h n) = true ↔ decide (M.Holds j.val g n) = true
    rw [decide_eq_true_eq,decide_eq_true_eq]
    generalize j.val = u at e ⊢
    cases u with
    | modal b p =>
      have ab : b = a := Option.some.inj e
      subst b
      exact ⟨fun z u hu => z u ((eq u).mpr hu),fun z u hu => z u ((eq u).mp hu)⟩
    | _ => contradiction
  · rw [if_neg e,if_neg e]

theorem act_code (i : I) (a : M.frame.act i n h g) :
    action i (record M f h n) = action i (record M f g n) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    exact ((decide_eq_true_iff _).trans (permit_eq i a)).trans (decide_eq_true_iff _).symm
  · apply code_eq
    have r := M.frame.actEq i n
    exact fun _ => ⟨r.trans (r.symm a),r.trans a⟩

theorem grand_code (a : ∀ i, M.frame.act i n h g) :
    color (record M f h n) = color (record M f g n) := by
  apply (color_iff _ _).mpr
  apply code_eq
  exact fun _ => ⟨fun e i => (M.frame.actEq i n).trans ((M.frame.actEq i n).symm (a i)) (e i),
    fun e i => (M.frame.actEq i n).trans (a i) (e i)⟩

theorem own (M : Model I H) (f : Formula I) (h : H) (n : Nat) :
    colors M f h n (color (record M f h n)) :=
  ⟨h,(M.frame.boxEq n).refl h,fun _ => rfl,rfl⟩

theorem palette (e : M.slice n h g)
    (a : ∀ i, action i (record M f h n) = action i (record M f g n)) :
    colors M f h n = colors M f g n := by
  funext c
  have r := M.frame.boxEq n
  exact propext ⟨fun ⟨u,s,b,m⟩ => ⟨u,r.trans (r.symm e) s,fun i => (a i).symm.trans (b i),m⟩,
    fun ⟨u,s,b,m⟩ => ⟨u,r.trans e s,fun i => (a i).trans (b i),m⟩⟩

theorem fixed_left (M : Model I H) (h : H) (n : Nat) (a : Mask f) :
    ∃ x : Row f, Stamp M h n x ∧ x.2.1 = a := by
  refine ⟨(record M f h n,a,Coding.mix a (color (record M f h n))),⟨rfl,?_⟩,rfl⟩
  dsimp only
  rw [Coding.fix_left,pick_exact (own M f h n)]

theorem fixed_right (M : Model I H) (h : H) (n : Nat) (b : Mask f) :
    ∃ x : Row f, Stamp M h n x ∧ x.2.2 = b := by
  refine ⟨(record M f h n,Coding.mix (color (record M f h n)) b,b),⟨rfl,?_⟩,rfl⟩
  dsimp only
  rw [Coding.fix_right,pick_exact (own M f h n)]

theorem total (M : Model I H) (f : Formula I) (h : H) (n : Nat) :
    ∃ x : Row f, Stamp M h n x := by
  obtain ⟨x, s, _⟩ := fixed_left M h n (fun _ : Grand f => false)
  exact ⟨x,s⟩


theorem joint_back (d : Holders I) (s : Stamp M h n x)
    (a : ∀ i, M.frame.act i n h g) :
    ∃ y : Row f, Stamp M g n y ∧ ∀ i, Act d i x y := by
  have eq := palette (f := f) (M.frame.d1 d.l n h g (a d.l)) (fun i => act_code i (a i))
  refine ⟨(record M f g n,x.2),⟨rfl,?_⟩,fun i => ⟨?_,fun _ => rfl,fun _ => rfl⟩⟩
  · dsimp only
    rw [← eq, s.2, grand_code a]
  · exact (congrArg (action i) s.1).trans (act_code i (a i))

theorem joint_color (s : Stamp M h n x) (t : Stamp M g n y) (e : M.slice n h g)
    (a : ∀ i, Act d i x y) : code .grand x.1 = code .grand y.1 := by
  have same (i : I) : action i (record M f h n) = action i (record M f g n) := by
    rw [← s.1,← t.1]; exact (a i).1
  apply (color_iff _ _).mp
  rw [s.1,t.1,← s.2,← t.2,palette e same,(a d.l).2.1 rfl,(a d.r).2.2 rfl]

theorem individual_back (d : Holders I) (s : Stamp M h n x) (i : I)
    (a : M.frame.act i n h g) : ∃ y : Row f, Stamp M g n y ∧ Act d i x y := by
  by_cases single : d.l = d.r
  · have all (j : I) : M.frame.act j n h g :=
      ((d.alone single i).trans (d.alone single j).symm) ▸ a
    obtain ⟨z,t,eq⟩ := joint_back d s all
    exact ⟨z,t,eq i⟩
  · have same (y : Row f) (t : Stamp M g n y) : action i x.1 = action i y.1 := by
      rw [s.1,t.1]; exact act_code i a
    by_cases r : i = d.r
    · obtain ⟨z,t,eq⟩ := fixed_right M g n x.2.2
      exact ⟨z,t,same z t,fun l => False.elim (single (l.symm.trans r)),fun _ => eq.symm⟩
    · obtain ⟨z,t,eq⟩ := fixed_left M g n x.2.1
      exact ⟨z,t,same z t,fun _ => eq.symm,fun b => False.elim (r b)⟩

theorem independent (d : Holders I) (u : I → Row f)
    (m : ∀ i, table M f h n (u i) = true) :
    ∃ y, table M f h n y = true ∧ ∀ i, Act d i (u i) y := by
  let b := fun i => member.mp (m i)
  let hist := fun i => Classical.choose (b i)
  have rep (i : I) : M.slice n h (hist i) ∧ Stamp M (hist i) n (u i) :=
    Classical.choose_spec (b i)
  obtain ⟨w,hw,aw⟩ := M.frame.d2 n h hist (fun i => (rep i).1)
  let tags := ((u d.l).2.1,(u d.r).2.2)
  obtain ⟨z,wz,act,col⟩ := pick_in (colors M f w n) ⟨_,own M f w n⟩ (Coding.mix tags.1 tags.2)
  have ok : Stamp M z n (record M f z n,tags) := by
    refine ⟨rfl,?_⟩
    dsimp only
    rw [← palette wz act, col]
  refine ⟨(record M f z n,tags),member.mpr ⟨z,(M.frame.boxEq n).trans hw wz,ok⟩,?_⟩
  intro i
  refine ⟨?_,fun e => congrArg (fun j => (u j).2.1) e,
    fun e => congrArg (fun j => (u j).2.2) e⟩
  exact (congrArg (action i) (rep i).2.1).trans ((act_code i (aw i)).trans (act i))

theorem modal_eq {a : Mode I} {p : Formula I} (hp : Formula.modal a p ∈ parts f)
    (e : code a x.1 = code a y.1) :
    readBit x (.modal a p) ↔ readBit y (.modal a p) := by
  have q := congrFun e ⟨_,hp⟩
  simp only [code,top,if_true] at q
  rw [readBit,readBit,dif_pos hp,dif_pos hp,q]

theorem modal_forth (s : Stamp M h n x) (t : Stamp M g n y) (e : M.slice n h g)
    {a : Mode I} {p : Formula I} (hp : Formula.modal a p ∈ parts f)
    (v : readBit x (.modal a p)) (z : Dom d a x y) : M.Holds p g n := by
  cases a with
  | box => exact (bit s hp).mp v g e
  | ought i => exact (bit s hp).mp v g ((duty t e i).mp z)
  | stit i =>
    have eq : code (.stit i) x.1 = code (.stit i) y.1 := congrArg Prod.snd z.1
    exact (bit t hp).mp ((modal_eq hp eq).mp v) g ((M.frame.actEq i n).refl g)
  | grand =>
    have eq := joint_color s t e (d := d) z
    exact (bit t hp).mp ((modal_eq hp eq).mp v) g (fun i => (M.frame.actEq i n).refl g)

theorem modal_back (d : Holders I) (s : Stamp M h n x)
    {a : Mode I} (rel : M.Rel n a h g) :
    M.slice n h g ∧ ∃ y : Row f, Stamp M g n y ∧ Dom d a x y := by
  cases a with
  | box =>
    obtain ⟨y,t⟩ := total M f g n
    exact ⟨rel,y,t,True.intro⟩
  | ought i =>
    obtain ⟨y,t⟩ := total M f g n
    have e := M.frame.d5 i n h g rel
    exact ⟨e,y,t,(duty t e i).mpr rel⟩
  | stit i => exact ⟨M.frame.d1 i n h g rel,individual_back d s i rel⟩
  | grand => exact ⟨M.frame.d1 d.l n h g (rel d.l),joint_back d s rel⟩

theorem test (d : Holders I) (s : Stamp M h n x) {p : Formula I} (hp : p ∈ parts f) :
    Test d (table M f h n) x p := by
  cases p with
  | neg p =>
    have a := downward hp p (.tail _ (self_part p))
    simp only [Test,bit s hp,bit s a]
    exact Iff.rfl
  | both p q =>
    have a := downward hp p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
    have b := downward hp q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))
    simp only [Test,bit s hp,bit s a,bit s b]
    exact Iff.rfl
  | modal a p =>
    have b := downward hp p (.tail _ (self_part p))
    constructor
    · intro v y m z
      obtain ⟨g,e,t⟩ := member.mp m
      exact (bit t b).mpr (modal_forth s t e hp v (d := d) z)
    · intro all
      apply (bit s hp).mpr
      intro g rel
      obtain ⟨e,y,t,z⟩ := modal_back d s rel
      exact (bit t b).mp (all y (member.mpr ⟨g,e,t⟩) z)
  | _ => exact True.intro

theorem good (M : Model I H) (d : Holders I) (f : Formula I) (h : H) (n : Nat) :
    Good d (table M f h n) := by
  refine ⟨?_,fun u m => independent d u m,?_⟩
  · intro i
    obtain ⟨g,o⟩ := M.frame.d6 i n h
    obtain ⟨y,t⟩ := total M f g n
    have e := M.frame.d5 i n h g o
    exact ⟨y,member.mpr ⟨g,e,t⟩,(duty t e i).mpr o⟩
  · intro y m j
    obtain ⟨g,e,t⟩ := member.mp m
    rw [same_table e]
    exact test d t j.property


def Mark (M : Model I H) (h : H) (n : Nat) (u : Point d f) : Prop :=
  u.val.1 = table M f h n ∧ Stamp M h n u.val.2

def image (M : Model I H) (u : Point d f) : Prop := ∃ h n, Mark M h n u

variable {u v w : Point d f}

theorem marked (M : Model I H) (d : Holders I) (f : Formula I) (h : H) (n : Nat) :
    ∃ u : Point d f, Mark M h n u := by
  obtain ⟨x,s⟩ := total M f h n
  exact ⟨⟨(table M f h n,x),good M d f h n,stamp_mem s⟩,rfl,s⟩

/-- Choose the representative in the specific original moment of h. Equal
    compressed tables at two different moments need not identify the past. -/
theorem representative (m : Mark M h n u) (e : (cells d f).same u v) :
    ∃ g, M.slice n h g ∧ Mark M g n v := by
  have eq : v.val.1 = table M f h n := Eq.trans (Eq.symm e) m.1
  have inside : table M f h n v.val.2 = true := by rw [← eq]; exact v.property.2
  obtain ⟨k,r,s⟩ := member.mp inside
  exact ⟨k,r,eq.trans (same_table r),s⟩

theorem link (s : Stamp M h n x) (t : Stamp M h (n+1) y)
    {p : Formula I} (hp : p ∈ parts f) : Link x y p := by
  cases p with
  | next p =>
    have a := downward hp p (.tail _ (self_part p))
    simp only [Link,bit s hp,bit t a]
    exact Iff.rfl
  | untilF p q =>
    have a := downward hp p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
    have b := downward hp q (.tail _ (List.mem_append_of_mem_right _ (self_part q)))
    simp only [Link,bit s hp,bit s a,bit s b,bit t hp]
    exact M.until_step h n p q
  | _ => exact True.intro

theorem repair (m : Mark M h n u) (e : M.slice (n+1) h g) :
    ∃ w : Point d f, Mark M g n w ∧ (cells d f).joint u w := by
  have a := M.frame.d4 n h g e
  have r := M.frame.d1 d.l n h g (a d.l)
  obtain ⟨z,s,b⟩ := joint_back d m.2 a
  exact ⟨⟨(table M f g n,z),good M d f g n,stamp_mem s⟩,⟨rfl,s⟩,m.1.trans (same_table r),b⟩

theorem step (m : Mark M h n u) (t : Mark M h (n+1) v) :
    Elim.Within (edge d f) (image M) u v := by
  refine ⟨⟨h,n,m⟩,⟨h,n+1,t⟩,fun j => link m.2 t.2 j.property,?_⟩
  intro z vz
  obtain ⟨k,e,kz⟩ := representative t vz
  obtain ⟨b,kb,ub⟩ := repair m e
  exact ⟨b,ub,fun j => link kb.2 kz.2 j.property⟩

theorem eventually (M : Model I H) (d : Holders I) (h : H) (n : Nat) (j : Col f) :
    ∃ k, n ≤ k ∧ ∀ u : Point d f, Mark M h k u → pass j u := by
  obtain ⟨p,hp⟩ := j
  cases p with
  | untilF p q =>
    by_cases a : M.Holds (.untilF p q) h n
    · obtain ⟨k,le,hit,_⟩ := a
      have part := downward hp p (.tail _ (List.mem_append_of_mem_left _ (self_part p)))
      exact ⟨k,le,fun _ m => Or.inr ((bit m.2 part).mpr hit)⟩
    · exact ⟨n,Nat.le_refl _,fun _ m => Or.inl (fun r => a ((bit m.2 hp).mp r))⟩
  | _ => exact ⟨n,Nat.le_refl _,fun _ _ => True.intro⟩

theorem reaches (m : Mark M h n u) (j : Col f) :
    Reach (Elim.Within (edge d f) (image M)) (pass j) u := by
  obtain ⟨k,le,hit⟩ := eventually M d h n j
  have aux : ∀ b t (y : Point d f), t + b = k → Mark M h t y →
      Reach (Elim.Within (edge d f) (image M)) (pass j) y := by
    intro b
    induction b with
    | zero =>
      intro t y eq my
      exact .hit (hit y ((show t = k from eq) ▸ my))
    | succ b ih =>
      intro t y eq my
      obtain ⟨z,mz⟩ := marked M d f h (t+1)
      exact .step (step my mz) (ih _ z (by omega) mz)
  exact aux (k-n) n u (by omega) m

theorem retained (m : Mark M h n u) (r : Nat) : stage d f r u := by
  apply Elim.survive (cells d f) (edge d f) pass (P := image M) _ r u ⟨h,n,m⟩
  apply (Elim.supported_iff _ _ _ _).mpr
  constructor
  · rintro a b ⟨k,t,ka⟩ ab
    obtain ⟨l,_,lb⟩ := representative ka ab
    exact ⟨l,t,lb⟩
  · rintro a ⟨k,t,ka⟩
    obtain ⟨b,kb⟩ := marked M d f k (t+1)
    exact ⟨⟨b,step ka kb⟩,reaches ka⟩

end
end Compress

theorem complete (d : Holders I) (s : Sat f) : run d f = true := by
  obtain ⟨H,M,h,n,v⟩ := s
  obtain ⟨u,m⟩ := Compress.marked M d f h n
  exact (run_iff d f).mpr ⟨u,Compress.retained m _,(Compress.bit m.2 (self_part f)).mpr v⟩

/-- Two cheap tests before materializing the global list. -/
def booleanTest (x : Row f) : Formula I → Prop
  | .neg p => readBit x (.neg p) ↔ ¬ readBit x p
  | .both p q => readBit x (.both p q) ↔ readBit x p ∧ readBit x q
  | _ => True

local instance booleanDec (x : Row f) (p : Formula I) :
    Decidable (booleanTest x p) := by
  cases p <;> unfold booleanTest <;> infer_instance

def feasible (f : Formula I) : Prop :=
  ∃ x : Row f, readBit x f ∧ ∀ j : Col f, booleanTest x j.val

local instance feasibleDec (f : Formula I) : Decidable (feasible f) := by
  unfold feasible; infer_instance

theorem feasible_of_sat (i : I) (s : Sat f) : feasible f := by
  obtain ⟨u,_,yes⟩ := (run_iff _ _).mp (complete (holders i) s)
  refine ⟨u.val.2,yes,fun j => ?_⟩
  have t := u.property.1.2.2 _ u.property.2 j
  generalize j.val = p at t ⊢
  cases p with
  | neg _ | both _ _ => exact t
  | _ => exact True.intro

def singleton (x : Row f) : Table f := fun y => decide (x = y)

def stationary (d : Holders I) (f : Formula I) : Prop :=
  ∃ x : Row f, readBit x f ∧ Good d (singleton x) ∧
    ∀ j : Col f, Link x x j.val ∧ Discharge x j.val

local instance dischargeDec (x : Row f) (p : Formula I) : Decidable (Discharge x p) := by
  cases p <;> unfold Discharge <;> infer_instance

local instance stationaryDec (d : Holders I) (f : Formula I) : Decidable (stationary d f) := by
  unfold stationary; infer_instance

theorem sat_of_stationary (s : stationary d f) : Sat f := by
  obtain ⟨x,yes,good,ok⟩ := s
  let u : Point d f := ⟨(singleton x,x),good,decide_eq_true rfl⟩
  have uniq (v : Point d f) (m : (cells d f).same u v) : v = u := by
    have e : singleton x = v.val.1 := m
    have eq : singleton x v.val.2 = true := by rw [e]; exact v.property.2
    have a : x = v.val.2 := of_decide_eq_true eq
    exact Subtype.eq (Prod.ext e.symm a.symm)
  have loop : Elim.Within (edge d f) (fun v => v = u) u u := by
    have c : Coherent u u := fun j => (ok j).1
    refine ⟨rfl,rfl,c,?_⟩
    intro v m
    rw [uniq v m]
    exact ⟨u,(cells d f).eqG.refl _,c⟩
  have keep : ∀ v, v = u → Elim.Prune (cells d f) (edge d f) pass (fun y => y = u) v := by
    rintro _ rfl v m
    rw [uniq v m]
    exact ⟨rfl,⟨u,loop⟩,fun j => .hit (ok j).2⟩
  obtain ⟨H,M,h,t⟩ := Realize.sat_of_stable (P := fun v => v = u) keep u rfl yes
  exact ⟨H,M,h,0,t⟩

/-- A finite enumeration and a designated inhabitant suffice. -/
def decideDTDS (i : I) (f : Formula I) : Bool :=
  if feasible f then
    if stationary (holders i) f then true else run (holders i) f
  else false

theorem decideDTDS_iff (i : I) (f : Formula I) :
    decideDTDS i f = true ↔ Sat f := by
  unfold decideDTDS
  split
  · split
    · exact ⟨fun _ => sat_of_stationary (by assumption : stationary (holders i) f),fun _ => rfl⟩
    · exact ⟨sound,complete (holders i)⟩
  · rename_i h
    exact ⟨fun e => False.elim e,
      fun s => False.elim (h (feasible_of_sat i s))⟩

def satDecidable (i : I) (f : Formula I) : Decidable (Sat f) :=
  decidable_of_iff _ (decideDTDS_iff i f)

theorem initial_iff (i : I) (f : Formula I) :
    Sat f ↔ ∃ (H : Type) (M : Model I H) (h : H), M.Holds f h 0 := by
  constructor
  · intro s
    let a := holders i
    obtain ⟨x,hx,yes⟩ := (run_iff _ _).mp (complete a s)
    exact Realize.sat_of_stable (P := stage a f (rounds a f)) (stable a f) x hx yes
  · rintro ⟨H,M,h,t⟩
    exact ⟨H,M,h,0,t⟩


namespace Bound

def size (A : Type) [Enum A] : Nat := (Enum.vals (A := A)).length

theorem product [Enum A] [Enum B] : size (A × B) = size A * size B :=
  Enum.cross_length Prod.mk _ _

theorem functions [Enum A] [DecidableEq A] [Enum B] [Inhabited B] :
    size (A → B) = size B ^ size A :=
  Enum.assignments_length _

theorem subset [Enum A] {P : A → Prop} [DecidablePred P] :
    size (Subtype P) ≤ size A := Enum.select_length _ _

theorem columns (f : Formula I) : size (Col f) ≤ (parts f).length :=
  Enum.select_length _ _

theorem grand (f : Formula I) : size (Grand f) ≤ size (Col f) := subset

def width (f : Formula I) := size (Col f) + size I + (size (Grand f) + size (Grand f))

theorem rows (f : Formula I) : size (Row f) = 2 ^ width f := by
  unfold Row Core Bits Mask width
  rw [product,product,product,functions,functions,functions,
    Nat.pow_add,Nat.pow_add,Nat.pow_add]
  rfl

theorem row_bound (f : Formula I) :
    size (Row f) ≤ 2 ^ (3 * (parts f).length + size I) := by
  rw [rows]
  apply Nat.pow_le_pow_right (by decide)
  have a := columns f
  have b := grand f
  unfold width
  omega

theorem tables (f : Formula I) : size (Table f) = 2 ^ size (Row f) := by
  unfold Table
  rw [functions]; rfl

theorem profiles (f : Formula I) : size (I → Row f) = 2 ^ (width f * size I) := by
  rw [functions, rows, Nat.pow_mul]

theorem vertices (d : Holders I) (f : Formula I) :
    rounds d f ≤ 2 ^ size (Row f) * size (Row f) := by
  have a : size (Point d f) ≤ size (Table f × Row f) := subset
  rw [product,tables] at a
  exact a

theorem two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.pow_succ]
    have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega

theorem double (d : Holders I) (f : Formula I) :
    rounds d f ≤ 2 ^ (2 ^ (3 * (parts f).length + size I + 1)) := by
  have v := vertices d f
  have a := row_bound f
  apply Nat.le_trans v
  have le : 2 ^ size (Row f) * size (Row f) ≤ 2 ^ size (Row f) * 2 ^ size (Row f) :=
    Nat.mul_le_mul_left _ (two_pow _)
  apply Nat.le_trans le
  rw [← Nat.pow_add,Nat.pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  omega

end Bound


end Foundations.Tableau

