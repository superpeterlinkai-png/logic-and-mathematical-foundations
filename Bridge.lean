import LassoSpec
import TwoFinite
import Flatten
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso
variable {f : BForm} {H : Type}

abbrev Col (f : BForm) := {a // a ∈ parts f}
abbrev Row (f : BForm) := Col f → Bool
abbrev Pool (f : BForm) := Row f → Prop
instance columns (f : BForm) : Tableau.Enum (Col f) := Tableau.Enum.columns (parts f)

def bit (q : Row f) (a : BForm) := (if e : a ∈ parts f then q ⟨a,e⟩ else false) = true
instance (q : Row f) (a : BForm) : Decidable (bit q a) := by unfold bit;infer_instance

def localTest (U : Pool f) (q : Row f) : BForm → Prop
  | .neg a => bit q (neg a) ↔ ¬bit q a
  | .conj a b => bit q (conj a b) ↔ bit q a ∧ bit q b
  | .box a => bit q (box a) ↔ ∀ u, U u → bit u a
  | _ => True

def link (q u : Row f) : BForm → Prop
  | .next a => bit q (next a) ↔ bit u a
  | .untilF b a => bit q (untilF b a) ↔ bit q b ∨ (bit q a ∧ bit u (untilF b a))
  | _ => True

def OK (U : Pool f) := ∀ q, U q → ∀ a : Col f, localTest U q a.val
def R (q u : Row f) := ∀ a : Col f, link q u a.val
def entry (W : Pool f) (x : Row f) (V : Pool f) (q : Row f) :=
  R x q ∧ ∀ u, V u → ∃ y, W y ∧ R y u
def Exit (W : Pool f) (x : Row f) :=
  Spec bit f OK R (fun _ _ => False) (entry W x)
def Accept (f : BForm) := Spec (Q:=Row f) bit f OK R Exit (fun _ q => bit q f)

def whole (a : BForm) : In (parts a) a := fun _ => id

theorem down {a : BForm} (m : a ∈ parts f) : In (parts f) a := by
  induction f with
  | atom _ =>
    cases m with
    | head => exact whole _
    | tail _ m => cases m
  | neg b ih | next b ih | box b ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact whole _
    · exact fun x d => .tail _ (ih m x d)
  | conj b c ih jh | untilF b c ih jh =>
    rcases List.mem_cons.mp m with rfl|m
    · exact whole _
    · have split (l : List BForm) : a ∈ l ++ parts c → a ∈ l ∨ a ∈ parts c := by
        induction l with
        | nil => exact fun e => .inr e
        | cons x xs z =>
          intro e
          rcases List.mem_cons.mp e with rfl|e
          · exact .inl (.head _)
          · exact (z e).elim (fun y => .inl (.tail _ y)) Or.inr
      rcases split _ m with u|u
      · exact fun x d => .tail _ (List.mem_append_of_mem_left _ (ih u x d))
      · exact fun x d => .tail _ (List.mem_append_of_mem_right _ (jh u x d))

noncomputable def row (f : BForm) (s : Slice H) (v : Val H) (h : H) (n : Nat) : Row f :=
  fun a => @decide (dst s v a.val n h) (Classical.propDecidable _)

variable {s : Slice H} {v : Val H}

theorem lookup {a : BForm} (e : In (parts f) a) (s : Slice H) (v : Val H) (h : H) (n : Nat) :
    bit (row f s v h n) a ↔ dst s v a n h := by
  rw [bit,dif_pos (own e)]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem connects (f : BForm) (s : Slice H) (v : Val H) (h : H) (n : Nat) :
    R (row f s v h n) (row f s v h (n+1)) := by
  rintro ⟨a,d⟩
  have e := down d
  cases a with
  | next a =>
    have l : In (parts f) a := fun x b => e x (.tail _ b)
    exact (lookup e ..).trans (lookup l ..).symm
  | untilF b a =>
    have l : In (parts f) b := fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))
    have u : In (parts f) a := fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d))
    exact (lookup e s v h n).trans ((unfold_until (fun i => dst s v b i h)
      (fun i => dst s v a i h) n).trans
      (or_congr (lookup l ..).symm (and_congr (lookup u ..).symm (lookup e ..).symm)))
  | _ => trivial

def pools (f : BForm) (s : Slice H) (v : Val H) (g : H) (base : Nat) (n : Nat) : Pool f :=
  fun q => ∃ w, s (base+n) g w ∧ q=row f s v w (base+n)

theorem previous (f : BForm) (m : Memory s) (v : Val H) (g : H) (base : Nat) :
    Prev R (pools f s v g base) := by
  rintro t _ ⟨w,e,rfl⟩
  exact ⟨_,⟨w,m.back _ _ _ e,rfl⟩,connects f s v w (base+t)⟩

theorem locally (f : BForm) (m : Memory s) (v : Val H) (g : H) (base t : Nat) :
    OK (pools f s v g base t) := by
  rintro _ ⟨w,e,rfl⟩ ⟨a,d⟩
  have z := down d
  cases a with
  | neg a =>
    have l : In (parts f) a := fun x b => z x (.tail _ b)
    exact (lookup z ..).trans (not_congr (lookup l ..).symm)
  | conj a b =>
    have l : In (parts f) a := fun x d => z x (.tail _ (List.mem_append_of_mem_left _ d))
    have u : In (parts f) b := fun x d => z x (.tail _ (List.mem_append_of_mem_right _ d))
    exact (lookup z ..).trans (and_congr (lookup l ..).symm (lookup u ..).symm)
  | box a =>
    have l : In (parts f) a := fun x b => z x (.tail _ b)
    refine (lookup z s v w (base+t)).trans ?_
    constructor
    · rintro y _ ⟨u,d,rfl⟩
      exact (lookup l ..).mpr (y u ((m.eqv _).trans ((m.eqv _).symm e) d))
    · exact fun y u d => (lookup l ..).mp (y _ ⟨u,(m.eqv _).trans e d,rfl⟩)
  | _ => trivial

noncomputable def track (f : BForm) (s : Slice H) (v : Val H) (g : H) (b n : Nat) := row f s v g (b+n)

theorem actualFair (f : BForm) (s : Slice H) (v : Val H) (w : H) (base : Nat)
    (U : Nat → Pool f) (h : Prev R U) (a : BForm) (e : In (parts f) a) :
    (graph bit R U h).Fair (track f s v w base) a := by
  induction a with
  | atom _ => trivial
  | neg _ ih | next _ ih | box _ ih => exact ih (fun x d => e x (.tail _ d))
  | conj _ _ ih jh =>
    exact ⟨ih (fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))),
      jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d)))⟩
  | untilF b a ih jh =>
    have l : In (parts f) b := fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))
    refine ⟨ih l,jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d))),fun n => ?_⟩
    by_cases p : dst s v (untilF b a) (base+n) w
    · obtain ⟨u,d,y,_⟩ := p
      exact ⟨u-base,by omega,.inr ((lookup l s v w (base+(u-base))).mpr
        (by rw [show base+(u-base)=u by omega];exact y))⟩
    exact ⟨n,Nat.le_refl _,.inl (fun b => p ((lookup e ..).mp b))⟩

end Foundations.Bridge
