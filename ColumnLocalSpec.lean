import ExpFamily

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.Local
open Recall Bridge
variable {f g : BForm}

/-- Compare complete raw keys. Membership of the parent ensures that
    all actual immediate subformulas occur in the column list. -/
def following (q r : Row f) (g : BForm) (u : Col f) :=
  g=.next u.val → (bit q g ↔ bit r u.val)

def untilClause (q r : Row f) (g : BForm) (v : Col f × Col f) :=
  g=.untilF v.1.val v.2.val →
    (bit q g ↔ bit q v.1.val ∨ (bit q v.2.val ∧ bit r g))

def negative (q : Row f) (g : BForm) (u : Col f) :=
  g=.neg u.val → (bit q g ↔ ¬bit q u.val)

def conjunction (q : Row f) (g : BForm) (v : Col f × Col f) :=
  g=.conj v.1.val v.2.val → (bit q g ↔ bit q v.1.val ∧ bit q v.2.val)

def historical (U : Mask f) (q : Row f) (g : BForm) (u : Col f) :=
  g=.box u.val → (bit q g ↔ ∀ w : Row f, holds U w → bit w u.val)

theorem member (f : BForm) : f ∈ Layers.parts f := Layers.own (Bridge.whole f)

theorem link_iff (q r : Row f) (m : g ∈ Layers.parts f) :
    ((∀ u, following q r g u) ∧ (∀ v, untilClause q r g v)) ↔ Bridge.link q r g := by
  constructor
  · rintro ⟨a,b⟩
    have d := down m
    cases g with
    | next u => exact a ⟨u,d u (.tail _ (member u))⟩ rfl
    | untilF u v =>
      have e := d u (.tail _ (List.mem_append_of_mem_left _ (member u)))
      have j := d v (.tail _ (List.mem_append_of_mem_right _ (member v)))
      exact b (⟨u,e⟩,⟨v,j⟩) rfl
    | _ => trivial
  · intro h
    constructor
    · intro u e;rw [e] at h ⊢;exact h
    · intro v e;rw [e] at h ⊢;exact h

theorem local_iff (U : Mask f) (q : Row f) (m : g ∈ Layers.parts f) :
    ((∀ u, negative q g u) ∧ (∀ v, conjunction q g v) ∧ (∀ u, historical U q g u)) ↔
      localTest (holds U) q g := by
  constructor
  · rintro ⟨a,b,c⟩
    have d := down m
    cases g with
    | neg u => exact a ⟨u,d u (.tail _ (member u))⟩ rfl
    | box u => exact c ⟨u,d u (.tail _ (member u))⟩ rfl
    | conj u v =>
      have e := d u (.tail _ (List.mem_append_of_mem_left _ (member u)))
      have j := d v (.tail _ (List.mem_append_of_mem_right _ (member v)))
      exact b (⟨u,e⟩,⟨v,j⟩) rfl
    | _ => trivial
  · intro h
    refine ⟨?_,?_,?_⟩
    all_goals intro u e;rw [e] at h ⊢;exact h

end Foundations.Machine.Bounded.Local
