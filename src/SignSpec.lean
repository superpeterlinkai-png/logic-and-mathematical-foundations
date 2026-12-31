import ExpSolve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Recall Encoding Lasso Breakpoint.Clock
open Bridge (holds label bit R localTest)
variable {φ : X → BForm} {E S : (x:X) → Probe (φ x)}
  {j : Y → X} {d : Y → Word}
  {q r : (x:X) → RowF (φ x)} {U V : (x:X) → RowSet (φ x)}


namespace Signed
open BForm Polarity
attribute [local instance] Tableau.Enum.eqDec

/-- The second coordinate records polarity, the first records whether
    we have already crossed a historical operator. -/
def Judge (b d p : Bool) : BForm → Prop := if d then mono (p==b) else inside b p

abbrev Book (f : BForm) := Bool → Bool → RowF f

variable {f g : BForm}

def Unary (u v w : RowF f) (ok : Bool) (g : BForm) (z : Bridge.Col f) :=
  (g=.neg z.val → bit v z.val) ∧ (g=.next z.val → bit u z.val) ∧
    (g=.box z.val → ok=true ∧ bit w z.val)

def Binary (u : RowF f) (g : BForm) (z : Bridge.Col f × Bridge.Col f) :=
  (g=.conj z.1.val z.2.val ∨ g=.untilF z.1.val z.2.val) → bit u z.1.val ∧ bit u z.2.val

def Clause (u v w : RowF f) (ok : Bool) (z : Bridge.Col f) :=
  bit u z.val → (∀ i, Unary u v w ok z.val i) ∧ (∀ i, Binary u z.val i)

def Good (b : Bool) (t : Book f) :=
  ∀ d p : Bool, ∀ z, Clause (t d p) (t d (!p)) (t true p) (!d || (p==b)) z

theorem unpack {b : Bool} {t : Book f} (h : Good b t) (m : g ∈ Layers.parts f) (d p : Bool)
    (u : bit (t d p) g) : Judge b d p g := by
  induction g generalizing d p with
  | atom i => cases d <;> trivial
  | neg g ih =>
    have e := Bridge.down m g (.tail _ (Local.member g))
    have z := ih e d (!p) (((h d p ⟨_,m⟩ u).1 ⟨_,e⟩).1 rfl)
    cases d <;> cases p <;> cases b <;> exact z
  | next g ih =>
    have e := Bridge.down m g (.tail _ (Local.member g))
    have z := ih e d p (((h d p ⟨_,m⟩ u).1 ⟨_,e⟩).2.1 rfl)
    cases d <;> exact z
  | box g ih =>
    have e := Bridge.down m g (.tail _ (Local.member g))
    obtain ⟨a,c⟩ := ((h d p ⟨_,m⟩ u).1 ⟨_,e⟩).2.2 rfl
    have z := ih e true p c
    cases d
    · exact z
    · exact ⟨a,z⟩
  | conj g r ih jh | untilF g r ih jh =>
    have e := Bridge.down m g (.tail _ (List.mem_append_of_mem_left _ (Local.member g)))
    have i := Bridge.down m r (.tail _ (List.mem_append_of_mem_right _ (Local.member r)))
    have z := (h d p ⟨_,m⟩ u).2 (⟨_,e⟩,⟨_,i⟩)
    unfold Binary at z
    obtain ⟨l,r⟩ := z (by first | exact .inl rfl | exact .inr rfl)
    have a := ih e d p l
    have c := jh i d p r
    cases d <;> exact ⟨a,c⟩

noncomputable def reference (b : Bool) (f : BForm) : Book f :=
  fun d p => asBool (fun z => Judge b d p z.val)

theorem entry (b d p : Bool) (z : Bridge.Col f) :
    bit (reference b f d p) z.val ↔ Judge b d p z.val := by
  rw [bit,dif_pos z.property]
  exact asBool_iff (fun z : Bridge.Col f => Judge b d p z.val) z

theorem reference_good (b : Bool) (f : BForm) : Good b (reference b f) := by
  intro d p z H
  have u := (entry b d p z).mp H
  constructor
  · intro i
    refine ⟨fun e => (entry _ _ _ i).mpr ?_,fun e => (entry _ _ _ i).mpr ?_,
      fun e => ?_⟩
    · rw [e] at u
      cases d <;> cases p <;> cases b <;> exact u
    · rw [e] at u
      cases d <;> exact u
    · rw [e] at u
      rw [entry]
      cases d
      · exact ⟨rfl,u⟩
      · exact u
  · intro i e
    rw [entry,entry]
    rcases e with e|e <;> rw [e] at u <;> cases d <;> exact u

theorem certificate (b : Bool) (f : BForm) :
    (∃ t : Book f, Good b t ∧ bit (t false true) f) ↔ inside b true f := by
  refine ⟨fun ⟨_,h,e⟩ => unpack h (Local.member f) false true e,fun h =>
    ⟨reference b f,reference_good b f,(entry b false true ⟨f,Local.member f⟩).mpr h⟩⟩
end Signed

end Foundations.Machine.Bounded
