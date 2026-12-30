import FrameNegative
import FibFull
import BranchBoundary
set_option autoImplicit false
namespace Foundations.FibCompletion
open Recall Encoding Polarity FibExt
variable {H : Type} {s : Slice H} {h g x y : H} {a : BForm} {i t : Nat}

theorem global_iff (m : Memory s) :
    BranchBoundary.Full s ↔ ∀ g, Full s g := by
  constructor
  · intro f _ w _ c
    obtain ⟨g,e⟩ := f w c
    exact ⟨g,fun t => (m.eqv t).symm (e t)⟩
  · intro f w c
    obtain ⟨g,e⟩ := f (w 0) w ((m.eqv 0).refl _) c
    exact ⟨g,fun t => (m.eqv t).symm (e t)⟩

/-- Every class that leaves the distinguished branch is constant thereafter. -/
theorem stable (m : Memory s) (b : Bool) (e : ¬s i h x)
    (u : spine s h b i x y) : spine s h b t x y := by
  cases b with
  | true =>
    rcases u with rfl|v
    · exact .inl rfl
    exact False.elim (e v.1)
  | false =>
    intro j _
    by_cases w : j≤i
    · exact u j w
    have k := Nat.le_of_not_ge w
    exact ⟨fun z => False.elim (e (past m _ _ _ _ k z)),
      fun z => False.elim (e ((u i (Nat.le_refl i)).mpr (past m _ _ _ _ k z)))⟩

theorem earlier (m : Memory s) {w : Nat → H} (c : ∀ j, s j (w j) (w (j+1)))
    (l : i ≤ t) : s i (w i) (w t) := by
  induction l with
  | refl => exact (m.eqv _).refl _
  | @step n p ih => exact (m.eqv i).trans ih (past m _ _ _ _ p (c n))

theorem spine_full (m : Memory s) (h : H) (b : Bool) :
    BranchBoundary.Full (spine s h b) := by
  intro w c
  have z := spine_mem m h b
  by_cases f : ∀ t, s t h (w t)
  · exact ⟨h,fun t => (z.eqv t).symm ((spine_root m h b t _).mpr (f t))⟩
  obtain ⟨i,p⟩ := Classical.not_forall.mp f
  refine ⟨w i,fun t => ?_⟩
  rcases Nat.le_total t i with l|l
  · exact earlier z c l
  exact (z.eqv t).symm (stable m b p (earlier z c l))

def CompleteSat (a : BForm) :=
  ∃ (D : Type) (r : Slice D) (v : Val D) (g : D), Memory r ∧ BranchBoundary.Full r ∧ dst r v a 0 g

theorem signed (e : ∃ b, inside b true a) : CompleteSat a ↔ FibExt.Sat a := by
  constructor
  · rintro ⟨D,r,v,g,m,_,t⟩
    exact ⟨D,r,v,g,m,t⟩
  · rintro ⟨D,r,v,g,m,t⟩
    obtain ⟨b,x⟩ := e
    exact ⟨D,spine r g b,v,g,spine_mem m g b,spine_full m g b,(spine_transfer m v g b a 0).1 x t⟩

theorem mixed (e : Gap a) : ¬ ∃ b, inside b true a := by
  intro d
  obtain ⟨D,r,v,g,m,_,t⟩ := e.1
  obtain ⟨_,_,_,h,z,f,u⟩ := (signed d).mpr ⟨D,r,v,g,m,t⟩
  exact e.2 z ((global_iff z).mp f h) u

end Foundations.FibCompletion

namespace Foundations.Machine.Bounded
open Recall BitSyntax Encoding FibCompletion
theorem Signed.complete_semantics (x : Word) :
    Signed.language x=true ↔ ∃ (m : Nat) (f : BForm), (∃ b, Polarity.inside b true f) ∧
      x=packet (embed (Fin (m+1)) f) ∧ CompleteSat f := by
  rw [Signed.language_iff]
  constructor
  · rintro ⟨m,f,z,e,t⟩
    exact ⟨m,f,z,e,(signed z).mpr ((FixedFrame.semantics m f).mp t)⟩
  · rintro ⟨m,f,z,e,t⟩
    exact ⟨m,f,z,e,(FixedFrame.semantics m f).mpr ((signed z).mp t)⟩

theorem Signed.complete_paths :
    ∃ L : Alternation.Language, Single.CleanSpace L ∧ Complete L ∧
      ∀ x, L x=true ↔ ∃ (m : Nat) (f : BForm), (∃ b, Polarity.inside b true f) ∧
        x=packet (embed (Fin (m+1)) f) ∧ CompleteSat f :=
  ⟨Signed.language,Signed.algorithm.tape,Signed.complete,Signed.complete_semantics⟩
end Foundations.Machine.Bounded
