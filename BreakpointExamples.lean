import BreakpointSpace
import BreakpointClock
set_option autoImplicit false
namespace Foundations.Breakpoint.Examples
open Tableau

def stuck : Layers Bool where
  live _ _ := True
  green _ _ := True
  exit _ _ := False
  edge _ _ _ := False

/-- Green states clear their current obligations, but still need paths. -/
theorem missing_total :
    stuck.Round (fun _ _ => False) ∧ ¬ stuck.AllFair := by
  refine ⟨⟨fun _ => id,fun _ _ _ => trivial,?_,fun n => ⟨n,Nat.le_refl _,fun _ => id⟩⟩,?_⟩
  · exact fun _ _ p => False.elim (p.2.1 trivial)
  · intro fair
    rcases stuck.total_of_fair fair 0 false trivial with h|⟨_,e,_⟩
    · exact h
    · exact e

def escapeOnly : Layers Bool where
  live _ _ := True
  green _ _ := False
  exit _ _ := True
  edge _ q p := q=p

/-- All ordinary states have legitimate extensions through exits, while
    no distinguished path can stay forever and meet the green requirement. -/
theorem missing_root :
    escapeOnly.AllFair ∧ ∀ x, ¬escapeOnly.Forever x 0 := by
  constructor
  · exact fun t q _ => ⟨fun _ => q,rfl,.inl ⟨t,Nat.le_refl _,
      fun _ a b => False.elim (by omega),trivial⟩⟩
  · intro x h
    obtain ⟨_,_,u⟩ := h.2 0
    exact u

def waiting : Layers Bool where
  live _ _ := True
  green _ q := q=true
  exit _ _ := False
  edge _ q p := q=p

theorem missing_reload : waiting.Total ∧ ¬∃ O, waiting.Round O := by
  refine ⟨fun _ q _ => .inr ⟨q,rfl,trivial⟩,?_⟩
  rintro ⟨O,a⟩
  have debt (t : Nat) : O (t+1) false := by
    have next (n : Nat) (p : waiting.Active n (O n) false) : O (n+1) false := by
      obtain ⟨q,⟨e,_⟩,h⟩ := a.step n false ⟨p,Bool.false_ne_true,id⟩
      exact (show false=q from e).symm ▸ h
    induction t with
    | zero => exact next 0 (.inr ⟨a.start,trivial⟩)
    | succ t ih => exact next _ (.inl ih)
  obtain ⟨t,b,e⟩ := a.clear 1
  cases t with
  | zero => omega
  | succ t => exact e false (debt t)

/-- The two marks may be visited at different vertices. -/
def alternating : Search (Fin (2^1)) where
  start q := q.val=0
  edge q p := q.val ≠ p.val
  first q := q.val=0
  second q := q.val=1

def isolated : Search (Fin (2^0)) where
  start _ := True
  edge _ _ := False
  first _ := True
  second _ := True

instance : DecidablePred alternating.start := fun q => inferInstanceAs (Decidable (q.val=0))
instance : DecidableRel alternating.edge := fun q p => inferInstanceAs (Decidable (q.val ≠ p.val))
instance : DecidablePred alternating.first := fun q => inferInstanceAs (Decidable (q.val=0))
instance : DecidablePred alternating.second := fun q => inferInstanceAs (Decidable (q.val=1))
instance : DecidablePred isolated.start := fun _ => isTrue trivial
instance : DecidableRel isolated.edge := fun _ _ => isFalse id
instance : DecidablePred isolated.first := fun _ => isTrue trivial
instance : DecidablePred isolated.second := fun _ => isTrue trivial

theorem separate_marks : alternating.Accept :=
  alternating.correct.mp (by decide)

theorem no_empty_loop : ¬ isolated.Accept :=
  fun h => Bool.false_ne_true (isolated.correct.mpr h)

end Foundations.Breakpoint.Examples
