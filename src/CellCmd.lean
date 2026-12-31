import RetainSingleRun
import MachineWiring

set_option autoImplicit false

namespace Foundations.Machine
open Single
variable {I J : Type} {p q : Cmd I} {d e u : Data I} {b : Test I} {m n N K : Nat}

/-- An execution consumes at most N positions per stack, including both
    endpoints and the data between two consecutive commands. The same space
    may be reused by all iterations, regardless of their number. -/
inductive Space : Cmd I → Data I → Data I → Nat → Prop where
  | act (f : Ops I) (d : Data I) {N : Nat} :
      Fits d N → Fits (update (f (view d)) d) N →
      Space (.act f) d (update (f (view d)) d) N
  | seq {p q : Cmd I} {d u e : Data I} {N : Nat} :
      Space p d u N → Space q u e N → Space (.seq p q) d e N
  | yes {b : Test I} {p q : Cmd I} {d e : Data I} {N : Nat} :
      b (view d) = true → Space p d e N → Space (.branch b p q) d e N
  | no {b : Test I} {p q : Cmd I} {d e : Data I} {N : Nat} :
      b (view d) = false → Space q d e N → Space (.branch b p q) d e N
  | done {b : Test I} {p : Cmd I} {d : Data I} {N : Nat} :
      b (view d) = false → Fits d N → Space (.loop b p) d d N
  | more {b : Test I} {p : Cmd I} {d u e : Data I} {N : Nat} :
      b (view d) = true → Space p d u N → Space (.loop b p) u e N →
      Space (.loop b p) d e N

namespace Space

theorem start (h : Space p d e N) : Fits d N := by
  induction h with
  | act _ _ a _ | done _ a => exact a
  | yes _ _ a | no _ _ a | seq _ _ a _ | more _ _ _ a _ => exact a

theorem finish (h : Space p d e N) : Fits e N := by
  induction h with
  | act _ _ _ a | done _ a => exact a
  | yes _ _ a | no _ _ a | seq _ _ _ a | more _ _ _ _ a => exact a

theorem weaken (h : Space p d e N) (le : N ≤ K) : Space p d e K := by
  induction h with
  | act f d a z => exact .act f d (a.larger le) (z.larger le)
  | seq _ _ x y => exact .seq (x le) (y le)
  | yes a _ x => exact .yes a (x le)
  | no a _ x => exact .no a (x le)
  | done a z => exact .done a (z.larger le)
  | more a _ _ x y => exact .more a (x le) (y le)

theorem exec (h : Space p d e N) : ∃ n, Exec p d e n := by
  induction h with
  | act f d => exact ⟨_,.act f d⟩
  | seq _ _ x y =>
    obtain ⟨_,a⟩ := x
    obtain ⟨_,z⟩ := y
    exact ⟨_,.seq a z⟩
  | yes g _ x => obtain ⟨_,a⟩ := x; exact ⟨_,.yes g a⟩
  | no g _ x => obtain ⟨_,a⟩ := x; exact ⟨_,.no g a⟩
  | done g => exact ⟨_,.done g⟩
  | more g _ _ x y =>
    obtain ⟨_,a⟩ := x
    obtain ⟨_,z⟩ := y
    exact ⟨_,.more g a z⟩

theorem act_eq {f : Ops I} (a : Fits d N) (z : Fits e N)
    (h : ∀ i, edit (f (view d) i) (d i) = e i) : Space (.act f) d e N := by
  have eq : update (f (view d)) d = e := funext h
  rw [← eq] at z ⊢
  exact .act f d a z

theorem keep (a : Fits d N) : Space (.act fun _ _ => .keep) d d N :=
  .act _ _ a a

theorem then_max (a : Space p d u m) (z : Space q u e n) :
    Space (.seq p q) d e (max m n) :=
  .seq (a.weaken (Nat.le_max_left _ _)) (z.weaken (Nat.le_max_right _ _))

end Space

/-- A local time estimate can discharge a space obligation for a subroutine.
    Use the loop rule above to avoid accumulating these estimates across calls. -/
theorem Exec.space (h : Exec p d e m) (a : Fits d n) (le : n+m ≤ N) :
    Space p d e N := by
  induction h generalizing n N with
  | act f d => exact .act f d (a.larger (by omega)) ((a.edited _).larger le)
  | seq _ _ x y =>
    have t := x a (Nat.le_refl _)
    exact .seq (t.weaken (by omega)) (y t.finish (by omega))
  | yes g _ x => exact .yes g (x a (by omega))
  | no g _ x => exact .no g (x a (by omega))
  | done g => exact .done g (a.larger (by omega))
  | more g _ _ x y =>
    have t := x a (Nat.le_refl _)
    exact .more g (t.weaken (by omega)) (y t.finish (by omega))

theorem Within.space (h : Within p d e m) (a : Fits d n) (le : n+m ≤ N) :
    Space p d e N := by
  obtain ⟨_,z,_⟩ := h
  exact z.space a (by omega)

theorem Single.input_fits [DecidableEq I] (src : I) (x : Word) (le : x.length ≤ N) :
    Fits (input src x) N := by
  intro i
  unfold input
  split
  · exact le
  · exact Nat.zero_le _

namespace Wiring
variable (w : Wiring I J) (base : Data J)

theorem fits (fr : Fits base N) (h : Fits d N) : Fits (w.embed base d) N := by
  intro j
  unfold embed
  cases w.write j with
  | none => exact fr j
  | some i => exact h i

/-- The ambient frame and the callee share a bound. No call time is charged
    against the lengths of registers left untouched by this wiring. -/
theorem space (fr : Fits base N) (h : Space p d e N) :
    Space (w.link p) (w.embed base d) (w.embed base e) N := by
  induction h with
  | act f d a z =>
    rw [link]
    refine .act_eq (w.fits base fr a) (w.fits base fr z) ?_
    intro j
    simp only [action,observe]
    cases t : w.write j <;> simp only [embed,t,update,edit]
  | seq _ _ x y => exact .seq (x fr) (y fr)
  | yes g _ x => exact .yes (by rw [Function.comp_apply,observe,g]) (x fr)
  | no g _ x => exact .no (by rw [Function.comp_apply,observe,g]) (x fr)
  | done g a => exact .done (by rw [Function.comp_apply,observe,g]) (w.fits base fr a)
  | more g _ _ x y => exact .more (by rw [Function.comp_apply,observe,g]) (x fr) (y fr)

end Wiring
end Foundations.Machine
