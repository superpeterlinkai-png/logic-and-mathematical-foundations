/- For a fixed model class, what certifies sufficiency and indispensability?
   The two directions that select an offending premise or a countermodel
   from negations use classical logic. All forward certificate checks are local. -/
set_option autoImplicit false
namespace Foundations.Certificates
variable {I M : Type}
def All (p : I → M → Prop) (s : I → Prop) (m : M) := ∀ i, s i → p i m
def Suffices (p : I → M → Prop) (t : M → Prop) (s : I → Prop) :=
  ∀ m, All p s m → t m
def Hits (p : I → M → Prop) (t : M → Prop) (s : I → Prop) :=
  ∀ m, ¬t m → ∃ i, s i ∧ ¬ p i m
def Private (p : I → M → Prop) (t : M → Prop) (s : I → Prop) :=
  ∀ i, s i → ∃ m, ¬t m ∧ ¬p i m ∧ (∀ j, s j → j ≠ i → p j m)
def Minimal (p : I → M → Prop) (t : M → Prop) (s : I → Prop) :=
  Suffices p t s ∧ ∀ r : I → Prop, (∀ i, r i → s i) → Suffices p t r → ∀ i, s i → r i
variable {p : I → M → Prop} {t : M → Prop} {s : I → Prop}

theorem dual : Suffices p t s ↔ Hits p t s := by
  constructor
  · intro h m no
    apply Classical.byContradiction
    intro none
    exact no (h m (fun i a => Classical.byContradiction fun v => none ⟨i,a,v⟩))
  · intro h m b
    apply Classical.byContradiction
    intro no
    obtain ⟨i,a,f⟩ := h m no
    exact f (b i a)

theorem singleDeletion (cert : Private p t s) {i : I} (si : s i) :
    ¬Suffices p t (fun j => s j ∧ j ≠ i) := by
  obtain ⟨m,no,_,b⟩ := cert i si
  exact fun h => no (h m fun j e => b j e.1 e.2)

theorem minimalIff : Minimal p t s ↔ Suffices p t s ∧ Private p t s := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro no
    let r := fun j => s j ∧ j ≠ i
    have ok : Suffices p t r := by
      intro m b
      apply Classical.byContradiction
      intro bad
      have ni : ¬ p i m := by
        intro pi
        apply bad
        apply h.1 m
        intro j a
        by_cases e : j = i
        · subst j
          exact pi
        · exact b j ⟨a,e⟩
      exact no ⟨m,bad,ni,fun j a e => b j ⟨a,e⟩⟩
    exact (h.2 r (fun _ u => u.1) ok i hi).2 rfl
  · rintro ⟨suf,c⟩
    refine ⟨suf,?_⟩
    intro r sub b i hi
    apply Classical.byContradiction
    intro lost
    exact singleDeletion c hi (fun m h => b m (fun j rj =>
      h j ⟨sub j rj,fun e => lost (e ▸ rj)⟩))

/-- A deletion set disables every listed sufficient route exactly when
    every route is hit. This statement is conditional on an exact inventory. -/
theorem cuts {R : Type} (path : R → I → Prop)
    (complete : ∀ q, Suffices p t q ↔ ∃ r, ∀ i, path r i → q i) (drop : I → Prop) :
    (¬Suffices p t (fun i => ¬drop i)) ↔ ∀ r, ∃ i, path r i ∧ drop i := by
  constructor
  · intro h r
    apply Classical.byContradiction
    intro no
    exact h ((complete _).mpr ⟨r,fun i a d => no ⟨i,a,d⟩⟩)
  · intro h ok
    obtain ⟨r,b⟩ := (complete _).mp ok
    obtain ⟨i,a,d⟩ := h r
    exact b i a d

end Foundations.Certificates
