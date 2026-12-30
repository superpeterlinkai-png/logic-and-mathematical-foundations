/- A syntactic negative translation with contexts. Classical steps are
   represented by an explicit object rule, never a Lean instance. -/
set_option autoImplicit false
namespace Foundations.Translation
inductive F where
  | atom (i : Nat)
  | bot
  | arr (a b : F)
  | pair (a b : F)
open F
def neg (a : F) := arr a bot
def dn (a : F) := neg (neg a)
def tr : F → F
  | atom i => dn (atom i)
  | bot => bot
  | arr a b => arr (tr a) (tr b)
  | pair a b => pair (tr a) (tr b)

inductive Der (classicalRule : Bool) : List F → F → Prop where
  | hyp {g a} : a ∈ g → Der classicalRule g a
  | abs {g a b} : Der classicalRule (a::g) b → Der classicalRule g (arr a b)
  | app {g a b} : Der classicalRule g (arr a b) → Der classicalRule g a → Der classicalRule g b
  | introPair {g a b} : Der classicalRule g a → Der classicalRule g b → Der classicalRule g (pair a b)
  | fst {g a b} : Der classicalRule g (pair a b) → Der classicalRule g a
  | snd {g a b} : Der classicalRule g (pair a b) → Der classicalRule g b
  | absurd {g a} : Der classicalRule g bot → Der classicalRule g a
  | classicalStep {g a} : classicalRule = true → Der classicalRule g (dn a) → Der classicalRule g a

variable {c : Bool} {g h : List F} {a b : F}
theorem weaken (p : Der c g a) (sub : ∀ x, x ∈ g → x ∈ h) : Der c h a := by
  induction p generalizing h with
  | hyp m => exact .hyp (sub _ m)
  | abs _ ih =>
    apply Der.abs
    apply ih
    intro x m
    rcases List.mem_cons.mp m with e | t
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (sub _ t))
  | app _ _ i j => exact .app (i sub) (j sub)
  | introPair _ _ i j => exact .introPair (i sub) (j sub)
  | fst _ i => exact .fst (i sub)
  | snd _ i => exact .snd (i sub)
  | absurd _ i => exact .absurd (i sub)
  | classicalStep e _ i => exact .classicalStep e (i sub)

theorem lift (p : Der c g a) : Der c (b::g) a :=
  weaken p fun _ m => List.mem_cons.mpr (.inr m)

theorem top : Der c (a::g) a := .hyp (List.mem_cons.mpr (.inl rfl))

theorem mapDN (p : Der false g (dn a)) (f : Der false g (arr a b)) :
    Der false g (dn b) :=
  .abs (.app (lift p) (.abs (.app (lift top) (.app (lift (lift f)) top))))

theorem stable (a : F) (p : Der false g (dn (tr a))) : Der false g (tr a) := by
  induction a generalizing g with
  | bot => exact .app p (.abs top)
  | atom i =>
    change Der false g (neg (neg (atom i)))
    exact .abs (.app (lift p) (.abs (.app top (lift top))))
  | arr a b _ ih =>
    apply Der.abs
    exact ih (mapDN (lift p) (.abs (.app top (lift top))))
  | pair a b l r =>
    exact .introPair (l (mapDN p (.abs (.fst top)))) (r (mapDN p (.abs (.snd top))))

theorem translate (p : Der true g a) : Der false (g.map tr) (tr a) := by
  induction p with
  | hyp m => exact .hyp (List.mem_map_of_mem tr m)
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | introPair _ _ i j => exact .introPair i j
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | absurd _ i => exact .absurd i
  | classicalStep _ _ i => exact stable _ i

theorem substContext (p : Der c g a) (σ : ∀ x, x ∈ g → Der c h x) : Der c h a := by
  induction p generalizing h with
  | hyp m => exact σ _ m
  | abs _ ih =>
    apply Der.abs
    apply ih
    intro x m
    rcases List.mem_cons.mp m with rfl | t
    · exact top
    · exact lift (σ _ t)
  | app _ _ i j => exact .app (i σ) (j σ)
  | introPair _ _ i j => exact .introPair (i σ) (j σ)
  | fst _ i => exact .fst (i σ)
  | snd _ i => exact .snd (i σ)
  | absurd _ i => exact .absurd (i σ)
  | classicalStep e _ i => exact .classicalStep e (i σ)

theorem cut (p : Der c g a) (q : Der c (a::g) b) : Der c g b := by
  apply substContext q
  intro x m
  rcases List.mem_cons.mp m with rfl | t
  · exact p
  · exact .hyp t

theorem restore (p : Der true g a)
    (ctx : ∀ x, x ∈ g → Der false g (tr x))
    (goal : Der false g (arr (tr a) a)) : Der false g a := by
  apply Der.app goal
  apply substContext (translate p)
  intro x m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact ctx y hy

/-- Change only the rule flag. -/
theorem includeInt (p : Der false g a) : Der true g a := by
  induction p with
  | hyp m => exact .hyp m
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | introPair _ _ i j => exact .introPair i j
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | absurd _ i => exact .absurd i
  | classicalStep e _ _ => cases e

theorem roundtrip (a : F) (g : List F) :
    (Der true g a → Der true g (tr a)) ∧ (Der true g (tr a) → Der true g a) := by
  induction a generalizing g with
  | bot => exact ⟨id,id⟩
  | atom i =>
    exact ⟨fun h => .abs (.app top (lift h)),fun h => .classicalStep rfl h⟩
  | pair a b l r =>
    exact ⟨fun h => .introPair ((l g).1 h.fst) ((r g).1 h.snd),
           fun h => .introPair ((l g).2 h.fst) ((r g).2 h.snd)⟩
  | arr a b l r =>
    constructor
    · intro h
      exact .abs ((r _).1 (.app (lift h) ((l _).2 top)))
    · intro h
      exact .abs ((r _).2 (.app (lift h) ((l _).1 top)))

theorem exactTranslation : Der true g a ↔ Der false (g.map tr) (tr a) := by
  refine ⟨translate,fun h => (roundtrip a g).2 ?_⟩
  apply substContext (includeInt h)
  intro x m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact (roundtrip y g).1 (.hyp hy)

end Foundations.Translation
