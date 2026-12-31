import TightSyntax
import TightFollow
set_option autoImplicit false
namespace Foundations.Tight.Exact
open Recall Recall.BForm ThreePolarity

variable {H : Type} {s : Slice H} {v : Val H} {w : Val Name}
  {x : H} {y : Name} {a f q g : BForm} {π : Name → H}

def PositiveAt {I : Type} (r : Slice I) (s : Slice H) (v : Val H) (x : H) (w : Val I) (y : I) (a : BForm) :=
  ∀ n, dst s v a n x → dst r w a n y
def NegativeAt {I : Type} (r : Slice I) (s : Slice H) (v : Val H) (x : H) (w : Val I) (y : I) (a : BForm) :=
  ∀ n, dst r w a n y → dst s v a n x

/-- Stop at each outermost box. Signs concern occurrences in the
    original formula. The local direction reverses under negation. -/
theorem outside_on {I : Type} {r : Slice I} {w : Val I} {y : I}
    (atoms : ∀ p t, v p t x ↔ w p t y) (a : BForm) :
    (All (fun b => NegativeAt r s v x w y (box b)) (outer true a) →
      All (fun b => PositiveAt r s v x w y (box b)) (outer false a) → PositiveAt r s v x w y a) ∧
    (All (fun b => NegativeAt r s v x w y (box b)) (outer false a) →
      All (fun b => PositiveAt r s v x w y (box b)) (outer true a) → NegativeAt r s v x w y a) := by
  induction a with
  | atom p => exact ⟨fun _ _ n => (atoms p n).mp,fun _ _ n => (atoms p n).mpr⟩
  | neg _ ih =>
    exact ⟨fun m p n e h => e (ih.2 m p n h),fun m p n e h => e (ih.1 m p n h)⟩
  | next _ ih => exact ⟨fun m p n => ih.1 m p (n+1),fun m p n => ih.2 m p (n+1)⟩
  | box b _ => exact ⟨fun _ h => h b (.head _),fun h _ => h b (.head _)⟩
  | conj _ _ ih jh =>
    exact ⟨fun m p n e => ⟨ih.1 m.left p.left n e.1,jh.1 m.right p.right n e.2⟩,
      fun m p n e => ⟨ih.2 m.left p.left n e.1,jh.2 m.right p.right n e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun m p _ ⟨t,l,e,h⟩ => ⟨t,l,ih.1 m.left p.left t e,
        fun j u b => jh.1 m.right p.right j (h j u b)⟩,
      fun m p _ ⟨t,l,e,h⟩ => ⟨t,l,ih.2 m.left p.left t e,
        fun j u b => jh.2 m.right p.right j (h j u b)⟩⟩

abbrev Plus (s : Slice H) (v : Val H) (x : H) (w : Val Name) (y : Name) (a : BForm) :=
  PositiveAt U s v x w y a
abbrev Minus (s : Slice H) (v : Val H) (x : H) (w : Val Name) (y : Name) (a : BForm) :=
  NegativeAt U s v x w y a

theorem outside (atoms : ∀ p t, v p t x ↔ w p t y) (a : BForm) :
    (All (fun b => Minus s v x w y (box b)) (outer true a) →
      All (fun b => Plus s v x w y (box b)) (outer false a) → Plus s v x w y a) ∧
    (All (fun b => Minus s v x w y (box b)) (outer false a) →
      All (fun b => Plus s v x w y (box b)) (outer true a) → Minus s v x w y a) :=
  outside_on atoms a

theorem all_of {a : BForm} {l : List BForm} {p : BForm → Prop}
    (d : All (· = a) l) (h : p a) : All p l := by
  intro b e
  rw [d b e]
  exact h

theorem root_ok (p : Plan a f q g) (h : ∀ i t, v i t x ↔ w i t base)
    (m : Minus s v x w base (box f)) (n : Minus s v x w base (box g)) :
    Plus s v x w base a := by
  apply (outside h a).1 _ (nil p.pos)
  intro b e
  rcases p.neg b e with rfl|rfl
  · exact m
  exact n

def Respects (s : Slice H) (v : Val H) (π : Name → H) (q : BForm) (x : Name) :=
  ∀ t y, U t x y → dst s v (box q) t (π x) → dst s v (box q) t (π y)

def Answer (s : Slice H) (v : Val H) (π : Name → H) (q : BForm) (x : Name) (f : BForm) :=
  ∀ t, ¬dst s v (box f) t (π x) → ∃ y, U t x y ∧ ¬ dst s v f t (π y) ∧
    (outer true f ≠ [] → Respects s v π q y)

theorem answer (h : Answer s v π q y f)
    (d : ∀ z, (outer true f ≠ [] → Respects s v π q z) → Minus s v (π z) w z f) :
    Minus s v (π y) w y (box f) := by
  intro n e
  apply Classical.byContradiction
  intro b
  obtain ⟨z,u,r,l⟩ := h n b
  exact r (d z l n (e z u))

theorem preserve (m : Memory s) (r : Respects s v π q y)
    (d : ∀ z, Plus s v (π z) w z q) : Plus s v (π y) w y (box q) :=
  fun n e z u => d z n ((r n z u e) _ ((m.eqv n).refl _))

theorem combine (m : Memory s) (p : Plan a f q g)
    (first : Answer s v π q base f) (localG : ∀ x, Answer s v π q x g) :
    Plus s v (π base) (Sample.atoms v π) base a := by
  let w := Sample.atoms v π
  have eq (x : Name) (i t : Nat) : v i t (π x) ↔ w i t x := Iff.rfl
  have both : (∀ x, Minus s v (π x) w x (box g)) ∧
      ∀ x, Respects s v π q x → Plus s v (π x) w x (box q) := by
    rcases p.body.inside with ⟨b,e,l⟩|⟨_,b,e,l⟩
    · have n (x : Name) : Minus s v (π x) w x (box g) :=
        answer (localG x) (fun z _ => (outside (eq z) g).2 (nil b.2) (nil b.1))
      exact ⟨n,fun _ r => preserve m r
        (fun z => (outside (eq z) q).1 (all_of l (n z)) (nil e))⟩
    · have h (z : Name) : Plus s v (π z) w z q :=
        (outside (eq z) q).1 (nil b.1) (nil b.2)
      refine ⟨fun x => answer (localG x) ?_,fun _ r => preserve m r h⟩
      intro z r
      apply (outside (eq z) g).2 (nil e)
      by_cases u : outer true g=[]
      · exact nil u
      exact all_of l (preserve m (r u) h)
  apply root_ok p (eq base) _ (both.1 base)
  apply answer first
  intro z r
  apply (outside (eq z) f).2 (all_of p.body.fn (both.1 z))
  by_cases u : outer true f=[]
  · exact nil u
  exact all_of p.body.fp (both.2 z (r u))

end Foundations.Tight.Exact
