/-!
First-degree entailment with truth and falsity constants. Formulas are in
negation normal form. The two signs of each atom vary independently.
Finite projection and executable sequent validity with certified countermodels.
-/
namespace Foundations.FourValued

abbrev Value := Bool → Bool
abbrev Val (A : Type) := A → Value

def both : Value := fun _ => true
def gap : Value := fun _ => false
def yes : Value := fun s => s
def no : Value := fun s => !s

inductive Form (A : Type) where
  | lit (a : A) (sign : Bool)
  | bit (b : Bool)
  | conj (p q : Form A)
  | disj (p q : Form A)
  deriving Repr

variable {A : Type}
open Form

def neg : Form A → Form A
  | lit a s => lit a (!s)
  | bit b => bit (!b)
  | conj p q => disj (neg p) (neg q)
  | disj p q => conj (neg p) (neg q)

def Holds (v : Val A) : Form A → Prop
  | lit a s => v a s = true
  | bit b => b = true
  | conj p q => Holds v p ∧ Holds v q
  | disj p q => Holds v p ∨ Holds v q

def Entails (f g : Form A) := ∀ v, Holds v f → Holds v g
def Coherent (u : Value) := ¬ (u true = true ∧ u false = true)

theorem neg_neg (p : Form A) : neg (neg p) = p := by
  induction p <;> simp [neg, *]

theorem monotone {v w : Val A} (h : ∀ a s, v a s = true → w a s = true)
    (p : Form A) : Holds v p → Holds w p := by
  induction p with
  | lit a s => exact h a s
  | bit => exact id
  | conj _ _ i j => exact fun e => ⟨i e.1, j e.2⟩
  | disj _ _ i j => exact fun e => Or.elim e (fun t => .inl (i t)) (fun t => .inr (j t))

def Absent (x : A) : Form A → Prop
  | lit a _ => a ≠ x
  | bit _ => True
  | conj p q | disj p q => Absent x p ∧ Absent x q

inductive Policy where
  | unrestricted
  | coherent
  deriving Repr

def Allowed : Policy → Value → Prop
  | .unrestricted, _ => True
  | .coherent, u => Coherent u

section Projection
variable [DecidableEq A]

def update (v : Val A) (x : A) (u : Value) : Val A :=
  fun a => if a = x then u else v a

def subst (x : A) (u : Value) : Form A → Form A
  | lit a s => if a = x then bit (u s) else lit a s
  | bit b => bit b
  | conj p q => conj (subst x u p) (subst x u q)
  | disj p q => disj (subst x u p) (subst x u q)

theorem holds_subst (v : Val A) (x : A) (u : Value) (f : Form A) :
    Holds v (subst x u f) ↔ Holds (update v x u) f := by
  induction f with
  | lit a s => by_cases h : a = x <;> simp [subst, Holds, update, h]
  | bit => exact Iff.rfl
  | conj _ _ i j | disj _ _ i j => simp only [subst, Holds, i, j]

theorem unchanged (v : Val A) (x : A) (u : Value) {g : Form A} (h : Absent x g) :
    Holds (update v x u) g ↔ Holds v g := by
  induction g with
  | lit a s => simp only [Absent] at h; simp [Holds, update, h]
  | bit => exact Iff.rfl
  | conj _ _ i j | disj _ _ i j => simp only [Holds, i h.1, j h.2]

theorem absent_subst (x y : A) (u : Value) (f : Form A)
    (h : y = x ∨ Absent y f) : Absent y (subst x u f) := by
  induction f with
  | lit a s =>
    by_cases e : a = x
    · simp [subst, e, Absent]
    · simp only [subst, if_neg e, Absent]
      exact h.elim (fun t => t.symm ▸ e) id
  | bit => exact True.intro
  | conj _ _ i j | disj _ _ i j =>
    exact ⟨i (h.imp_right And.left), j (h.imp_right And.right)⟩

/-- A single maximal input suffices in the unrestricted case.
    Under local coherence there are exactly two maximal inputs. -/
def project (x : A) (m : Policy) (f : Form A) : Form A :=
  match m with
  | .unrestricted => subst x both f
  | .coherent => disj (subst x yes f) (subst x no f)

theorem absent_project (x y : A) (m : Policy) (f : Form A)
    (h : y = x ∨ Absent y f) : Absent y (project x m f) := by
  cases m with
  | unrestricted => exact absent_subst x y both f h
  | coherent => exact ⟨absent_subst x y yes f h, absent_subst x y no f h⟩

theorem lift_at (v : Val A) (x : A) (u : Value) (f : Form A)
    (h : ∀ s, v x s = true → u s = true) (hf : Holds v f) :
    Holds v (subst x u f) := by
  apply (holds_subst v x u f).mpr
  apply monotone _ f hf
  intro a s
  by_cases e : a = x
  · subst a; simpa [update] using h s
  · simp [update, e]

theorem project_intro (v : Val A) (x : A) (m : Policy) (f : Form A)
    (ok : Allowed m (v x)) (hf : Holds v f) : Holds v (project x m f) := by
  cases m with
  | unrestricted => exact lift_at v x both f (fun _ _ => rfl) hf
  | coherent =>
    cases h : v x true with
    | false =>
      right
      apply lift_at v x no f _ hf
      intro s; cases s <;> simp [no, h]
    | true =>
      left
      apply lift_at v x yes f _ hf
      intro s; cases s with
      | false => exact fun e => False.elim (ok ⟨h, e⟩)
      | true => exact fun _ => rfl

/-- Exact existential projection, including a witness for the eliminated coordinate. -/
theorem project_spec (v : Val A) (x : A) (m : Policy) (f : Form A) :
    Holds v (project x m f) ↔ ∃ u, Allowed m u ∧ Holds (update v x u) f := by
  constructor
  · intro h
    cases m with
    | unrestricted => exact ⟨both, trivial, (holds_subst v x both f).mp h⟩
    | coherent =>
      rcases h with h | h
      · exact ⟨yes, by simp [Allowed, Coherent, yes], (holds_subst v x yes f).mp h⟩
      · exact ⟨no, by simp [Allowed, Coherent, no], (holds_subst v x no f).mp h⟩
  · rintro ⟨u, ok, hf⟩
    apply (unchanged v x u (absent_project x x m f (.inl rfl))).mp
    apply project_intro _ _ _ _ _ hf
    simpa [update] using ok

def forget (m : A → Policy) : List A → Form A → Form A
  | [], f => f
  | x :: xs, f => forget m xs (project x (m x) f)

def Admissible (m : A → Policy) (xs : List A) (v : Val A) :=
  ∀ x, x ∈ xs → Allowed (m x) (v x)

theorem absent_forget (m : A → Policy) (xs : List A) (y : A) (f : Form A)
    (h : y ∈ xs ∨ Absent y f) : Absent y (forget m xs f) := by
  induction xs generalizing f with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with e | e
      · exact .inr (absent_project _ _ _ _ (.inl e))
      · exact .inl e
    · exact .inr (absent_project _ _ _ _ (.inr h))

/-- Simultaneous preservation and reflection of all conclusions omitting xs.
    Each hidden atom has its own fixed policy. Duplicate list entries are harmless. -/
theorem forget_iff (m : A → Policy) (xs : List A) (f g : Form A)
    (hg : ∀ x, x ∈ xs → Absent x g) :
    Entails (forget m xs f) g ↔
      ∀ v, Admissible m xs v → Holds v f → Holds v g := by
  induction xs generalizing f with
  | nil =>
    exact ⟨fun h v _ => h v, fun h v => h v (by simp [Admissible])⟩
  | cons x xs ih =>
    have ax := hg x (by simp)
    have tail : ∀ y, y ∈ xs → Absent y g := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    rw [forget, ih _ tail]
    constructor
    · intro h v ok hf
      exact h v (fun y hy => ok y (List.mem_cons_of_mem _ hy))
        (project_intro _ _ _ _ (ok x (by simp)) hf)
    · intro h v ok hp
      obtain ⟨u, hu, hf⟩ := (project_spec _ _ _ _).mp hp
      apply (unchanged v x u ax).mp
      apply h _ _ hf
      intro y hy
      by_cases e : y = x
      · subst y; simpa [update] using hu
      · simpa [update, e] using ok y ((List.mem_cons.mp hy).resolve_left e)

end Projection

/-! Executable semantic search. A successful branch returns a proof. A failing
    branch returns an actual valuation paired with its refutation proof. -/
section Search

def eval (v : Val A) : Form A → Bool
  | lit a s => v a s
  | bit b => b
  | conj p q => eval v p && eval v q
  | disj p q => eval v p || eval v q

theorem eval_spec (v : Val A) (f : Form A) : eval v f = true ↔ Holds v f := by
  induction f <;> simp [Holds, eval, *]

def keys : Form A → List (A × Bool)
  | lit a s => [(a,s)]
  | bit _ => []
  | conj p q | disj p q => keys p ++ keys q

theorem same_on_keys {v w : Val A} (f : Form A)
    (h : ∀ a s, (a,s) ∈ keys f → w a s = v a s) : Holds w f ↔ Holds v f := by
  induction f with
  | lit a s => simp only [Holds, h a s (by simp [keys])]
  | bit => exact Iff.rfl
  | conj p q i j | disj p q i j =>
    have hp := i (fun a s e => h a s (List.mem_append_of_mem_left _ e))
    have hq := j (fun a s e => h a s (List.mem_append_of_mem_right _ e))
    simp only [Holds, hp, hq]

def Fixed (f g : Form A) (todo : List (A × Bool)) (v w : Val A) :=
  ∀ a s, (a,s) ∈ keys f ++ keys g → (a,s) ∉ todo → w a s = v a s

inductive SearchResult (f g : Form A) (todo : List (A × Bool)) (v : Val A) where
  | found (w : Val A) (hf : Holds w f) (hg : ¬ Holds w g)
  | clear (proof : ∀ w, Fixed f g todo v w → Holds w f → Holds w g)

inductive Answer (f g : Form A) where
  | refuted (w : Val A) (hf : Holds w f) (hg : ¬ Holds w g)
  | valid (proof : Entails f g)

variable [DecidableEq A]

def uniqueKeys : List (A × Bool) → List (A × Bool)
  | [] => []
  | k :: ks => if k ∈ ks then uniqueKeys ks else k :: uniqueKeys ks

theorem key_retained (k : A × Bool) (ks : List (A × Bool)) :
    k ∈ ks → k ∈ uniqueKeys ks := by
  induction ks with
  | nil => exact id
  | cons l ls ih =>
    intro e
    rw [uniqueKeys]
    by_cases h : l ∈ ls
    · rw [if_pos h]
      exact ih ((List.mem_cons.mp e).elim (fun h' => h'.symm ▸ h) id)
    · rw [if_neg h]
      exact List.mem_cons.mpr ((List.mem_cons.mp e).imp_right ih)

def setSign (v : Val A) (k : A × Bool) (b : Bool) : Val A :=
  fun a s => if (a,s) = k then b else v a s

theorem fixNext {f g : Form A} {v w : Val A} {k : A × Bool}
    {ks : List (A × Bool)} {b : Bool} (h : Fixed f g (k :: ks) v w)
    (e : w k.1 k.2 = b) : Fixed f g ks (setSign v k b) w := by
  intro a s used rest
  by_cases eq : (a,s) = k
  · subst k; simpa [setSign] using e
  · simpa [setSign, eq] using h a s used (by simp [eq, rest])

def search (f g : Form A) : (ks : List (A × Bool)) → (v : Val A) → SearchResult f g ks v
  | [], v =>
    if h : eval v f = true ∧ ¬ eval v g = true then
      .found v ((eval_spec _ _).mp h.1) (fun t => h.2 ((eval_spec _ _).mpr t))
    else
      .clear (by
        intro w hw hf
        have e := (same_on_keys (v := v) (w := w) f
          (fun a s t => hw a s (List.mem_append_of_mem_left _ t) (by simp))).mp hf
        apply (same_on_keys (v := v) (w := w) g
          (fun a s t => hw a s (List.mem_append_of_mem_right _ t) (by simp))).mpr
        apply (eval_spec _ _).mp
        by_cases hg : eval v g = true
        · exact hg
        · exact False.elim (h ⟨(eval_spec _ _).mpr e, hg⟩))
  | k :: ks, v =>
    match search f g ks (setSign v k false) with
    | .found w hf hg => .found w hf hg
    | .clear h₀ =>
      match search f g ks (setSign v k true) with
      | .found w hf hg => .found w hf hg
      | .clear h₁ => .clear (by
          intro w h
          cases e : w k.1 k.2 with
          | false => exact h₀ w (fixNext h e)
          | true => exact h₁ w (fixNext h e))

def decideWithWitness (f g : Form A) : Answer f g :=
  match search f g (uniqueKeys (keys f ++ keys g)) (fun _ => gap) with
  | .found w hf hg => .refuted w hf hg
  | .clear h => .valid (fun w => h w (fun a s used missing =>
      False.elim (missing (key_retained (a,s) _ used))))

def Answer.accepted {f g : Form A} : Answer f g → Bool
  | .valid _ => true
  | .refuted _ _ _ => false

theorem answer_spec {f g : Form A} (z : Answer f g) : z.accepted = true ↔ Entails f g := by
  cases z with
  | valid h => exact ⟨fun _ => h, fun _ => rfl⟩
  | refuted w hf hg => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (hg (h w hf))⟩

theorem checker_iff (f g : Form A) :
    (decideWithWitness f g).accepted = true ↔ Entails f g :=
  answer_spec _

/-- The executable checker also decides consequence under any mixture of the
    two policies on hidden atoms, provided they are absent from the goal. -/
theorem check_visible_iff (m : A → Policy) (xs : List A) (f g : Form A)
    (hg : ∀ x, x ∈ xs → Absent x g) :
    (decideWithWitness (forget m xs f) g).accepted = true ↔
      ∀ v, Admissible m xs v → Holds v f → Holds v g :=
  (checker_iff _ _).trans (forget_iff m xs f g hg)

end Search

def premises : List (Form A) → Form A
  | [] => bit true
  | f :: fs => conj f (premises fs)

def conclusions : List (Form A) → Form A
  | [] => bit false
  | f :: fs => disj f (conclusions fs)

theorem holds_premises (v : Val A) (fs : List (Form A)) :
    Holds v (premises fs) ↔ ∀ f, f ∈ fs → Holds v f := by
  induction fs with
  | nil => simp [Holds, premises]
  | cons f fs ih =>
    simp only [premises, Holds, ih]
    constructor
    · rintro ⟨h, hs⟩ g hg
      exact (List.mem_cons.mp hg).elim (fun e => e.symm ▸ h) (hs g)
    · exact fun h => ⟨h f (by simp), fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem holds_conclusions (v : Val A) (gs : List (Form A)) :
    Holds v (conclusions gs) ↔ ∃ g, g ∈ gs ∧ Holds v g := by
  induction gs with
  | nil => simp [Holds, conclusions]
  | cons g gs ih =>
    simp only [conclusions, Holds, ih]
    constructor
    · rintro (h | ⟨f, hf, e⟩)
      · exact ⟨g, by simp, h⟩
      · exact ⟨f, List.mem_cons_of_mem _ hf, e⟩
    · rintro ⟨f, hf, h⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inl h
      · exact .inr ⟨f, hf, h⟩

theorem sequent_iff [DecidableEq A] (fs gs : List (Form A)) :
    (decideWithWitness (premises fs) (conclusions gs)).accepted = true ↔
    ∀ v, (∀ f, f ∈ fs → Holds v f) → ∃ g, g ∈ gs ∧ Holds v g := by
  simp only [checker_iff, Entails, holds_premises, holds_conclusions]

/-! NOR identities and necessary and sufficient conditions for disjunctive syllogism. -/
def nor (p q : Form A) := neg (disj p q)
def ds (p q : Form A) := conj (disj p q) (neg p)

theorem nor_rewrites (p q : Form A) (v : Val A) :
    (Holds v (nor (nor p q) (nor p q)) ↔ Holds v (disj p q)) ∧
    (Holds v (nor p p) ↔ Holds v (neg p)) := by
  simp [nor, neg, Holds, neg_neg]

theorem nor_rewrites_negative (p q : Form A) (v : Val A) :
    (Holds v (neg (nor (nor p q) (nor p q))) ↔ Holds v (neg (disj p q))) ∧
    (Holds v (neg (nor p p)) ↔ Holds v (neg (neg p))) := by
  simp [nor, neg, Holds, neg_neg]

theorem ds_fixed (p q : Form A) :
    Entails (ds p q) q ↔ Entails (conj p (neg p)) q := by
  constructor
  · exact fun h v t => h v ⟨.inl t.1, t.2⟩
  · exact fun h v t => t.1.elim (fun e => h v ⟨e, t.2⟩) id

theorem ds_all (v : Val A) (p : Form A) :
    (∀ q, Holds v (ds p q) → Holds v q) ↔ ¬ (Holds v p ∧ Holds v (neg p)) := by
  constructor
  · exact fun h t => Bool.noConfusion (h (bit false) ⟨.inl t.1, t.2⟩)
  · exact fun h _ t => t.1.elim (fun e => False.elim (h ⟨e, t.2⟩)) id

namespace Example
-- Atom false denotes p. Atom true denotes q.
def p : Form Bool := lit false true
def q : Form Bool := lit true true
def witness : Val Bool := fun x => if x then gap else both

theorem counterexample :
    Holds witness (ds p q) ∧
    Holds witness (nor (nor p q) (nor p q)) ∧ Holds witness (nor p p) ∧
    ¬ Holds witness q :=
  ⟨⟨.inl rfl, rfl⟩, (nor_rewrites p q witness).1.mpr (.inl rfl),
   (nor_rewrites p q witness).2.mpr rfl, Bool.noConfusion⟩

theorem local_repair (v : Val Bool) (h : Coherent (v false)) :
    Holds v (ds p q) → Holds v q := (ds_all v p).mpr h q

theorem unrestricted_projection (v : Val Bool) :
    Holds v (project false .unrestricted (ds p q)) := ⟨.inl rfl, rfl⟩

theorem coherent_projection (v : Val Bool) :
    Holds v (project false .coherent (ds p q)) ↔ Holds v q := by
  simp [project, subst, ds, p, q, Holds, neg, yes, no]

theorem no_extra_conclusion (g : Form Bool) (h : Absent false g) :
    Entails (ds p q) g ↔ ∀ v, Holds v g := by
  constructor
  · intro e v
    exact (unchanged v false both h).mp (e _ ⟨.inl rfl, rfl⟩)
  · exact fun e v _ => e v

/-- Display the actual countermodel as positive and negative bits, p first. -/
def bits {f g : Form Bool} : Answer f g → Option (Bool × Bool × Bool × Bool)
  | .valid _ => none
  | .refuted v _ _ => some (v false true, v false false, v true true, v true false)

theorem search_finds_conflict :
    bits (decideWithWitness (ds p q) q) = some (true, true, false, false) := by rfl

theorem search_accepts_repair :
    (decideWithWitness (project false .coherent (ds p q)) q).accepted = true := by rfl

end Example
end Foundations.FourValued
