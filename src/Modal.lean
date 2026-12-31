/- Modal correspondence for partitions and inverse-image valuations. -/
set_option autoImplicit false
namespace Foundations.Modal

universe u v t s
variable {W : Type u} {A : Type v} {D : Type t} {E : Type s}

structure Scene (W : Type u) (A : Type v) where
  available : W → Prop
  right : W → Prop
  answer : W → A

namespace Scene
variable (m : Scene W A)

def Possible (p : W → Prop) : Prop := ∃ w, m.available w ∧ p w

def Required (p : W → Prop) : Prop := ∀ w, m.available w → m.right w → p w

def Ensures (w : W) (p : W → Prop) : Prop :=
  ∀ z, m.available z → m.answer z = m.answer w → p z

def CanEnsure (p : W → Prop) : Prop :=
  ∃ w, m.available w ∧ m.Ensures w p

def ByAnswer (p : W → Prop) : Prop :=
  ∀ w, m.available w → p w → m.Ensures w p

theorem ensure_possible {p : W → Prop} (h : m.CanEnsure p) : m.Possible p := by
  obtain ⟨w, hw, cell⟩ := h
  exact ⟨w, hw, cell w hw rfl⟩

theorem byAnswer_iff {p : W → Prop} (fixed : m.ByAnswer p) :
    m.CanEnsure p ↔ m.Possible p := by
  refine ⟨m.ensure_possible, ?_⟩
  rintro ⟨w, hw, hp⟩
  exact ⟨w, hw, fixed w hw hp⟩

theorem weak_iff :
    (∀ p, m.Required p → m.Possible p) ↔ m.Possible m.right := by
  constructor
  · exact fun all => all m.right (fun _ _ good => good)
  · rintro ⟨w, hw, good⟩ p req
    exact ⟨w, hw, req w hw good⟩

theorem strong_iff :
    (∀ p, m.Required p → m.CanEnsure p) ↔ m.CanEnsure m.right := by
  constructor
  · exact fun all => all m.right (fun _ _ good => good)
  · rintro ⟨w, hw, cell⟩ p req
    exact ⟨w, hw, fun z hz same => req z hz (cell z hz same)⟩

theorem byAnswer_compl {p : W → Prop} (h : m.ByAnswer p) :
    m.ByAnswer (fun w => ¬ p w) :=
  fun w hw no z hz eq yes => no (h z hz yes w hw eq.symm)

theorem distinct_answers
    (uniq : ∀ w z, m.available w → m.available z → m.answer z = m.answer w → z = w)
    (p : W → Prop) : m.CanEnsure p ↔ m.Possible p :=
  m.byAnswer_iff (fun w hw hp z hz eq => (uniq w z hw hz eq).symm ▸ hp)

/-- Restrict valuations to inverse images of predicates on D. -/
def ValidFor (d : W → D) : Prop :=
  ∀ p : D → Prop, m.Required (fun w => p (d w)) → m.CanEnsure (fun w => p (d w))

def GoodDescription (d : W → D) (x : D) : Prop :=
  ∃ y, m.available y ∧ m.right y ∧ d y = x

theorem description_iff (d : W → D) :
    m.ValidFor d ↔ m.CanEnsure (fun z => m.GoodDescription d (d z)) := by
  constructor
  · intro valid
    exact valid (m.GoodDescription d) (fun w hw good => ⟨w, hw, good, rfl⟩)
  · rintro ⟨w, hw, cell⟩ p req
    refine ⟨w, hw, ?_⟩
    intro z hz same
    obtain ⟨y, hy, good, eq⟩ := cell z hz same
    exact eq ▸ req y hy good

theorem coarsen {d : W → D} (h : m.ValidFor d) (forget : D → E) :
    m.ValidFor (fun w => forget (d w)) :=
  fun p req => h (fun x => p (forget x)) req

theorem answer_iff : m.ValidFor m.answer ↔ m.Possible m.right := by
  constructor
  · intro h
    obtain ⟨w, _, cell⟩ := m.ensure_possible ((m.description_iff _).mp h)
    obtain ⟨y, hy, good, _⟩ := cell
    exact ⟨y, hy, good⟩
  · rintro ⟨w, hw, good⟩
    exact (m.description_iff _).mpr ⟨w, hw, fun _ _ eq => ⟨w, hw, good, eq.symm⟩⟩

theorem full_iff : m.ValidFor (fun w => w) ↔ m.CanEnsure m.right := m.strong_iff

-- The witness can be chosen uniformly over all valuations on D.
theorem uniform_iff (d : W → D) :
    m.ValidFor d ↔ ∃ w, m.available w ∧ ∀ p : D → Prop,
      m.Required (fun x => p (d x)) → m.Ensures w (fun x => p (d x)) := by
  constructor
  · intro h
    obtain ⟨w, hw, cell⟩ := (m.description_iff d).mp h
    refine ⟨w, hw, ?_⟩
    intro p req z hz eq
    obtain ⟨y, hy, mark, same⟩ := cell z hz eq
    exact same ▸ req y hy mark
  · rintro ⟨w, hw, h⟩ p req
    exact ⟨w, hw, h p req⟩

-- Only the restriction of the kernel relation to the active domain matters.
theorem kernel_mono {d : W → D} {e : W → E} (valid : m.ValidFor d)
    (le : ∀ y z, m.available y → m.available z → d y = d z → e y = e z) :
    m.ValidFor e := by
  obtain ⟨w, hw, cell⟩ := (m.description_iff d).mp valid
  refine (m.description_iff e).mpr ⟨w, hw, ?_⟩
  intro z hz eq
  obtain ⟨y, hy, mark, same⟩ := cell z hz eq
  exact ⟨y, hy, mark, le y z hy hz same⟩

-- Vary the marked subset while fixing the active domain and partition.
theorem all_marks_iff (d : W → D) :
    (∀ r : W → Prop, m.Possible r → ({m with right := r} : Scene W A).ValidFor d) ↔
    ∀ x, m.available x → m.CanEnsure (fun z => d z = d x) := by
  constructor
  · intro all x hx
    have h := all (fun y => y = x) ⟨x, hx, rfl⟩
    exact h (fun t => t = d x) (fun y _ eq => congrArg d eq)
  · rintro all r ⟨x, hx, hr⟩ p req
    obtain ⟨w, hw, cell⟩ := all x hx
    refine ⟨w, hw, ?_⟩
    intro z hz eq
    exact (cell z hz eq).symm ▸ req x hx hr

/-- Test whether some nonempty fiber has image contained in the marked image. -/
def checkTable [DecidableEq A] [DecidableEq D]
    (rows : List W) (ok : W → Bool) (act : W → A) (d : W → D) : Bool :=
  rows.any fun w => rows.all fun z =>
    decide (act z ≠ act w) ||
      rows.any fun y => ok y && decide (d y = d z)

private theorem both {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  cases x
  · exact ⟨fun h => False.elim (Bool.noConfusion h),
           fun h => False.elim (Bool.noConfusion h.1)⟩
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem someRow {xs : List W} {f : W → Bool} :
    xs.any f = true ↔ ∃ x, x ∈ xs ∧ f x = true := by
  induction xs with
  | nil =>
    exact ⟨fun h => False.elim (Bool.noConfusion (show false = true from h)),
           fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil _ h)⟩
  | cons a xs ih =>
    rw [List.any_cons]
    refine (Bool.or_eq_true_iff _ _).trans ⟨?_, ?_⟩
    · rintro (ha | rest)
      · exact ⟨a, .head _, ha⟩
      · obtain ⟨b, hb, yes⟩ := ih.mp rest
        exact ⟨b, .tail _ hb, yes⟩
    · rintro ⟨b, mem, yes⟩
      cases mem with
      | head => exact Or.inl yes
      | tail _ h => exact Or.inr (ih.mpr ⟨b, h, yes⟩)

private theorem everyRow {xs : List W} {f : W → Bool} :
    xs.all f = true ↔ ∀ x, x ∈ xs → f x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil _ h), fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.all_cons]
    refine both.trans ⟨?_, ?_⟩
    · rintro ⟨ha, rest⟩ b mem
      cases mem with
      | head => exact ha
      | tail _ h => exact ih.mp rest b h
    · exact fun all => ⟨all a (.head _), ih.mpr (fun b h => all b (.tail _ h))⟩

theorem checkTable_spec [DecidableEq A] [DecidableEq D]
    (rows : List W) (ok : W → Bool) (d : W → D)
    (complete : ∀ w, w ∈ rows ↔ m.available w)
    (correct : ∀ w, w ∈ rows → (ok w = true ↔ m.right w)) :
    checkTable rows ok m.answer d = true ↔ m.ValidFor d := by
  unfold checkTable
  refine someRow.trans (Iff.trans ?_ (m.description_iff d).symm)
  constructor
  · rintro ⟨w, hw, all⟩
    refine ⟨w, (complete w).mp hw, ?_⟩
    intro z hz same
    have split := (Bool.or_eq_true_iff _ _).mp (everyRow.mp all z ((complete z).mpr hz))
    obtain ⟨y, hy, row⟩ := someRow.mp (split.resolve_left
      (fun ne => (of_decide_eq_true ne) same))
    obtain ⟨yes, eq⟩ := both.mp row
    exact ⟨y, (complete y).mp hy, (correct y hy).mp yes, of_decide_eq_true eq⟩
  · rintro ⟨w, hw, cell⟩
    refine ⟨w, (complete w).mpr hw, everyRow.mpr ?_⟩
    intro z hz
    apply (Bool.or_eq_true_iff _ _).mpr
    by_cases same : m.answer z = m.answer w
    · obtain ⟨y, hy, yes, eq⟩ := cell z ((complete z).mp hz) same
      have mem := (complete y).mpr hy
      exact Or.inr (someRow.mpr ⟨y, mem, both.mpr ⟨(correct y mem).mpr yes, decide_eq_true eq⟩⟩)
    · exact Or.inl (decide_eq_true same)

end Scene

namespace Square

abbrev Point := Bool × Bool

def first (w : Point) : Prop := w.1 = true
def second (w : Point) : Prop := w.2 = true

def stripe : Scene Point Bool where
  available := fun _ => True
  right := fun w => ¬ first w
  answer := Prod.fst

theorem first_invariant : stripe.ByAnswer first :=
  fun _ _ yes _ _ eq => eq.trans yes

theorem second_fiber :
    stripe.Possible (fun w => ¬ first w ∧ second w) ∧
    ¬ stripe.Required second ∧ ¬ stripe.CanEnsure second := by
  refine ⟨⟨(false, true), trivial, Bool.noConfusion, rfl⟩, ?_, ?_⟩
  · exact fun h => Bool.noConfusion (h (false, false) trivial Bool.noConfusion)
  · rintro ⟨w, _, h⟩
    exact Bool.noConfusion (h (w.1, false) trivial rfl)

def singleton : Scene Point Bool :=
  { stripe with right := fun w => ¬ first w ∧ second w }

theorem separation :
    singleton.Possible singleton.right ∧ singleton.Required second ∧
    singleton.Possible second ∧ ¬ singleton.CanEnsure second ∧
    singleton.ValidFor singleton.answer ∧ ¬ singleton.ValidFor (fun w => w) := by
  have good : singleton.Possible singleton.right :=
    ⟨(false, true), trivial, Bool.noConfusion, rfl⟩
  have req : singleton.Required second := fun _ _ h => h.2
  have no : ¬ singleton.CanEnsure second := second_fiber.2.2
  exact ⟨good, req, singleton.weak_iff.mpr good second req, no,
    singleton.answer_iff.mpr good, fun h => no (h second req)⟩

def rows : List Point :=
  [(false, false), (false, true), (true, false), (true, true)]

def tests : List Bool :=
  let both := fun w : Point => (!w.1) && w.2
  [Scene.checkTable rows both Prod.fst Prod.fst,
   Scene.checkTable rows both Prod.fst Prod.snd,
   Scene.checkTable rows both Prod.fst id,
   Scene.checkTable rows (fun w => !w.1) Prod.fst id]

theorem tests_result : tests = [true, false, false, true] := rfl

theorem second_invalid : ¬ singleton.ValidFor Prod.snd := by
  have cover : ∀ w, w ∈ rows ↔ singleton.available w := by
    rintro ⟨b, c⟩
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    cases b <;> cases c
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  have agrees : ∀ w, w ∈ rows → (((!w.1) && w.2) = true ↔ singleton.right w) := by
    rintro ⟨b, c⟩ _
    cases b
    · exact ⟨fun h => ⟨Bool.noConfusion, h⟩, fun h => h.2⟩
    · exact ⟨fun h => False.elim (Bool.noConfusion (show false = true from h)),
             fun h => False.elim (h.1 rfl)⟩
  intro h
  have yes := (singleton.checkTable_spec rows (fun w => (!w.1) && w.2) Prod.snd
    cover agrees).mpr h
  exact Bool.noConfusion (show false = true from yes)

end Square
end Foundations.Modal
