/-!
ObjectRank on atomic contexts. A requirement at x has one exceptional object x
and a set of possible earlier witnesses. Different requirements are conjunctive.
-/
namespace Foundations.ContextRank

variable {X : Type}

/-- All objects of least rank in the antecedent satisfy the consequent. -/
def Holds (r : X → Nat) (A B : X → Prop) : Prop :=
  ∀ x, A x → (∀ y, A y → r x ≤ r y) → B x

/-- The two predicates are the extents of two separate atomic attributes. -/
def left (x : X) (W : X → Prop) (y : X) : Prop := y = x ∨ W y
def right (x : X) (W : X → Prop) (y : X) : Prop := y ≠ x ∧ W y

theorem earlier (r : X → Nat) (x : X) (W : X → Prop) :
    Holds r (left x W) (right x W) ↔ ∃ y, W y ∧ r y < r x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply (h x (Or.inl rfl) _).1 rfl
    intro y hy
    rcases hy with hxy | hw
    · subst y
      exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun hl => hn ⟨y, hw, hl⟩)
  · rintro ⟨y, hy, hlt⟩ u hu hmin
    have ne : u ≠ x := by
      intro he
      subst u
      exact (Nat.not_le_of_lt hlt) (hmin y (Or.inr hy))
    exact ⟨ne, hu.resolve_left ne⟩

/-- Different slots at a row x correspond to different conditionals. -/
structure Net (X : Type) where
  slot : X → Type
  win : (x : X) → slot x → X → Prop

variable (D : Net X)

def Model (r : X → Nat) : Prop :=
  ∀ x i, Holds r (left x (D.win x i)) (right x (D.win x i))

def Compatible : Prop := ∃ r, Model D r

def Least (r : X → Nat) : Prop :=
  Model D r ∧ ∀ s, Model D s → ∀ x, r x ≤ s x

/-- Nonempty subfamilies must have a material model activating a member. -/
def Valid : Prop :=
  ∀ E : (x : X) → D.slot x → Prop, (∃ x i, E x i) →
    ∃ y, (∀ x i, E x i → left x (D.win x i) y → right x (D.win x i) y) ∧
      ∃ x i, E x i ∧ left x (D.win x i) y

theorem model_iff (r : X → Nat) :
    Model D r ↔ ∀ x i, ∃ y, D.win x i y ∧ r y < r x :=
  ⟨fun h x i => (earlier r x _).mp (h x i), fun h x i => (earlier r x _).mpr (h x i)⟩

private theorem minimum (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases h' : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := h'
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_lt (fun lt => h' ⟨m, lt, hm⟩)⟩

theorem valid_of_compatible (hc : Compatible D) : Valid D := by
  obtain ⟨r, hr⟩ := hc
  rintro E ⟨u, j, hj⟩
  obtain ⟨_, ⟨x, i, hi, rfl⟩, hmin⟩ :=
    minimum (fun n => ∃ x i, E x i ∧ r x = n) ⟨r u, u, j, hj, rfl⟩
  obtain ⟨y, hy, hl⟩ := (model_iff D r).mp hr x i
  refine ⟨y, ?_, x, i, hi, Or.inr hy⟩
  intro v k hv ha
  have ne : y ≠ v := by
    intro he
    subst v
    exact (Nat.not_le_of_lt hl) (hmin (r y) ⟨y, k, hv, rfl⟩)
  exact ⟨ne, ha.resolve_left ne⟩

/-- Each coordinate attains a minimum among all models. Taking all minima
at once still satisfies every requirement. -/
theorem least_exists (hc : Compatible D) : ∃ r, Least D r := by
  obtain ⟨s, hs⟩ := hc
  let V := fun x n => ∃ r, Model D r ∧ r x = n
  have minAt := fun x => minimum (V x) ⟨s x, s, hs, rfl⟩
  let t := fun x => Classical.choose (minAt x)
  have le : ∀ r, Model D r → ∀ x, t x ≤ r x :=
    fun r hr x => (Classical.choose_spec (minAt x)).2 (r x) ⟨r, hr, rfl⟩
  refine ⟨t, (model_iff D t).mpr ?_, le⟩
  intro x i
  have hv : V x (t x) := (Classical.choose_spec (minAt x)).1
  obtain ⟨r, hr, he⟩ := hv
  obtain ⟨y, hy, hl⟩ := (model_iff D r).mp hr x i
  exact ⟨y, hy, Nat.lt_of_le_of_lt (le r hr y) (he ▸ hl)⟩

/-- Feasibility of x before round k, with round 0 included at k = 1. -/
def before : Nat → X → Prop
  | 0, _ => False
  | k + 1, x => ∀ i, ∃ y, D.win x i y ∧ before k y

theorem before_of_model {r : X → Nat} (hr : Model D r) (k : Nat) :
    ∀ x, r x < k → before D k x := by
  induction k with
  | zero => exact fun x hx => False.elim ((Nat.not_lt_zero (r x)) hx)
  | succ k ih =>
    intro x hx i
    obtain ⟨y, hy, hl⟩ := (model_iff D r).mp hr x i
    exact ⟨y, hy, ih y (Nat.lt_of_lt_of_le hl (Nat.lt_succ_iff.mp hx))⟩

/-- If all of x's requirements are met before k, lowering x to k preserves
a model. The least model must already put x no later than k. -/
theorem no_delay {r : X → Nat} (hr : Least D r) (x : X) (k : Nat)
    (h : ∀ i, ∃ y, D.win x i y ∧ r y < k) : r x ≤ k := by
  letI := Classical.propDecidable
  by_cases hx : r x ≤ k
  · exact hx
  let s := fun u => if u = x then k else r u
  have le : ∀ u, s u ≤ r u := by
    intro u
    by_cases hu : u = x
    · subst u
      simpa [s] using Nat.le_of_lt (Nat.lt_of_not_le hx)
    · simp [s, hu]
  have hs : Model D s := by
    apply (model_iff D s).mpr
    intro u i
    by_cases hu : u = x
    · subst u
      obtain ⟨y, hy, hl⟩ := h i
      exact ⟨y, hy, Nat.lt_of_le_of_lt (le y) (by simpa [s] using hl)⟩
    · obtain ⟨y, hy, hl⟩ := (model_iff D r).mp hr.1 u i
      exact ⟨y, hy, Nat.lt_of_le_of_lt (le y) (by simpa [s, hu] using hl)⟩
  simpa [s] using hr.2 s hs x

theorem least_before {r : X → Nat} (hr : Least D r) (k : Nat) (x : X) :
    before D k x ↔ r x < k := by
  refine ⟨?_, before_of_model D hr.1 k x⟩
  induction k generalizing x with
  | zero => exact fun h => False.elim h
  | succ k ih =>
    intro h
    apply Nat.lt_succ_iff.mpr
    apply no_delay D hr x k
    intro i
    obtain ⟨y, hy, he⟩ := h i
    exact ⟨y, hy, ih y he⟩


/-- A proper subset cannot be closed under all enabled requirements. -/
theorem escape (hv : Valid D) (P : X → Prop) (hp : ∃ x, ¬P x) :
    ∃ x, ¬P x ∧ ∀ i, ∃ y, D.win x i y ∧ P y := by
  apply Classical.byContradiction
  intro h
  let E := fun x i => ¬∃ y, D.win x i y ∧ P y
  have bad : ∀ x, ¬P x → ∃ i, E x i := by
    intro x hn
    apply Classical.byContradiction
    intro hh
    exact h ⟨x, hn, fun i => Classical.byContradiction (fun he => hh ⟨i, he⟩)⟩
  obtain ⟨u, hu⟩ := hp
  obtain ⟨y, hy, x, i, hi, ha⟩ := hv E ⟨u, bad u hu⟩
  have hw := (hy x i hi ha).2
  obtain ⟨j, hj⟩ := bad y (fun hpy => hi ⟨y, hw, hpy⟩)
  exact (hy y j hj (Or.inl rfl)).1 rfl

theorem before_mono (k : Nat) : ∀ x, before D k x → before D (k + 1) x := by
  induction k with
  | zero => exact fun _ h => False.elim h
  | succ k ih =>
    intro x h i
    obtain ⟨y, hy, he⟩ := h i
    exact ⟨y, hy, ih y he⟩

private theorem thin (xs : List X) (x : X) (hx : x ∈ xs) :
    ∃ ys : List X, ys.length + 1 = xs.length ∧ ∀ y, y ∈ xs → y ≠ x → y ∈ ys := by
  induction xs with
  | nil => cases hx
  | cons u us ih =>
    rcases List.mem_cons.mp hx with he | hm
    · subst u
      exact ⟨us, rfl, fun _ h hn => (List.mem_cons.mp h).resolve_left hn⟩
    · obtain ⟨ys, hl, hs⟩ := ih hm
      refine ⟨u :: ys, congrArg Nat.succ hl, ?_⟩
      intro y hy hn
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun h => hs y h hn))

theorem exhausted (hv : Valid D) (n : Nat) (k : Nat) (xs : List X)
    (hl : xs.length = n) (hc : ∀ x, ¬before D k x → x ∈ xs) :
    ∀ x, before D (k + n) x := by
  induction n generalizing xs k with
  | zero =>
    intro x
    apply Classical.byContradiction
    intro hn
    have hm := hc x hn
    cases xs with
    | nil => cases hm
    | cons _ _ => cases hl
  | succ n ih =>
    by_cases h : ∃ x, ¬before D k x
    · obtain ⟨x, hx, hs⟩ := escape D hv (before D k) h
      obtain ⟨ys, hy, hsub⟩ := thin xs x (hc x hx)
      have sub : ∀ y, ¬before D (k+1) y → y ∈ ys := by
        intro y he
        apply hsub y (hc y (fun hb => he (before_mono D k y hb)))
        intro hxy
        subst y
        exact he hs
      rw [Nat.add_succ, ← Nat.succ_add]
      exact ih (k+1) ys (Nat.succ.inj (hy.trans hl)) sub
    · intro x
      have hm : before D k x := Classical.byContradiction (fun hn => h ⟨x, hn⟩)
      have iter : ∀ j, before D (k+j) x := by
        intro j
        induction j with
        | zero => exact hm
        | succ j hi => exact before_mono D (k+j) x hi
      exact iter (n+1)

theorem compatible_of_exhausted (n : Nat) (h : ∀ x, before D n x) : Compatible D := by
  have sooner : ∀ x, ∃ m, before D (m+1) x :=
    fun x => ⟨n, before_mono D n x (h x)⟩
  let best := fun x => minimum (fun m => before D (m+1) x) (sooner x)
  let r := fun x => Classical.choose (best x)
  refine ⟨r, (model_iff D r).mpr ?_⟩
  intro x i
  have feasible : before D (r x + 1) x := (Classical.choose_spec (best x)).1
  obtain ⟨y, hy, he⟩ := feasible i
  refine ⟨y, hy, ?_⟩
  generalize r x = m at he ⊢
  cases m with
  | zero => exact False.elim he
  | succ j => exact Nat.lt_succ_iff.mpr ((Classical.choose_spec (best y)).2 j he)

theorem finite_iff (xs : List X) (hc : ∀ x, x ∈ xs) :
    Valid D ↔ Compatible D := by
  refine ⟨fun hv => compatible_of_exhausted D (0+xs.length) ?_, valid_of_compatible D⟩
  exact exhausted D hv xs.length 0 xs rfl (fun x _ => hc x)


/-- Circuit gates: AND is a family of singleton slots, OR is a single slot.
No slots represents true. An empty slot represents false. -/
structure Evaluation (level : X → Nat) (value : X → Prop) : Prop where
  down : ∀ x i y, D.win x i y → level y < level x
  law : ∀ x, value x ↔ ∀ i, ∃ y, D.win x i y ∧ value y

/-- Give each empty slot a single witness z. This construction uses no value
or level information. -/
def guard (z : X) : Net X where
  slot := D.slot
  win x i y := D.win x i y ∨ (y = z ∧ ¬ ∃ u, D.win x i u)

variable {level : X → Nat} {value : X → Prop}

/-- True gates retain small ranks, false ones can be scheduled after z. -/
noncomputable def schedule (level : X → Nat) (value : X → Prop) (z x : X) : Nat :=
  @ite Nat (value x) (Classical.propDecidable _) (level x) (level z + 1 + level x)

theorem schedule_model (ev : Evaluation D level value) {z : X} (hz : value z) :
    Model (guard D z) (schedule level value z) := by
  let r := schedule level value z
  have low : ∀ x, value x → r x = level x := by
    intro x h
    simp [r, schedule, h]
  have high : ∀ x, ¬value x → r x = level z + 1 + level x := by
    intro x h
    simp [r, schedule, h]
  apply (model_iff (guard D z) r).mpr
  intro x i
  by_cases hx : value x
  · obtain ⟨y, hy, hv⟩ := (ev.law x).mp hx i
    refine ⟨y, Or.inl hy, ?_⟩
    rw [low x hx, low y hv]
    exact ev.down x i y hy
  · rw [high x hx]
    by_cases hw : ∃ y, D.win x i y
    · obtain ⟨y, hy⟩ := hw
      refine ⟨y, Or.inl hy, ?_⟩
      have hl := ev.down x i y hy
      by_cases hv : value y
      · rw [low y hv]
        exact Nat.lt_of_lt_of_le hl (Nat.le_add_left _ _)
      · rw [high y hv]
        exact Nat.add_lt_add_left hl _
    · refine ⟨z, Or.inr ⟨rfl, hw⟩, ?_⟩
      rw [low z hz]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

/-- The designated output can feed all the false inputs iff its original
value was true. This also applies when the output itself is an input. -/
theorem feedback_valid (ev : Evaluation D level value) (z : X) :
    Valid (guard D z) ↔ value z := by
  constructor
  · intro hv
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, h⟩ := escape (guard D z) hv value ⟨z, hn⟩
    apply hx
    apply (ev.law x).mpr
    intro i
    obtain ⟨y, hy, hval⟩ := h i
    rcases hy with hw | ⟨rfl, _⟩
    · exact ⟨y, hw, hval⟩
    · exact False.elim (hn hval)
  · intro hz
    exact valid_of_compatible _ ⟨_, schedule_model D ev hz⟩

theorem feedback_compatible (ev : Evaluation D level value) (z : X) :
    Compatible (guard D z) ↔ value z :=
  ⟨fun hc => (feedback_valid D ev z).mp (valid_of_compatible _ hc),
   fun hz => ⟨_, schedule_model D ev hz⟩⟩

/-- No false gate can be at or before the guard in any model. -/
theorem before_guard_true (ev : Evaluation D level value) {r : X → Nat} {z : X}
    (hr : Model (guard D z) r) (x : X) (hx : r x ≤ r z) : value x := by
  have aux : ∀ n y, r y = n → n ≤ r z → value y := by
    intro n
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      intro y he hl
      apply (ev.law y).mpr
      intro i
      obtain ⟨u, hu, hlt⟩ := (model_iff _ r).mp hr y i
      rw [he] at hlt
      rcases hu with hw | ⟨huz, _⟩
      · exact ⟨u, hw, ih (r u) hlt u rfl (Nat.le_trans (Nat.le_of_lt hlt) hl)⟩
      · rw [huz] at hlt
        exact False.elim (Nat.not_le_of_lt hlt hl)
  exact aux (r x) x rfl hx

/-- The end of an independent chain with n links has rank at least n. -/
inductive Delay : X → Nat → Prop
  | start (x : X) : Delay x 0
  | step {x y : X} {n : Nat} (i : D.slot x)
      (only : ∀ u, D.win x i u → u = y) (prev : Delay y n) : Delay x (n+1)

theorem delay_bound {r : X → Nat} (hr : Model D r) {z : X} {n : Nat}
    (h : Delay D z n) : n ≤ r z := by
  induction h with
  | start => exact Nat.zero_le _
  | @step x y n i one _ ih =>
    obtain ⟨u, hu, hl⟩ := (model_iff _ r).mp hr x i
    rw [one u hu] at hl
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hl)

/-- One positive atomic query. The conclusion selects o among o and z. -/
def test (o z : X) (r : X → Nat) : Prop :=
  Holds r (fun x => x = o ∨ x = z) (fun x => x = o)

theorem test_iff {o z : X} (hne : o ≠ z) (r : X → Nat) :
    test o z r ↔ r o < r z := by
  constructor
  · intro ht
    apply Nat.lt_of_not_le
    intro hl
    apply hne
    apply Eq.symm
    apply ht z (Or.inr rfl)
    rintro y (rfl | rfl)
    · exact hl
    · exact Nat.le_refl _
  · intro hl x hx hmin
    rcases hx with he | he
    · exact he
    · subst x
      exact False.elim (Nat.not_le_of_lt hl (hmin o (Or.inl rfl)))

/-- All constructed instances satisfy both promises. The equivalence holds
for every least model, whose existence is part of the statement. -/
theorem clock_query (ev : Evaluation D level value) {z o : X} (hz : value z)
    (hl : level o < level z) (hd : Delay (guard D z) z (level z)) :
    Valid (guard D z) ∧ Compatible (guard D z) ∧ (∃ r, Least (guard D z) r) ∧
      ∀ r, Least (guard D z) r → (test o z r ↔ value o) := by
  have hs := schedule_model D ev hz
  have hc : Compatible (guard D z) := ⟨_, hs⟩
  refine ⟨valid_of_compatible _ hc, hc, least_exists _ hc, ?_⟩
  intro r hr
  have ne : o ≠ z := fun he => Nat.ne_of_lt hl (congrArg level he)
  rw [test_iff ne]
  constructor
  · exact fun h => before_guard_true D ev hr.1 o (Nat.le_of_lt h)
  · intro ho
    have hle := hr.2 _ hs o
    have lo : r o ≤ level o := by simpa [schedule, ho] using hle
    exact Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le hl (delay_bound _ hr.1 hd))


/-- Arbitrary rule families, including empty antecedents. -/
structure Family (X J : Type) where
  ant : J → X → Prop
  con : J → X → Prop

variable {J : Type} (F : Family X J)

def split : Net X where
  slot x := {j : J // F.ant j x ∧ ¬F.con j x}
  win _ j y := F.ant j.val y ∧ F.con j.val y

def AllHold (r : X → Nat) : Prop := ∀ j, Holds r (F.ant j) (F.con j)

def AllSupported : Prop := ∀ j, ∃ x, F.ant j x

def AllValid : Prop :=
  ∀ E : J → Prop, (∃ j, E j) → ∃ y,
    (∀ j, E j → F.ant j y → F.con j y) ∧ ∃ j, E j ∧ F.ant j y

theorem split_model (r : X → Nat) : AllHold F r ↔ Model (split F) r := by
  rw [model_iff]
  constructor
  · intro h x i
    obtain ⟨_, ⟨y, hy, rfl⟩, hm⟩ :=
      minimum (fun n => ∃ y, F.ant i.val y ∧ r y = n) ⟨r x, x, i.property.1, rfl⟩
    have low : ∀ u, F.ant i.val u → r y ≤ r u := fun u hu => hm _ ⟨u, hu, rfl⟩
    refine ⟨y, ⟨hy, h i.val y hy low⟩, Nat.lt_of_not_le ?_⟩
    intro hl
    exact i.property.2 (h i.val x i.property.1 (fun u hu => Nat.le_trans hl (low u hu)))
  · intro h j x hx hmin
    apply Classical.byContradiction
    intro hn
    obtain ⟨y, hy, hl⟩ := h x ⟨j, hx, hn⟩
    exact Nat.not_le_of_lt hl (hmin y hy.1)

theorem valid_split (hv : AllValid F) : Valid (split F) := by
  rintro E ⟨x, i, hi⟩
  let U := fun j => ∃ u k, E u k ∧ k.val = j
  obtain ⟨y, hy, j, ⟨v, k, hk, rfl⟩, ha⟩ := hv U ⟨i.val, x, i, hi, rfl⟩
  refine ⟨y, ?_, v, k, hk, Or.inr ⟨ha, hy k.val ⟨v, k, hk, rfl⟩ ha⟩⟩
  intro u l he hl
  have ne : y ≠ u := by
    intro eq
    subst y
    exact l.property.2 (hy l.val ⟨u, l, he, rfl⟩ l.property.1)
  exact ⟨ne, hl.resolve_left ne⟩

theorem original_valid_iff (xs : List X) (cover : ∀ x, x ∈ xs) :
    AllValid F ↔ AllSupported F ∧ ∃ r, AllHold F r := by
  constructor
  · intro hv
    have hs : AllSupported F := by
      intro j
      obtain ⟨y, _, k, he, ha⟩ := hv (fun k => k = j) ⟨j, rfl⟩
      subst k
      exact ⟨y, ha⟩
    obtain ⟨r, hr⟩ := (finite_iff (split F) xs cover).mp (valid_split F hv)
    exact ⟨hs, r, (split_model F r).mpr hr⟩
  · rintro ⟨hs, r, hr⟩ E ⟨j, hj⟩
    obtain ⟨x, hx⟩ := hs j
    obtain ⟨_, ⟨y, i, hi, ha, rfl⟩, hm⟩ :=
      minimum (fun n => ∃ y i, E i ∧ F.ant i y ∧ r y = n) ⟨r x, x, j, hj, hx, rfl⟩
    refine ⟨y, ?_, i, hi, ha⟩
    intro k hk hky
    exact hr k y hky (fun z hz => hm _ ⟨z, k, hk, hz, rfl⟩)


/-- A single good antecedent object must precede all the other antecedent objects. -/
theorem unique_good (r : X → Nat) (A : X → Prop) {w : X} (ha : A w) :
    Holds r A (fun x => x = w) ↔ ∀ y, A y → y ≠ w → r w < r y := by
  constructor
  · intro h y hy hn
    obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ :=
      minimum (fun n => ∃ x, A x ∧ r x = n) ⟨r w, w, ha, rfl⟩
    have he := h x hx (fun u hu => hm _ ⟨u, hu, rfl⟩)
    subst x
    apply Nat.lt_of_not_le
    intro hl
    exact hn (h y hy (fun u hu => Nat.le_trans hl (hm _ ⟨u, hu, rfl⟩)))
  · intro h x hx hl
    apply Classical.byContradiction
    intro hn
    exact Nat.not_le_of_lt (h x hx hn) (hl w ha)



theorem blocking_slot {r : X → Nat} (hr : Least D r) (x : X) (n : Nat)
    (hn : n < r x) : ∃ i, ∀ y, D.win x i y → n ≤ r y := by
  apply Classical.byContradiction
  intro h
  apply Nat.not_le_of_lt hn
  apply no_delay D hr x n
  intro i
  apply Classical.byContradiction
  intro hi
  exact h ⟨i, fun y hy => Nat.le_of_not_lt (fun hl => hi ⟨y, hy, hl⟩)⟩

theorem no_gaps {r : X → Nat} (hr : Least D r) {x : X} {n : Nat}
    (hx : r x = n + 1) : ∃ y, r y = n := by
  obtain ⟨i, hi⟩ := blocking_slot D hr x n (by rw [hx]; exact Nat.lt_succ_self _)
  obtain ⟨y, hy, hl⟩ := (model_iff D r).mp hr.1 x i
  rw [hx] at hl
  exact ⟨y, Nat.le_antisymm (Nat.le_of_lt_succ hl) (hi y hy)⟩

def Normal (r : X → Nat) : Prop :=
  (∃ x, r x = 0) ∧ ∀ x n, r x = n + 1 → ∃ y, r y = n

theorem least_normal (u : X) {r : X → Nat} (hr : Least D r) : Normal r := by
  refine ⟨?_, fun _ _ h => no_gaps D hr h⟩
  obtain ⟨n, ⟨x, hx⟩, hm⟩ := minimum (fun n => ∃ x, r x = n) ⟨r u, u, rfl⟩
  cases n with
  | zero => exact ⟨x, hx⟩
  | succ n =>
    obtain ⟨y, hy⟩ := no_gaps D hr hx
    exact False.elim (Nat.not_succ_le_self _ (hm _ ⟨y, hy⟩))

theorem version_iff (u : X) (xs : List X) (cover : ∀ x, x ∈ xs) :
    AllValid F ↔ AllSupported F ∧ ∃ r, Normal r ∧ AllHold F r := by
  rw [original_valid_iff F xs cover]
  constructor
  · rintro ⟨ha, r, hr⟩
    obtain ⟨s, hs⟩ := least_exists (split F) ⟨r, (split_model F r).mp hr⟩
    exact ⟨ha, s, least_normal _ u hs, (split_model F s).mpr hs.1⟩
  · rintro ⟨ha, r, _, hr⟩
    exact ⟨ha, r, hr⟩

def Unbranched : Prop := ∀ x i y u, D.win x i y → D.win x i u → y = u

theorem path_iff (hu : Unbranched D) {r : X → Nat} (hr : Least D r) (x : X) (n : Nat) :
    Delay D x n ↔ n ≤ r x := by
  refine ⟨delay_bound D hr.1, ?_⟩
  induction n generalizing x with
  | zero => exact fun _ => Delay.start _
  | succ n ih =>
    intro hn
    obtain ⟨i, hi⟩ := blocking_slot D hr x n hn
    obtain ⟨y, hy, _⟩ := (model_iff D r).mp hr.1 x i
    exact Delay.step i (fun u h => hu x i u y h hy) (ih y (hi y hy))

namespace OV

variable {Y K : Type}

inductive Node (X : Type) where
  | src | ref | agg | row (i : X)

inductive Clause (X Y : Type) where
  | vec (j : Y) | link (i : X) | tick

open Node

/-- Positive attributes represent zeroes of the first vector. -/
def orthogonal (A : X → K → Prop) (B : Y → K → Prop) (i : X) (j : Y) : Prop :=
  ∀ k, B j k → ¬A i k

theorem mask_iff (A : X → K → Prop) (B : Y → K → Prop) (i : X) (j : Y) :
    orthogonal A B i j ↔ ¬∃ k, A i k ∧ B j k := by
  constructor
  · rintro h ⟨k, ha, hb⟩
    exact h k hb ha
  · exact fun h k hb ha => h ⟨k, ha, hb⟩

/-- For the addressing conjunction, each bit has two separate positive columns. -/
theorem address_iff (code : X → K → Bool)
    (inj : ∀ i u, code i = code u → i = u) (i u : X) :
    (∀ k, code i k = code u k) ↔ i = u :=
  ⟨fun h => inj i u (funext h), fun he => he ▸ fun _ => rfl⟩

variable (E : X → Y → Prop)

def table (a : Node X) : Family (Node X) (Clause X Y) where
  ant c x := match c with
    | .vec j => x = a ∨ ∃ i, x = row i ∧ E i j
    | .link i => x = row i ∨ x = agg
    | .tick => x = src ∨ x = ref
  con c x := match c with
    | .vec _ => x = a
    | .link _ => ∃ i, x = row i
    | .tick => x = src

theorem supported (a : Node X) : AllSupported (table E a) := by
  intro c
  cases c with
  | vec j => exact ⟨a, Or.inl rfl⟩
  | link i => exact ⟨row i, Or.inl rfl⟩
  | tick => exact ⟨src, Or.inl rfl⟩

theorem table_iff {a : Node X} (ha : ∀ i, row i ≠ a) (r : Node X → Nat) :
    AllHold (table E a) r ↔
      (∀ i j, E i j → r a < r (row i)) ∧ (∀ i, r (row i) < r agg) ∧ r src < r ref := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j he
      exact (unique_good r ((table E a).ant (.vec j)) (w := a) (Or.inl rfl)).mp
        (h (.vec j)) (row i) (Or.inr ⟨i, rfl, he⟩) (ha i)
    · intro i
      apply Nat.lt_of_not_le
      intro hl
      have hb := h (.link i) agg (Or.inr rfl)
        (fun _ hu => Or.elim hu (fun e => e.symm ▸ hl) (fun e => e.symm ▸ Nat.le_refl _))
      obtain ⟨_, he⟩ := hb
      cases he
    · exact (test_iff (o := src) (z := ref) (by intro he; cases he) r).mp (h .tick)
  · rintro ⟨hv, hl, ht⟩ c
    cases c with
    | vec j =>
      apply (unique_good r ((table E a).ant (.vec j)) (w := a) (Or.inl rfl)).mpr
      intro x hx hn
      obtain ⟨i, he, hi⟩ := Or.resolve_left hx hn
      subst x
      exact hv i j hi
    | link i =>
      intro x hx hm
      rcases hx with hi | hg
      · exact ⟨i, hi⟩
      · subst x
        exact False.elim (Nat.not_le_of_lt (hl i) (hm (row i) (Or.inl rfl)))
    | tick => exact (test_iff (o := src) (z := ref) (by intro he; cases he) r).mpr ht

theorem cycle_iff :
    (∃ r, AllHold (table E agg) r) ↔ ¬∃ i j, E i j := by
  constructor
  · rintro ⟨r, hr⟩ ⟨i, j, he⟩
    obtain ⟨hv, hl, _⟩ := (table_iff E (a := agg) (by intro i h; cases h) r).mp hr
    exact Nat.not_le_of_lt (hv i j he) (Nat.le_of_lt (hl i))
  · intro hn
    let r : Node X → Nat := fun x => match x with
      | row _ | src => 0
      | ref | agg => 1
    refine ⟨r, (table_iff E (a := agg) (by intro i h; cases h) r).mpr ?_⟩
    exact ⟨fun i j hij => False.elim (hn ⟨i, j, hij⟩),
      fun _ => Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩

noncomputable def ranks : Node X → Nat
  | src => 0
  | ref => 1
  | row i => @ite Nat (∃ j, E i j) (Classical.propDecidable _) 1 0
  | agg => @ite Nat (∃ i j, E i j) (Classical.propDecidable _) 2 1

theorem ranks_model : AllHold (table E src) (ranks E) := by
  apply (table_iff E (a := src) (by intro i h; cases h) _).mpr
  refine ⟨?_, ?_, Nat.zero_lt_succ 0⟩
  · intro i j he
    have hw : ∃ j, E i j := ⟨j, he⟩
    simp [ranks, hw]
  · intro i
    by_cases he : ∃ j, E i j
    · have hw : ∃ i j, E i j := ⟨i, he⟩
      simp [ranks, he, hw]
    · by_cases hw : ∃ i j, E i j <;> simp [ranks, he, hw]

theorem ranks_least (u : X) : Least (split (table E src)) (ranks E) := by
  refine ⟨(split_model _ _).mp (ranks_model E), ?_⟩
  intro s hs x
  obtain ⟨hv, hl, ht⟩ := (table_iff E (a := src) (by intro i h; cases h) s).mp
    ((split_model _ _).mpr hs)
  cases x with
  | src => exact Nat.zero_le _
  | ref => exact Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  | row i =>
    by_cases he : ∃ j, E i j
    · simp only [ranks, if_pos he]
      obtain ⟨j, hj⟩ := he
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hv i j hj)
    · simp [ranks, he]
  | agg =>
    by_cases he : ∃ i j, E i j
    · simp only [ranks, if_pos he]
      obtain ⟨i, j, hij⟩ := he
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (hv i j hij)) (hl i))
    · simp only [ranks, if_neg he]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hl u)

theorem query_iff (u : X) (r : Node X → Nat) (hr : Least (split (table E src)) r) :
    test ref agg r ↔ ∃ i j, E i j := by
  have hs := ranks_least E u
  have he : r = ranks E := funext (fun x => Nat.le_antisymm
    (hr.2 _ hs.1 x) (hs.2 _ hr.1 x))
  subst r
  rw [test_iff (by intro h; cases h)]
  by_cases h : ∃ i j, E i j <;> simp [ranks, h]

end OV


namespace Subsets

def sub (A B : X → Prop) : Prop := ∀ x, A x → B x

def up (P : (X → Prop) → Prop) (S : X → Prop) : Prop := ∃ T, sub T S ∧ P T

def down (P : (X → Prop) → Prop) (S : X → Prop) : Prop := ∃ T, sub S T ∧ P T

theorem up_step (P : (X → Prop) → Prop) (S : X → Prop) :
    up P S ↔ P S ∨ ∃ a, S a ∧ up P (fun x => S x ∧ x ≠ a) := by
  constructor
  · rintro ⟨T, hs, ht⟩
    by_cases h : ∃ a, S a ∧ ¬T a
    · obtain ⟨a, ha, hn⟩ := h
      exact Or.inr ⟨a, ha, T, fun x hx => ⟨hs x hx, fun he => hn (he ▸ hx)⟩, ht⟩
    · have he : T = S := funext (fun x => propext ⟨hs x, fun hx =>
        Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)⟩)
      exact Or.inl (he ▸ ht)
  · rintro (h | ⟨a, _, T, hs, ht⟩)
    · exact ⟨S, fun _ h => h, h⟩
    · exact ⟨T, fun x hx => (hs x hx).1, ht⟩

theorem down_step (P : (X → Prop) → Prop) (S : X → Prop) :
    down P S ↔ P S ∨ ∃ a, ¬S a ∧ down P (fun x => S x ∨ x = a) := by
  constructor
  · rintro ⟨T, hs, ht⟩
    by_cases h : ∃ a, T a ∧ ¬S a
    · obtain ⟨a, ha, hn⟩ := h
      exact Or.inr ⟨a, hn, T, fun x hx => Or.elim hx (hs x) (fun he => he.symm ▸ ha), ht⟩
    · have he : S = T := funext (fun x => propext ⟨hs x, fun hx =>
        Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)⟩)
      exact Or.inl (he.symm ▸ ht)
  · rintro (h | ⟨a, _, T, hs, ht⟩)
    · exact ⟨S, fun _ h => h, h⟩
    · exact ⟨T, fun x hx => hs x (Or.inl hx), ht⟩

end Subsets

end Foundations.ContextRank
