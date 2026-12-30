set_option autoImplicit false
namespace Foundations.Ramsey

/- A bounded search returns the first index, not just a proposition. -/
def firstHit (s : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match firstHit s n with
    | some i => some i
    | none => if s n then some n else none

theorem firstHit_spec (s : Nat → Bool) (n : Nat) :
    match firstHit s n with
    | none => ∀ i, i < n → s i = false
    | some j => j < n ∧ s j = true ∧ ∀ i, i < j → s i = false := by
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [firstHit]
    cases he : firstHit s n with
    | some j =>
      rw [he] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | none =>
      rw [he] at ih
      cases hn : s n with
      | true => exact ⟨Nat.lt_succ_self _, hn, ih⟩
      | false =>
        intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
        · exact hn
        · exact ih i h

theorem prefixCases (s : Nat → Bool) (n : Nat) :
    (∀ i, i < n → s i = false) ∨ ∃ i, i < n ∧ s i = true := by
  have h := firstHit_spec s n
  cases he : firstHit s n with
  | none => rw [he] at h; exact .inl h
  | some j => rw [he] at h; exact .inr ⟨j, h.1, h.2.1⟩

def Markov : Prop := ∀ s : Nat → Bool, ¬ (∀ n, s n = false) → ∃ n, s n = true
def LPO : Prop := ∀ s : Nat → Bool, (∀ n, s n = false) ∨ ∃ n, s n = true

def WLPO : Prop := ∀ s : Nat → Bool, (∀ n, s n = false) ∨ ¬ (∀ n, s n = false)

theorem lpo_iff_wlpo_markov : LPO ↔ WLPO ∧ Markov := by
  constructor
  · intro h
    constructor
    · intro s
      rcases h s with all | ⟨i, yes⟩
      · exact .inl all
      · exact .inr (fun no => Bool.false_ne_true ((no i).symm.trans yes))
    · intro s notAll
      exact (h s).resolve_left notAll
  · rintro ⟨w,m⟩ s
    exact (w s).imp id (m s)

/- Pair colourings are read only at i < j. Once a true edge is seen,
   every edge beginning at or after its right endpoint must be true. -/
abbrev Colouring := Nat → Nat → Bool

def Persists (c : Colouring) : Prop :=
  ∀ i j k l, i < j → j ≤ k → k < l → c i j = true → c k l = true

def Homogeneous (c : Colouring) (b : Bool) : Prop :=
  ∃ H : Nat → Prop, (∀ n, ∃ m, n ≤ m ∧ H m) ∧
    ∀ i j, i < j → H i → H j → c i j = b

def PersistentRamsey : Prop :=
  ∀ c : Colouring, Persists c → ∃ b, Homogeneous c b

def HomogeneousTail (c : Colouring) (b : Bool) (n : Nat) : Prop :=
  ∀ i j, n ≤ i → i < j → c i j = b

theorem tail_to_homogeneous {c : Colouring} {b : Bool} {n : Nat}
    (h : HomogeneousTail c b n) : Homogeneous c b :=
  ⟨fun i => n ≤ i, fun a => ⟨a + n, Nat.le_add_right _ _, Nat.le_add_left _ _⟩,
    fun i j lt hi _ => h i j hi lt⟩

theorem persistentTail (lpo : LPO) (c : Colouring) (hc : Persists c) :
    ∃ b n, HomogeneousTail c b n := by
  rcases lpo (fun i => c i (i+1)) with none | ⟨k, yes⟩
  · refine ⟨false, 0, ?_⟩
    intro i j _ hij
    cases e : c i j with
    | false => rfl
    | true =>
      have late := hc i j j (j+1) hij (Nat.le_refl _) (Nat.lt_succ_self _) e
      exact False.elim (Bool.false_ne_true ((none j).symm.trans late))
  · exact ⟨true, k+1, fun i j hi hij => hc k (k+1) i j (Nat.lt_succ_self _) hi hij yes⟩

/- The colour records whether any test before j succeeded. -/
def seen (s : Nat → Bool) : Colouring := fun _ j => (firstHit s j).isSome

theorem seen_iff (s : Nat → Bool) (i j : Nat) :
    seen s i j = true ↔ ∃ m, m < j ∧ s m = true := by
  have h := firstHit_spec s j
  unfold seen
  cases e : firstHit s j with
  | none =>
    rw [e] at h
    constructor
    · intro no
      exact False.elim (Bool.false_ne_true no)
    · rintro ⟨m, lt, yes⟩
      exact False.elim (Bool.false_ne_true ((h m lt).symm.trans yes))
  | some m =>
    rw [e] at h
    exact ⟨fun _ => ⟨m, h.1, h.2.1⟩, fun _ => rfl⟩

theorem seenPersists (s : Nat → Bool) : Persists (seen s) := by
  intro i j k l _ hjk hkl yes
  obtain ⟨m, hm, hit⟩ := (seen_iff s i j).mp yes
  exact (seen_iff s k l).mpr ⟨m, Nat.lt_trans (Nat.lt_of_lt_of_le hm hjk) hkl, hit⟩

theorem readHomogeneous (s : Nat → Bool) (b : Bool) (h : Homogeneous (seen s) b) :
    (b = false ∧ ∀ n, s n = false) ∨ (b = true ∧ ∃ n, s n = true) := by
  obtain ⟨H, cofinal, mono⟩ := h
  cases b with
  | false =>
    refine Or.inl ⟨rfl, ?_⟩
    intro n
    obtain ⟨i, hni, hi⟩ := cofinal n
    obtain ⟨j, hij, hj⟩ := cofinal (i+1)
    cases e : s n with
    | false => rfl
    | true =>
      have yes := (seen_iff s i j).mpr ⟨n, Nat.lt_of_le_of_lt hni hij, e⟩
      exact False.elim (Bool.false_ne_true ((mono i j hij hi hj).symm.trans yes))
  | true =>
    obtain ⟨i, _, hi⟩ := cofinal 0
    obtain ⟨j, hij, hj⟩ := cofinal (i+1)
    obtain ⟨m, _, hm⟩ := (seen_iff s i j).mp (mono i j hij hi hj)
    exact Or.inr ⟨rfl, m, hm⟩

theorem persistentRamsey_iff_lpo : PersistentRamsey ↔ LPO := by
  constructor
  · intro ramsey s
    obtain ⟨b, h⟩ := ramsey (seen s) (seenPersists s)
    exact (readHomogeneous s b h).imp And.right And.right
  · intro lpo c hc
    obtain ⟨b, _, tail⟩ := persistentTail lpo c hc
    exact ⟨b, tail_to_homogeneous tail⟩

/- Even a varying prefix length cannot suffice at the all-zero stream. -/
theorem noFiniteSelector (f : (Nat → Bool) → Bool)
    (correct : ∀ s, Homogeneous (seen s) (f s)) (n : Nat) :
    ∃ s, (∀ i, i < n → s i = false) ∧ f s ≠ f (fun _ => false) := by
  let s : Nat → Bool := fun i => decide (i = n)
  refine ⟨s, fun i hi => decide_eq_false (Nat.ne_of_lt hi), ?_⟩
  have hit : s n = true := decide_eq_true rfl
  intro eq
  rcases readHomogeneous s _ (correct s) with ⟨_, none⟩ | ⟨yes, _⟩
  · exact Bool.false_ne_true ((none n).symm.trans hit)
  rcases readHomogeneous (fun _ => false) _ (correct _) with ⟨no, _⟩ | ⟨_, _, bad⟩
  · exact Bool.false_ne_true (no.symm.trans (eq.symm.trans yes))
  · exact Bool.false_ne_true bad


/- Finite analogue. Block c b n k means k+1 increasing points below n,
   with every forward pair coloured b. The off-diagonal thresholds are a+1
   for false and b+1 for true. -/
def IncreasingTo (x : Nat → Nat) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ k → x i < x j

def Block (c : Colouring) (colour : Bool) (n k : Nat) : Prop :=
  ∃ x : Nat → Nat, IncreasingTo x k ∧ x k < n ∧
    ∀ i j, i < j → j ≤ k → c (x i) (x j) = colour

def Forces (a b n : Nat) : Prop :=
  ∀ c : Colouring, Persists c → Block c false n a ∨ Block c true n b

theorem finiteUpper (a b n : Nat) (large : a+b < n) : Forces a b n := by
  intro c hc
  let row : Nat → Bool := fun j => seen (fun i => c i j) 0 j
  rcases prefixCases row (a+1) with none | ⟨j, hj, yes⟩
  · refine Or.inl ⟨id, fun _ _ h _ => h, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) large, ?_⟩
    intro i j hij hja
    change c i j = false
    cases e : c i j with
    | false => rfl
    | true =>
      have ok : row j = true := (seen_iff _ 0 j).mpr ⟨i,hij,e⟩
      exact False.elim (Bool.false_ne_true ((none j (Nat.lt_succ_of_le hja)).symm.trans ok))
  · obtain ⟨i,hij,hit⟩ := (seen_iff (fun i => c i j) 0 j).mp yes
    refine Or.inr ⟨fun k => a+k, fun _ _ h _ => Nat.add_lt_add_left h a, large, ?_⟩
    intro k l hkl _
    exact hc i j (a+k) (a+l) hij
      (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_add_right _ _))
      (Nat.add_lt_add_left hkl a) hit

/- Keep the arithmetic proof independent of propositional extensionality. -/
theorem addDiff {i j : Nat} (h : i ≤ j) : i + (j-i) = j := by
  induction i generalizing j with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

theorem succDiff {i j : Nat} (h : i ≤ j) : j.succ - i = (j-i).succ := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

theorem gap {x : Nat → Nat} {k : Nat} (hx : IncreasingTo x k)
    {i j : Nat} (hij : i ≤ j) (hjk : j ≤ k) : x i + (j-i) ≤ x j := by
  induction j with
  | zero => have hi : i = 0 := Nat.eq_zero_of_le_zero hij; subst i; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · rw [Nat.sub_self, Nat.add_zero]
      exact Nat.le_refl _
    · have hstep := hx j (j+1) (Nat.lt_succ_self _) hjk
      have hprev := ih (Nat.le_of_lt_succ h) (Nat.le_of_succ_le hjk)
      rw [succDiff (Nat.le_of_lt_succ h), Nat.add_succ]
      exact Nat.le_trans (Nat.succ_le_succ hprev) hstep

/- Extremal colouring. Pairs inside the left interval are false, inside
   the right interval true. Each crossing row has a false entry and each
   crossing column a true entry as soon as both sides have at least two points. -/
def split (a : Nat) : Colouring := fun i j =>
  decide (a ≤ i ∨ (a ≤ j ∧ ((i = 0 ∧ j = a) ∨ (i ≠ 0 ∧ j ≠ a))))

theorem splitPersists (a : Nat) : Persists (split a) := by
  intro i j k l hij hjk _ h
  apply decide_eq_true
  have e := of_decide_eq_true h
  exact Or.inl (Nat.le_trans (e.elim (fun p => Nat.le_trans p (Nat.le_of_lt hij)) And.left) hjk)

theorem noLeftBlock (a n : Nat) (ha : 2 ≤ a) : ¬ Block (split a) false n a := by
  rintro ⟨x,hx,_,mono⟩
  have pos : 1 ≤ a := Nat.le_of_succ_le ha
  have first := of_decide_eq_false (mono 0 a pos (Nat.le_refl _))
  have second := of_decide_eq_false (mono 1 a ha (Nat.le_refl _))
  have top := of_decide_eq_false (mono (a-1) a (Nat.sub_lt pos Nat.zero_lt_one) (Nat.le_refl _))
  have upper : x (a-1) < a := Nat.lt_of_not_le (fun he => top (.inl he))
  have g₁ : x 0 + (a-1) ≤ x (a-1) := gap hx (j := a-1) (Nat.zero_le _) (Nat.sub_le a 1)
  have limit : x 0 + (a-1) < 1 + (a-1) := by
    rw [addDiff pos]
    exact Nat.lt_of_le_of_lt g₁ upper
  have hzero : x 0 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right limit))
  have g₂ : x 0 + a ≤ x a := gap hx (Nat.zero_le _) (Nat.le_refl _)
  have endpt : a ≤ x a := Nat.le_trans (Nat.le_add_left _ _) g₂
  have h01 := hx 0 1 Nat.zero_lt_one pos
  by_cases e : x a = a
  · exact first (.inr ⟨endpt, .inl ⟨hzero, e⟩⟩)
  · exact second (.inr ⟨endpt, .inr ⟨(Nat.ne_of_lt (Nat.zero_lt_of_lt h01)).symm, e⟩⟩)

theorem noRightBlock (a b n : Nat) (hb : 2 ≤ b) (small : n ≤ a+b) :
    ¬ Block (split a) true n b := by
  rintro ⟨x,hx,bound,mono⟩
  have pos : 1 ≤ b := Nat.le_of_succ_le hb
  have first := of_decide_eq_true (mono 0 1 Nat.zero_lt_one pos)
  have second := of_decide_eq_true (mono 0 2 (Nat.zero_lt_succ _) hb)
  have g₀ : x 0 + b ≤ x b := gap hx (Nat.zero_le _) (Nat.le_refl _)
  have g₁ : x 1 + (b-1) ≤ x b := gap hx pos (Nat.le_refl _)
  have last := Nat.lt_of_lt_of_le bound small
  have h₀ : ¬ a ≤ x 0 :=
    Nat.not_le_of_gt (Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt g₀ last))
  have c₁ := first.resolve_left h₀
  have c₂ := second.resolve_left h₀
  have h12 := hx 1 2 Nat.one_lt_two hb
  rcases c₁.2 with ⟨hzero, _⟩ | ⟨_, hne⟩
  · rcases c₂.2 with ⟨_, he⟩ | ⟨hne, _⟩
    · exact Nat.not_lt_of_ge c₁.1 (he ▸ h12)
    · exact hne hzero
  · have strict : x 1 + (b-1) < a+1 + (b-1) := by
      rw [Nat.add_assoc, addDiff pos]
      exact Nat.lt_of_le_of_lt g₁ last
    exact hne (Nat.eq_of_le_of_lt_succ c₁.1 (Nat.lt_of_add_lt_add_right strict))

theorem sharpBound (a b n : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Forces a b n ↔ a+b < n := by
  constructor
  · intro force
    apply Nat.lt_of_not_le
    intro small
    exact (force _ (splitPersists a)).elim
      (noLeftBlock a n ha) (noRightBlock a b n hb small)
  · exact finiteUpper a b n

/- Boundary cases of the finite threshold. -/
theorem blockSize {c : Colouring} {t : Bool} {n k : Nat}
    (h : Block c t n k) : k < n := by
  obtain ⟨x, inc, bound, _⟩ := h
  have h₀ : x 0 + k ≤ x k := gap inc (Nat.zero_le _) (Nat.le_refl _)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h₀) bound

theorem singleton (c : Colouring) (t : Bool) {n : Nat} (h : 0 < n) :
    Block c t n 0 :=
  ⟨id, fun _ _ lt _ => lt, h,
   fun _ _ lt le => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))⟩

theorem constantPersists (t : Bool) : Persists (fun _ _ => t) :=
  fun _ _ _ _ _ _ _ e => e

theorem forcesNonempty {a b n : Nat} (h : Forces a b n) : 0 < n := by
  rcases h _ (constantPersists false) with left | right
  · exact Nat.zero_lt_of_lt (blockSize left)
  · exact Nat.zero_lt_of_lt (blockSize right)

theorem singletonLeft (b n : Nat) : Forces 0 b n ↔ 0 < n :=
  ⟨forcesNonempty, fun h c _ => .inl (singleton c false h)⟩

theorem singletonRight (a n : Nat) : Forces a 0 n ↔ 0 < n :=
  ⟨forcesNonempty, fun h c _ => .inr (singleton c true h)⟩

theorem pairIndices {i j : Nat} (lt : i < j) (le : j ≤ 1) : i = 0 ∧ j = 1 :=
  ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)),
   Nat.le_antisymm le (Nat.zero_lt_of_lt lt)⟩

theorem pairBlock (c : Colouring) {i j n : Nat} (lt : i < j) (bound : j < n) :
    Block c (c i j) n 1 := by
  refine ⟨fun k => if k = 0 then i else j, ?_, bound, ?_⟩
  · intro u v huv hv
    obtain ⟨rfl,rfl⟩ := pairIndices huv hv
    exact lt
  · intro u v huv hv
    obtain ⟨rfl,rfl⟩ := pairIndices huv hv
    rfl

theorem wholeOrPair (c : Colouring) (t : Bool) {k n : Nat} (bound : k < n) :
    Block c t n k ∨ Block c (!t) n 1 := by
  let row := fun j => seen (fun i => decide (c i j ≠ t)) 0 j
  rcases prefixCases row (k+1) with no | ⟨j,hj,yes⟩
  · refine Or.inl ⟨id, fun _ _ h _ => h, bound, ?_⟩
    intro i j hij hj
    change c i j = t
    by_cases eq : c i j = t
    · exact eq
    · have hit : row j = true := (seen_iff _ 0 j).mpr ⟨i,hij,decide_eq_true eq⟩
      exact False.elim (Bool.false_ne_true ((no j (Nat.lt_succ_of_le hj)).symm.trans hit))
  · obtain ⟨i,hij,hit⟩ := (seen_iff (fun i => decide (c i j ≠ t)) 0 j).mp yes
    have ne : c i j ≠ t := of_decide_eq_true hit
    have e : c i j = !t := by
      cases h : c i j <;> cases t <;> first | rfl | exact False.elim (ne h)
    have pair := pairBlock c hij (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) bound)
    rw [e] at pair
    exact .inr pair

theorem pairLeft (b n : Nat) : Forces 1 b n ↔ b < n := by
  constructor
  · intro h
    rcases h _ (constantPersists true) with ⟨_,_,_,mono⟩ | right
    · exact False.elim (Bool.false_ne_true (mono 0 1 Nat.zero_lt_one (Nat.le_refl _)).symm)
    · exact blockSize right
  · intro bound c _
    exact (wholeOrPair c true bound).symm

theorem pairRight (a n : Nat) : Forces a 1 n ↔ a < n := by
  constructor
  · intro h
    rcases h _ (constantPersists false) with left | ⟨_,_,_,mono⟩
    · exact blockSize left
    · exact False.elim (Bool.false_ne_true (mono 0 1 Nat.zero_lt_one (Nat.le_refl _)))
  · intro bound c _
    exact wholeOrPair c false bound


/- Indices a,b encode the two target sizes a+1,b+1. -/
def threshold : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | 1, b+1 => b+2
  | a+2, 1 => a+3
  | a+2, b+2 => (a+2)+(b+2)+1

theorem threshold_iff (a b n : Nat) : Forces a b n ↔ threshold a b ≤ n := by
  cases a with
  | zero =>
    cases b with
    | zero => exact singletonLeft _ n
    | succ b => cases b <;> exact singletonLeft _ n
  | succ a =>
    cases b with
    | zero => cases a <;> exact singletonRight _ n
    | succ b =>
      cases a with
      | zero => exact pairLeft _ n
      | succ a =>
        cases b with
        | zero => exact pairRight _ n
        | succ b =>
          exact sharpBound (a+2) (b+2) n
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

theorem persistentRamsey_iff_tail :
    PersistentRamsey ↔ ∀ c, Persists c → ∃ b n, HomogeneousTail c b n := by
  constructor
  · intro h
    exact persistentTail (persistentRamsey_iff_lpo.mp h)
  · intro h c hc
    obtain ⟨b, _, tail⟩ := h c hc
    exact ⟨b, tail_to_homogeneous tail⟩


end Foundations.Ramsey
