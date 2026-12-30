set_option autoImplicit false

namespace Foundations.Coins

variable {a d k n m q r : Nat}

/-- Finite sums with repetitions. The empty sum represents zero. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

def Valid (a d : Nat) (xs : List Nat) : Prop :=
  ∀ x, x ∈ xs → a ≤ x ∧ x ≤ a + d

def LengthRep (a d k n : Nat) : Prop :=
  ∃ xs : List Nat, Valid a d xs ∧ xs.length = k ∧ total xs = n

def Rep (a d n : Nat) : Prop := ∃ k, LengthRep a d k n

/-- Distribute excess s over k entries, filling each up to a + d. -/
def pack (a d : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s => (a + min s d) :: pack a d k (s - d)

theorem packShape (a d k s : Nat) :
    Valid a d (pack a d k s) ∧ (pack a d k s).length = k := by
  induction k generalizing s with
  | zero => exact ⟨(fun _ h => by cases h), rfl⟩
  | succ k ih =>
    obtain ⟨hv, hl⟩ := ih (s - d)
    rw [pack, List.length_cons, hl]
    refine ⟨?_, rfl⟩
    intro x hx
    cases hx with
    | head => exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.min_le_right s d) a⟩
    | tail _ h => exact hv x h

theorem packTotal (a d k s : Nat) (room : s ≤ k * d) :
    total (pack a d k s) = k * a + s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_mul] at room
    rw [pack, total, Nat.zero_mul, Nat.eq_zero_of_le_zero room]
  | succ k ih =>
    rw [Nat.succ_mul] at room
    rw [pack, total, ih (s - d) (Nat.sub_le_iff_le_add.mpr room), Nat.succ_mul]
    rw [Nat.add_add_add_comm, Nat.add_comm a (k * a), Nat.min_def]
    by_cases h : s ≤ d
    · rw [if_pos h, Nat.sub_eq_zero_of_le h, Nat.add_zero]
    · rw [if_neg h, Nat.add_sub_of_le (Nat.le_of_not_le h)]

theorem bounds {xs : List Nat} (v : Valid a d xs) :
    xs.length * a ≤ total xs ∧ total xs ≤ xs.length * (a + d) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have head := v x (.head _)
    have tail := ih (fun y hy => v y (.tail _ hy))
    rw [List.length_cons, total, Nat.succ_mul, Nat.succ_mul]
    rw [Nat.add_comm x (total xs)]
    exact ⟨Nat.add_le_add tail.1 head.1, Nat.add_le_add tail.2 head.2⟩

theorem lengthRepIff : LengthRep a d k n ↔ k * a ≤ n ∧ n ≤ k * (a + d) := by
  constructor
  · rintro ⟨xs, v, rfl, rfl⟩
    exact bounds v
  · rintro ⟨lo, hi⟩
    rw [Nat.mul_add] at hi
    obtain ⟨v, len⟩ := packShape a d k (n - k * a)
    exact ⟨_, v, len, (packTotal a d k _ (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hi) : n - k * a ≤ k * d)).trans
      (Nat.add_sub_of_le lo)⟩

theorem zeroRep (a d : Nat) : Rep a d 0 :=
  ⟨0, ⟨[], (fun _ h => by cases h), rfl, rfl⟩⟩

theorem addRep (x : Rep a d n) (y : Rep a d m) : Rep a d (n + m) := by
  obtain ⟨i, hi⟩ := x
  obtain ⟨j, hj⟩ := y
  obtain ⟨i₁, i₂⟩ := lengthRepIff.mp hi
  obtain ⟨j₁, j₂⟩ := lengthRepIff.mp hj
  refine ⟨i+j, lengthRepIff.mpr ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  exact ⟨Nat.add_le_add i₁ j₁, Nat.add_le_add i₂ j₂⟩

/-- Every representable number admits a representation of maximum possible length. -/
theorem maxLength (ha : 0 < a) (p : Rep a d n) :
    LengthRep a d (n / a) n ∧ ∀ k, LengthRep a d k n → k ≤ n / a := by
  have bound (k : Nat) (h : LengthRep a d k n) : k ≤ n / a :=
    (Nat.le_div_iff_mul_le ha).mpr (lengthRepIff.mp h).1
  obtain ⟨k, h⟩ := p
  exact ⟨lengthRepIff.mpr ⟨Nat.div_mul_le_self n a,
    Nat.le_trans (lengthRepIff.mp h).2 (Nat.mul_le_mul_right (a+d) (bound k h))⟩, bound⟩

theorem division (n a : Nat) : n / a * a + n % a = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem repIff (ha : 0 < a) : Rep a d n ↔ n % a ≤ n / a * d := by
  have div := division n a
  constructor
  · intro p
    have h := (lengthRepIff.mp (maxLength ha p).1).2
    rw [Nat.mul_add] at h
    exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_eq div) h)
  · intro h
    refine ⟨n / a, lengthRepIff.mpr ⟨Nat.div_mul_le_self _ _, ?_⟩⟩
    rw [Nat.mul_add]
    exact Nat.le_trans (Nat.le_of_eq div.symm) (Nat.add_le_add_left h _)

/-- On positive a this returns a longest representation, or none if there is none. -/
def decompose (a d n : Nat) : Option (List Nat) :=
  if n % a ≤ n / a * d then some (pack a d (n / a) (n % a)) else none

theorem decomposeSome (ha : 0 < a) {xs : List Nat} (h : decompose a d n = some xs) :
    Valid a d xs ∧ total xs = n ∧ xs.length = n / a ∧
      ∀ k, LengthRep a d k n → k ≤ xs.length := by
  unfold decompose at h
  by_cases room : n % a ≤ n / a * d
  · rw [if_pos room] at h
    cases h
    obtain ⟨v, len⟩ := packShape a d (n / a) (n % a)
    refine ⟨v, (packTotal a d _ _ room).trans (division n a), len, ?_⟩
    rw [len]
    exact (maxLength ha ((repIff ha).mpr room)).2
  · rw [if_neg room] at h
    cases h

theorem decomposeNone (ha : 0 < a) : decompose a d n = none ↔ ¬ Rep a d n := by
  rw [repIff ha]
  unfold decompose
  by_cases h : n % a ≤ n / a * d
  · rw [if_pos h]
    exact ⟨(fun bad => by cases bad), fun no => False.elim (no h)⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem block (hr : r < a) : Rep a d (q * a + r) ↔ r ≤ q * d := by
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  rw [repIff ha, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem gapBlock (hr : r < a) : ¬ Rep a d (q * a + r) ↔ q * d < r :=
  (not_congr (block hr)).trans Nat.not_le

/-- For positive d, ceil(r/d), including r=0. -/
def ceilQuot (r d : Nat) := if r = 0 then 0 else (r - 1) / d + 1

theorem ceilIff (hd : 0 < d) : ceilQuot r d ≤ q ↔ r ≤ q * d := by
  unfold ceilQuot
  by_cases hz : r = 0
  · rw [if_pos hz, hz]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · rw [if_neg hz]
    change (r - 1) / d < q ↔ _
    rw [Nat.div_lt_iff_lt_mul hd]
    change r - 1 + 1 ≤ q * d ↔ _
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]

/-- The full set of factorization lengths is an interval, possibly empty. -/
theorem lengths (ha : 0 < a) :
    LengthRep a d k n ↔ ceilQuot n (a + d) ≤ k ∧ k ≤ n / a := by
  rw [lengthRepIff, ceilIff (Nat.lt_of_lt_of_le ha (Nat.le_add_right a d)), Nat.le_div_iff_mul_le ha]
  exact and_comm

theorem minLength (ha : 0 < a) (p : Rep a d n) :
    LengthRep a d (ceilQuot n (a + d)) n ∧
    ∀ k, LengthRep a d k n → ceilQuot n (a + d) ≤ k := by
  obtain ⟨k, hk⟩ := p
  obtain ⟨lo, hi⟩ := (lengths ha).mp hk
  exact ⟨(lengths ha).mpr ⟨Nat.le_refl _, Nat.le_trans lo hi⟩,
    fun _ h => ((lengths ha).mp h).1⟩

/-- In residue class r modulo a, exactly the quotients from ceil(r/d) on occur. -/
theorem residueIff (hr : r < a) (hd : 0 < d) :
    Rep a d (q * a + r) ↔ ceilQuot r d ≤ q :=
  (block hr).trans (ceilIff hd).symm

def threshold (a d : Nat) := (a - 2) / d + 1
def conductor (a d : Nat) := threshold a d * a
def frobenius (a d : Nat) := conductor a d - 1

theorem thresholdIff (ha : 2 ≤ a) (hd : 0 < d) :
    threshold a d ≤ q ↔ a - 1 ≤ q * d := by
  change (a - 2) / d < q ↔ _
  rw [Nat.div_lt_iff_lt_mul hd]
  have pos : 1 ≤ a-1 := Nat.le_sub_one_of_lt ha
  change a - 2 + 1 ≤ q * d ↔ _
  rw [← Nat.sub_sub a 1 1, Nat.sub_add_cancel pos]

theorem conductorCeil (ha : 2 ≤ a) (hd : 0 < d) :
    conductor a d = ceilQuot (a - 1) d * a := by
  have eq : threshold a d = ceilQuot (a - 1) d :=
    Nat.le_antisymm
      ((thresholdIff ha hd).mpr ((ceilIff hd).mp (Nat.le_refl _)))
      ((ceilIff hd).mpr ((thresholdIff ha hd).mp (Nat.le_refl _)))
  exact congrArg (fun k => k * a) eq

/-- Parametrize every gap in a block, including the empty blocks above the cutoff. -/
theorem gapOffsets (hr : r < a) :
    ¬ Rep a d (q * a + r) ↔ ∃ t, t < a - 1 - q * d ∧ r = q * d + 1 + t := by
  rw [gapBlock hr]
  constructor
  · intro gt
    have z : q * d + 1 + (r - (q * d + 1)) = r := Nat.add_sub_of_le gt
    have le : q * d + (r - (q * d + 1) + 1) ≤ a - 1 := by
      rw [Nat.add_comm (r - _), ← Nat.add_assoc, z]
      exact Nat.le_sub_one_of_lt hr
    exact ⟨r - (q * d + 1), Nat.le_sub_of_add_le' le, z.symm⟩
  · rintro ⟨_, _, h⟩
    rw [h]
    exact Nat.le_add_right _ _

theorem fullBlockIff (ha : 2 ≤ a) (hd : 0 < d) :
    (∀ r, r < a → Rep a d (q * a + r)) ↔ threshold a d ≤ q := by
  rw [thresholdIff ha hd]
  constructor
  · intro h
    have lt : a - 1 < a := Nat.pred_lt (Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) ha))
    exact (block lt).mp (h _ lt)
  · intro h r hr
    exact (block hr).mpr (Nat.le_trans (Nat.le_sub_one_of_lt hr) h)

theorem above (ha : 2 ≤ a) (hd : 0 < d) (h : conductor a d ≤ n) : Rep a d n := by
  have pos : 0 < a := Nat.lt_trans (by decide : 0 < 1) ha
  have hi : threshold a d ≤ n / a := (Nat.le_div_iff_mul_le pos).mpr h
  have whole := (fullBlockIff ha hd).mpr hi (n % a) (Nat.mod_lt n pos)
  rwa [division n a] at whole

theorem lastBlock (ha : 2 ≤ a) :
    frobenius a d = (a - 2) / d * a + (a - 1) ∧ frobenius a d + 1 = conductor a d := by
  unfold frobenius conductor threshold
  rw [Nat.succ_mul]
  have pos : 1 ≤ (a - 2) / d * a + a :=
    Nat.le_trans (Nat.le_of_lt ha) (Nat.le_add_left _ _)
  exact ⟨Nat.add_sub_assoc (Nat.le_of_lt ha) _, Nat.sub_add_cancel pos⟩

theorem lastGap (ha : 2 ≤ a) (d : Nat) : ¬ Rep a d (frobenius a d) := by
  rw [(lastBlock (d := d) ha).1, gapBlock (Nat.sub_lt (Nat.lt_trans (by decide : 0 < 1) ha) (by decide : 0 < 1))]
  have small := Nat.div_mul_le_self (a - 2) d
  have pos : 1 ≤ a-1 := Nat.le_sub_one_of_lt ha
  have lt : a - 1 - 1 < a - 1 := Nat.pred_lt (Nat.ne_of_gt pos)
  rw [Nat.sub_sub] at lt
  exact Nat.lt_of_le_of_lt small lt

theorem greatestGap (ha : 2 ≤ a) (hd : 0 < d) :
    ¬ Rep a d (frobenius a d) ∧ ∀ n, ¬ Rep a d n → n ≤ frobenius a d := by
  refine ⟨lastGap ha d, ?_⟩
  intro n no
  have next := (lastBlock (d := d) ha).2
  exact Nat.le_of_not_lt (fun lt => no (above ha hd (next ▸ Nat.succ_le_of_lt lt)))

theorem tailIff (ha : 2 ≤ a) (hd : 0 < d) (c : Nat) :
    (∀ n, c ≤ n → Rep a d n) ↔ conductor a d ≤ c := by
  constructor
  · intro h
    have next := (lastBlock (d := d) ha).2
    exact Nat.le_of_not_lt fun lt => lastGap ha d (h _ (Nat.le_of_lt_succ (by rw [← next] at lt; exact lt)))
  · exact fun h _ hn => above ha hd (Nat.le_trans h hn)

theorem exampleSeven :
    decompose 7 2 19 = none ∧ decompose 7 2 20 = none ∧
    decompose 7 2 21 = some [7,7,7] ∧ decompose 7 2 26 = some [9,9,8] ∧
    conductor 7 2 = 21 ∧ frobenius 7 2 = 20 := by decide

theorem exampleWide :
    conductor 5 9 = 5 ∧ decompose 5 9 4 = none ∧
    decompose 5 9 13 = some [8,5] ∧ LengthRep 5 9 1 13 := by
  refine ⟨rfl, rfl, rfl, lengthRepIff.mpr ?_⟩
  decide

end Foundations.Coins
