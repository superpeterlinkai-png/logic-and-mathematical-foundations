import Strategy
set_option autoImplicit false
namespace Foundations.TraceGame

variable {k m : Nat}

/-- Equality on the first n rounds. In particular no observation is made at n = 0. -/
def Past (e w : Stream m) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ j, e i j ↔ w i j

/-- The controller moves before the environment replies in the current round. -/
def Strict (τ : Stream m → Stream k) : Prop :=
  ∀ e w i, Past e w i → ∀ j, τ e i j ↔ τ w i j

def Realizable (f : Finite k m) : Prop :=
  ∃ τ : Stream m → Stream k, Strict τ ∧ ∀ e, ∃ last, read (τ e) e last f 0

namespace Play
variable {n : Nat}

def blank (k : Nat) : Stream k := fun _ _ => False

def cut (n : Nat) (y : Stream k) : Stream k :=
  fun i => if i < n then y i else fun _ => False

def put (n : Nat) (y : Stream k) (a : Fin k → Prop) : Stream k :=
  fun i => if i = n then a else y i

theorem cut_succ (n : Nat) (y : Stream k) :
    cut (n+1) y = put n (cut n y) (y n) := by
  funext i
  by_cases e : i = n
  · subst i
    simp [put,cut]
  · simp only [put,cut,if_neg e,show i < n+1 ↔ i < n by omega]

theorem cut_eq {y z : Stream k} (h : Past y z n) : cut n y = cut n z := by
  funext i
  by_cases b : i < n
  · simp only [cut,if_pos b]
    exact funext fun j => propext (h i b j)
  · simp only [cut,if_neg b]

theorem past_put {y z : Stream k} (h : Past y z n) : Past y (put n z (y n)) (n+1) := by
  intro i b j
  by_cases e : i = n
  · subst i
    simp [put]
  · simp only [put,if_neg e]
    exact h i (by omega) j

theorem agree_cut (y : Stream k) (i : Nat) : Agree (cut (i+1) y) y i := by
  intro n b j
  simp only [cut,if_pos (Nat.lt_succ_of_le b)]

/-- Only entries earlier than i are supplied to F when computing entry i. -/
def feed (F : Stream k → Stream k) (i : Nat) : Fin k → Prop :=
  F (fun n => if _h : n < i then feed F n else fun _ => False) i
termination_by i

theorem feed_eq {F : Stream k → Stream k} (s : Strict F) : feed F = F (feed F) := by
  funext i j
  apply propext
  rw [feed]
  apply s
  intro n b t
  simp only [dif_pos b]

theorem feed_unique {F : Stream k → Stream k} (s : Strict F) {y : Stream k} (h : y = F y) :
    y = feed F := by
  have eq (i : Nat) : ∀ j, y i j ↔ feed F i j := by
    induction i using Nat.strongInductionOn with
    | _ i ih =>
      intro j
      exact (Iff.of_eq (congrArg (fun u : Stream k => u i j) h)).trans
        ((s y (feed F) i ih j).trans
          (Iff.of_eq (congrArg (fun u : Stream k => u i j) (feed_eq s).symm)))
  exact funext fun i => funext fun j => propext (eq i j)

/-- The two strategies determine one common play. -/
theorem interaction {τ : Stream m → Stream k} {σ : Stream k → Stream m}
    (a : Strict τ) (b : ∀ y z i, Agree y z i → ∀ j, σ y i j ↔ σ z i j) :
    ∃ y, y = τ (σ y) ∧ ∀ z, z = τ (σ z) → z = y := by
  have d : Strict (fun y => τ (σ y)) := by
    intro y z i h
    exact a _ _ i fun n u => b _ _ n fun t l => h t (Nat.lt_of_le_of_lt l u)
  exact ⟨_, feed_eq d, fun _ eq => feed_unique d eq⟩

end Play

/-- Testing all streams is equivalent to testing all responding strategies.
    The converse uses the environment that ignores the controller. -/
theorem against_strategies (f : Finite k m) {τ : Stream m → Stream k} (s : Strict τ) :
    (∀ e, ∃ last, read (τ e) e last f 0) ↔
    ∀ σ : Stream k → Stream m,
      (∀ y z i, Agree y z i → ∀ j, σ y i j ↔ σ z i j) →
      ∃ y, y = τ (σ y) ∧ ∃ last, read y (σ y) last f 0 := by
  constructor
  · intro h σ c
    obtain ⟨y,eq,_⟩ := Play.interaction s c
    obtain ⟨last,p⟩ := h (σ y)
    rw [←eq] at p
    exact ⟨y,eq,last,p⟩
  · intro h e
    obtain ⟨y,eq,last,p⟩ := h (fun _ => e) (fun _ _ _ _ _ => Iff.rfl)
    change y = τ e at eq
    change read y e last f 0 at p
    exact ⟨last,eq ▸ p⟩

theorem exclusive (f : Finite k m) : Realizable f → ¬ Avoid f := by
  rintro ⟨τ,s,yes⟩ ⟨σ,c,no⟩
  obtain ⟨y,_,last,p⟩ := (against_strategies f s).mp yes σ c
  exact no y last p

namespace Play
variable {f : Finite k m} {n : Nat} {y : Stream k} {e : Stream m}

/-- A continuation commits to the given controller prefix on every stream.
    It must reach the target only on extensions of the given reply prefix. -/
def Win (f : Finite k m) (n : Nat) (y : Stream k) (e : Stream m) : Prop :=
  ∃ τ : Stream m → Stream k, Strict τ ∧ (∀ w, Past (τ w) y n) ∧
    ∀ w, Past w e n → ∃ last, read (τ w) w last f 0

theorem win_zero (f : Finite k m) (y : Stream k) (e : Stream m) :
    Win f 0 y e ↔ Realizable f := by
  constructor
  · rintro ⟨τ,s,_,win⟩
    exact ⟨τ,s,fun w => win w fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  · rintro ⟨τ,s,win⟩
    exact ⟨τ,s,fun _ _ l => False.elim (Nat.not_lt_zero _ l),fun w _ => win w⟩

theorem win_now {last : Nat} (h : last < n) (p : read y e last f 0) :
    Win f n y e := by
  refine ⟨fun _ => y,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  intro w hw
  exact ⟨last,(read_prefix (y := y) (z := y) (u := w) (w := e)
    (fun _ _ _ => Iff.rfl) (fun _ l => hw _ (Nat.lt_of_le_of_lt l h))
    f 0 (Nat.zero_le last)).mpr p⟩

/-- Glue one continuation per possible reply b. Its dependence on b is
    invisible through round n because all continuations share that prefix. -/
theorem win_step (a : Fin k → Prop)
    (h : ∀ b : Fin m → Prop, Win f (n+1) (put n y a) (put n e b)) :
    Win f n y e := by
  let τ := fun b => Classical.choose (h b)
  have spec (b) : Strict (τ b) ∧ (∀ w, Past (τ b w) (put n y a) (n+1)) ∧
      ∀ w, Past w (put n e b) (n+1) → ∃ last, read (τ b w) w last f 0 :=
    Classical.choose_spec (h b)
  refine ⟨fun w => τ (w n) w,?_,?_,fun w hw => (spec (w n)).2.2 w (past_put hw)⟩
  · intro w u i hw j
    by_cases r : n < i
    · have eq : w n = u n := funext fun t => propext (hw n r t)
      change τ (w n) w i j ↔ τ (u n) u i j
      rw [eq]
      exact (spec _).1 w u i hw j
    · have b : i < n+1 := by omega
      exact ((spec _).2.1 w i b j).trans ((spec _).2.1 u i b j).symm
  · intro w i b j
    have p := (spec (w n)).2.1 w i (Nat.lt_trans b (Nat.lt_succ_self n)) j
    simpa only [put,if_neg (Nat.ne_of_lt b)] using p

/-- Choose an extension preserving failure if possible. The default value on
    successful prefixes lets us use the same total function on all streams. -/
theorem keep_failure {P : Prop} {Q : (Fin m → Prop) → Prop} (step : (∀ b, Q b) → P) :
    ∃ b, ¬P → ¬Q b := by
  by_cases p : P
  · exact ⟨fun _ => False,fun neg => False.elim (neg p)⟩
  · obtain ⟨b,no⟩ := Classical.not_forall.mp (fun all => p (step all))
    exact ⟨b,fun _ => no⟩

/-- The choice is made once for a prefix and the observed move. -/
theorem escape (f : Finite k m) (n : Nat) (y : Stream k) (e : Stream m) (a : Fin k → Prop) :
    ∃ b : Fin m → Prop, ¬ Win f n y e → ¬ Win f (n+1) (put n y a) (put n e b) :=
  keep_failure (win_step a)

noncomputable def respond (f : Finite k m) (n : Nat) (y : Stream k) (e : Stream m)
    (a : Fin k → Prop) : Fin m → Prop :=
  Classical.choose (escape f n y e a)

noncomputable def reply (f : Finite k m) (y : Stream k) (e : Stream m) : Stream m :=
  fun i => respond f i (cut i y) (cut i e) (y i)

theorem reply_agree (f : Finite k m) {y z : Stream k} {e w : Stream m}
    (a : Agree y z n) (b : Past e w n) : reply f y e n = reply f z w n := by
  have eq : y n = z n := funext fun j => propext (a n (Nat.le_refl n) j)
  have c : Past y z n := fun i l => a i (Nat.le_of_lt l)
  unfold reply
  rw [cut_eq c,cut_eq b,eq]

theorem reply_strict (f : Finite k m) (y : Stream k) : Strict (reply f y) := by
  intro e w n b j
  rw [reply_agree f (y := y) (z := y) (fun _ _ _ => Iff.rfl) b]

noncomputable def counter (f : Finite k m) (y : Stream k) : Stream m := feed (reply f y)

theorem counter_eq (f : Finite k m) (y : Stream k) :
    counter f y = reply f y (counter f y) := feed_eq (reply_strict f y)

theorem counter_causal (f : Finite k m) (y z : Stream k) (i : Nat) (h : Agree y z i) :
    ∀ j, counter f y i j ↔ counter f z i j := by
  induction i using Nat.strongInductionOn with
  | _ i ih =>
    have b : Past (counter f y) (counter f z) i :=
      fun n l => ih n l fun s u => h s (Nat.le_trans u (Nat.le_of_lt l))
    intro j
    rw [counter_eq f y,counter_eq f z,reply_agree f h b]

theorem stays_out (bad : ¬ Realizable f) (y : Stream k) (n : Nat) :
    ¬ Win f n (cut n y) (cut n (counter f y)) := by
  induction n with
  | zero => exact fun p => bad ((win_zero ..).mp p)
  | succ n ih =>
    rw [cut_succ,cut_succ]
    have eq : counter f y n = reply f y (counter f y) n :=
      congrArg (fun s : Stream m => s n) (counter_eq f y)
    rw [eq]
    exact Classical.choose_spec (escape f n (cut n y) (cut n (counter f y)) (y n)) ih

theorem avoid_of_failure (bad : ¬ Realizable f) : Avoid f := by
  refine ⟨counter f,counter_causal f,?_⟩
  intro y last p
  have q := (read_prefix (agree_cut y last) (agree_cut (counter f y) last)
    f 0 (Nat.zero_le last)).mpr p
  exact stays_out bad y (last+1) (win_now (Nat.lt_succ_self last) q)

end Play

theorem determined (f : Finite k m) : Realizable f ↔ ¬ Avoid f :=
  ⟨exclusive f, fun no => Classical.byContradiction fun bad => no (Play.avoid_of_failure bad)⟩

namespace Play

/-- Cost on a single m-bit round attains a finite upper bound, including m = 0. -/
theorem vector_bound (cost : (Fin m → Prop) → Nat) : ∃ N, ∀ b, cost b ≤ N := by
  induction m with
  | zero =>
    refine ⟨cost (fun _ => False),?_⟩
    intro b
    have eq : b = fun _ => False := funext fun j => Fin.elim0 j
    rw [eq]
    exact Nat.le_refl _
  | succ m ih =>
    let add : Prop → (Fin m → Prop) → Fin (m+1) → Prop :=
      fun p u => Fin.cases (motive := fun _ => Prop) p u
    obtain ⟨L,l⟩ := ih (fun u => cost (add False u))
    obtain ⟨R,r⟩ := ih (fun u => cost (add True u))
    refine ⟨max L R,?_⟩
    intro b
    let tail : Fin m → Prop := fun j => b j.succ
    have eq : b = add (b 0) tail := by
      funext j
      cases j using Fin.cases with
      | zero => simp only [add,Fin.cases_zero]
      | succ j => simp only [add,tail,Fin.cases_succ]
    rw [eq]
    by_cases p : b 0
    · rw [propext (iff_true_intro p)]
      exact Nat.le_trans (r tail) (Nat.le_max_right L R)
    · rw [propext (iff_false_intro p)]
      exact Nat.le_trans (l tail) (Nat.le_max_left L R)

/-- A single bound for all extensions, with a possibly different witness on each. -/
def Covered (G : Stream m → Nat → Prop) (n : Nat) (u : Stream m) : Prop :=
  ∃ N, ∀ w, Past w u n → ∃ i, i ≤ N ∧ G w i

theorem covered_step {G : Stream m → Nat → Prop} {n : Nat} {u : Stream m}
    (h : ∀ b : Fin m → Prop, Covered G (n+1) (put n u b)) : Covered G n u := by
  obtain ⟨N,bound⟩ := vector_bound (fun b => Classical.choose (h b))
  refine ⟨N,?_⟩
  intro w hw
  obtain ⟨i,l,p⟩ := Classical.choose_spec (h (w n)) w (past_put hw)
  exact ⟨i,Nat.le_trans l (bound (w n)),p⟩

theorem delay_exists (G : Stream m → Nat → Prop) (n : Nat) (u : Stream m) :
    ∃ b : Fin m → Prop, ¬ Covered G n u → ¬ Covered G (n+1) (put n u b) :=
  keep_failure covered_step

noncomputable def delay (G : Stream m → Nat → Prop) (n : Nat) (u : Stream m) : Fin m → Prop :=
  Classical.choose (delay_exists G n u)

/-- A finite-prefix test that succeeds somewhere on every stream has a uniform
    bound. Otherwise feed the successive uncovered extensions back into the test. -/
theorem finite_cover (G : Stream m → Nat → Prop)
    (locality : ∀ u w i, Agree u w i → G u i → G w i)
    (all : ∀ u, ∃ i, G u i) : ∃ N, ∀ u, ∃ i, i ≤ N ∧ G u i := by
  let F : Stream m → Stream m := fun u i => delay G i (cut i u)
  have strictF : Strict F := by
    intro u w i h j
    change delay G i (cut i u) j ↔ delay G i (cut i w) j
    rw [cut_eq h]
  let u := feed F
  apply Classical.byContradiction
  intro no
  have unbounded (n : Nat) : ¬ Covered G n (cut n u) := by
    induction n with
    | zero =>
      rintro ⟨N,h⟩
      exact no ⟨N,fun w => h w fun _ b => False.elim (Nat.not_lt_zero _ b)⟩
    | succ n ih =>
      have eq : u n = delay G n (cut n u) :=
        congrArg (fun s : Stream m => s n) (feed_eq strictF)
      rw [cut_succ,eq]
      exact Classical.choose_spec (delay_exists G n (cut n u)) ih
  obtain ⟨i,p⟩ := all u
  apply unbounded (i+1)
  refine ⟨i,?_⟩
  intro w h
  refine ⟨i,Nat.le_refl _,locality u w i ?_ p⟩
  intro s l j
  exact (agree_cut u i s l j).symm.trans (h s (Nat.lt_succ_of_le l) j).symm

theorem first_hit {P : Nat → Prop} (h : ∃ i, P i) : ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  obtain ⟨i,p⟩ := h
  induction i using Nat.strongInductionOn with
  | _ i ih =>
    by_cases early : ∃ j, j < i ∧ P j
    · obtain ⟨j,l,q⟩ := early
      exact ih j l q
    · exact ⟨i,p,fun j q => Nat.le_of_not_gt fun l => early ⟨j,l,q⟩⟩

end Play

theorem read_strict (f : Finite k m) {τ : Stream m → Stream k} (s : Strict τ)
    {e w : Stream m} {i : Nat} (a : Agree e w i) :
    read (τ e) e i f 0 ↔ read (τ w) w i f 0 := by
  have b : Agree (τ e) (τ w) i :=
    fun n l => s e w n fun r u => a _ (Nat.le_trans (Nat.le_of_lt u) l)
  exact read_prefix b a f 0 (Nat.zero_le i)

/-- The very same winning controller admits a bound independent of the reply stream. -/
theorem uniform_horizon (f : Finite k m) {τ : Stream m → Stream k}
    (s : Strict τ) (h : ∀ e, ∃ last, read (τ e) e last f 0) :
    ∃ N, ∀ e, ∃ last, last ≤ N ∧ read (τ e) e last f 0 := by
  exact Play.finite_cover (fun e last => read (τ e) e last f 0)
    (fun _ _ _ a => (read_strict f s a).mp) h

theorem realizable_bounded (f : Finite k m) :
    Realizable f ↔ ∃ τ : Stream m → Stream k, Strict τ ∧
      ∃ N, ∀ e, ∃ last, last ≤ N ∧ read (τ e) e last f 0 := by
  constructor
  · rintro ⟨τ,s,h⟩
    exact ⟨τ,s,uniform_horizon f s h⟩
  · rintro ⟨τ,s,_,h⟩
    refine ⟨τ,s,?_⟩
    intro e
    obtain ⟨last,_,p⟩ := h e
    exact ⟨last,p⟩

/-- The earliest accepting round is observable just after its reply.
    Agreement up to that round forces the same stopping time. -/
theorem first_stop (f : Finite k m) {τ : Stream m → Stream k}
    (s : Strict τ) (h : ∀ e, ∃ last, read (τ e) e last f 0) :
    ∃ (T : Stream m → Nat) (N : Nat),
      (∀ e, T e ≤ N ∧ read (τ e) e (T e) f 0 ∧
        ∀ i, i < T e → ¬read (τ e) e i f 0) ∧
      ∀ e w, Agree e w (T e) → T e = T w := by
  let T := fun e => Classical.choose (Play.first_hit (h e))
  have spec (e) : read (τ e) e (T e) f 0 ∧ ∀ i, read (τ e) e i f 0 → T e ≤ i :=
    Classical.choose_spec (Play.first_hit (h e))
  obtain ⟨N,bound⟩ := uniform_horizon f s h
  refine ⟨T,N,?_,?_⟩
  · intro e
    obtain ⟨i,l,p⟩ := bound e
    exact ⟨Nat.le_trans ((spec e).2 i p) l,(spec e).1,
      fun j u q => Nat.not_le_of_lt u ((spec e).2 j q)⟩
  · intro e w a
    have l := (spec w).2 _ ((read_strict f s a).mp (spec e).1)
    have b : Agree e w (T w) := fun _ u => a _ (Nat.le_trans u l)
    exact Nat.le_antisymm ((spec e).2 _ ((read_strict f s b).mpr (spec w).1)) l

namespace Examples

def equivalent (a b : Finite k m) : Finite k m :=
  .conj (.neg (.conj a (.neg b))) (.neg (.conj b (.neg a)))

theorem equivalent_iff (a b : Finite k m) (y : Stream k) (e : Stream m) (last : Nat) :
    read y e last (equivalent a b) 0 ↔ (read y e last a 0 ↔ read y e last b 0) := by
  simp [equivalent,read,iff_def]

/-- The first reply says whether there must be a second round. -/
def lengthTest : Finite 0 1 :=
  equivalent (.reply 0) (.next (.neg (.conj (.reply 0) (.neg (.reply 0)))))

theorem length_iff (y : Stream 0) (e : Stream 1) (last : Nat) :
    read y e last lengthTest 0 ↔ (e 0 0 ↔ 0 < last) := by
  rw [lengthTest,equivalent_iff]
  simp [read]

theorem bound_not_common_last :
    Realizable lengthTest ∧
    ¬∃ (τ : Stream 1 → Stream 0) (last : Nat), ∀ e, read (τ e) e last lengthTest 0 := by
  constructor
  · refine ⟨fun _ => Play.blank 0,fun _ _ _ _ _ => Iff.rfl,?_⟩
    intro e
    by_cases p : e 0 0
    · exact ⟨1,(length_iff _ _ _).mpr ⟨fun _ => Nat.zero_lt_succ _,fun _ => p⟩⟩
    · exact ⟨0,(length_iff _ _ _).mpr ⟨fun h => False.elim (p h),
        fun h => False.elim (Nat.lt_irrefl _ h)⟩⟩
  · rintro ⟨τ,last,h⟩
    have pos := ((length_iff _ _ _).mp (h (fun _ _ => True))).mp trivial
    exact ((length_iff _ _ _).mp (h (Play.blank 1))).mpr pos

/-- An instantaneous copy could match the reply, but the controller must
    choose first. The environment can always complement the observed move. -/
def matching : Finite 1 1 := equivalent (.play 0) (.reply 0)

theorem current_reply_changes_game :
    (∃ τ : Stream 1 → Stream 1,
      (∀ e w i, Agree e w i → ∀ j, τ e i j ↔ τ w i j) ∧
      ∀ e, ∃ last, read (τ e) e last matching 0) ∧ ¬Realizable matching := by
  constructor
  · exact ⟨id,fun _ _ i a => a i (Nat.le_refl _),
      fun e => ⟨0,(equivalent_iff _ _ _ _ _).mpr Iff.rfl⟩⟩
  · intro h
    apply (determined matching).mp h
    refine ⟨fun y i j => ¬y i j,fun _ _ i a j => not_congr (a i (Nat.le_refl _) j),?_⟩
    intro y last p
    have eq : y 0 0 ↔ ¬ y 0 0 := (equivalent_iff _ _ _ _ _).mp p
    have no : ¬ y 0 0 := fun q => eq.mp q q
    exact no (eq.mpr no)

end Examples
end Foundations.TraceGame
