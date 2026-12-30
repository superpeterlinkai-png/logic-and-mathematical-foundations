import UniversalityCheck

/-!
# Shared tests with one propositional letter and two occurrences of box

A test may mention the natural number t in its syntax. We can therefore
read every required bit of a countable alphabet at a later absolute time
without moving the box that selects a class at t. The pair of consecutive
true positions at 5t and 5t+1 records the mark. Isolated positions record
the other letters. This also lets the two unbounded tail conditions ignore
late bits belonging to earlier labels.
-/
set_option autoImplicit false
namespace Foundations.OneLetterBasis
open Recall Recall.BForm BinaryTree Blocks Encoding BitSyntax FoundationsCheck
open Repair (pair)
variable {H : Type} {s : Slice H} {v w : Val H} {h x : H}

def tick := conj (atom 0) (next (atom 0))
def data (t i : Nat) := 5 * pair t i + 3
def pack (v : Val H) : Val H := fun _ n x =>
  (∃ t, (n = 5*t ∨ n = 5*t+1) ∧ v 0 t x) ∨
  (∃ t i, n = data t i ∧ v (i+1) t x)

def read (w : Val H) : Val H
  | 0,t,x => w 0 (5*t) x ∧ w 0 (5*t+1) x
  | i+1,t,x => w 0 (data t i) x

theorem tick_pack (s : Slice H) (v : Val H) (n : Nat) (x : H) :
    dst s (pack v) tick n x ↔ ∃ t, n = 5*t ∧ v 0 t x := by
  constructor
  · rintro ⟨(⟨t,a,d⟩|⟨t,i,a,_⟩),(⟨u,b,_⟩|⟨u,j,b,_⟩)⟩
    · exact ⟨t,by omega,d⟩
    · unfold data at b
      omega
    · unfold data at a
      omega
    · unfold data at a b
      omega
  · rintro ⟨t,rfl,g⟩
    exact ⟨.inl ⟨t,.inl rfl,g⟩,.inl ⟨t,.inr rfl,g⟩⟩

theorem read_pack (v : Val H) : read (pack v) = v := by
  funext i t x
  apply propext
  cases i with
  | zero =>
    change dst (fun _ _ _ => True) (pack v) tick (5*t) x ↔ _
    rw [tick_pack]
    exact ⟨fun ⟨j,e,d⟩ => (show j=t by omega) ▸ d,fun d => ⟨t,rfl,d⟩⟩
  | succ i =>
    constructor
    · rintro (⟨j,e,_⟩|⟨j,k,e,g⟩)
      · unfold data at e
        omega
      · unfold data at e
        obtain ⟨rfl,rfl⟩ := Repair.pair_injective (show pair t i=pair j k by omega)
        exact g
    · exact fun g => .inr ⟨t,i,rfl,g⟩

/-- Read letter i at logical time t, starting at the same physical time t. -/
def bit (t : Nat) : Nat → BForm
  | 0 => adv (4*t) tick
  | i+1 => adv (data t i - t) (atom 0)

theorem bit_iff (t i : Nat) : dst s w (bit t i) t x ↔ read w i t x := by
  cases i with
  | zero =>
    rw [bit,Blocks.advance,show t+4*t=5*t by omega]
    rfl
  | succ i =>
    have h : t ≤ pair t i := Nat.le_add_left ..
    rw [bit,Blocks.advance,show t+(data t i-t)=data t i by unfold data; omega]
    rfl

def first (t : Nat) : Nat → BForm
  | 0 => neg (neg (bit t 0))
  | i+1 => conj (first t i) (neg (bit t (i+1)))
def name (t i : Nat) := conj (first t i) (bit t (i+1))

theorem first_iff (t i : Nat) : dst s w (first t i) t x ↔ dst s (read w) (zeros i) t x := by
  induction i with
  | zero => exact not_congr (not_congr (bit_iff ..))
  | succ i ih => exact and_congr ih (not_congr (bit_iff ..))

theorem name_iff (t i : Nat) : dst s w (name t i) t x ↔ dst s (read w) (label i) t x :=
  and_congr (first_iff ..) (bit_iff ..)

/-- Relative offset from the parent t to the first site of the next mark. -/
def silent (t : Nat) := adv (4*t+5) (always (neg tick))
def renew (t : Nat) := box (adv t (neg (box (neg (silent t)))))
def cease := box (sometimes (always (neg tick)))
def copyBit (t i : Nat) := box (adv t (implies (bit t i) (box (bit t i))))
def seek (t i : Nat) := box (adv t (neg (box (neg (next (name (t+1) i))))))

def Tests (a : BForm) := a = silent 0 ∨ a = cease ∨ (∃ t, a = renew t) ∨
    (∃ t i, a = copyBit t i) ∨ (∃ t i, a = seek t i)

theorem zero_iff (a : BForm) (t : Nat) : dst s w (adv t a) 0 x ↔ dst s w a t x := by
  rw [Blocks.advance,Nat.zero_add]

theorem copy_iff (i : Nat) :
    (∀ t, dst s w (copyBit t i) 0 h) ↔ dst s (read w) (uniform i) 0 h := by
  constructor
  · intro d x e
    apply (glob ..).mpr
    intro t _
    refine (imp ..).mpr (fun p y b => (bit_iff (s:=s) ..).mp ?_)
    exact (imp ..).mp ((zero_iff ..).mp (d t x e)) ((bit_iff ..).mpr p) y b
  · intro d t x e
    refine (zero_iff ..).mpr ((imp ..).mpr (fun p y b => (bit_iff ..).mpr ?_))
    exact (imp ..).mp ((glob ..).mp (d x e) t (Nat.zero_le _)) ((bit_iff ..).mp p) y b

theorem seek_iff (i : Nat) :
    (∀ t, dst s w (seek t i) 0 h) ↔ dst s (read w) (findLabel i) 0 h := by
  constructor
  · intro d x e
    apply (glob ..).mpr
    intro t _ p
    exact (zero_iff ..).mp (d t x e) (fun y b q => p y b ((name_iff ..).mp q))
  · intro d t x e
    apply (zero_iff ..).mpr
    intro p
    exact (glob ..).mp (d x e) t (Nat.zero_le _) (fun y b q => p y b ((name_iff ..).mpr q))

/- Decoding arbitrary assignments does not require any clock constraint.
   Extra off-grid pairs can only make a silence requirement stronger. -/
theorem read_tail {n : Nat} (d : dst s w (always (neg tick)) n x) {t : Nat} (l : n ≤ 5*t) :
    dst s (read w) (always (neg (atom 0))) t x := by
  apply (glob ..).mpr
  intro j b
  exact (glob ..).mp d (5*j) (by omega)

theorem pack_tail {t : Nat} (d : dst s v (always (neg (atom 0))) t x) :
    dst s (pack v) (always (neg tick)) (5*t) x := by
  apply (glob ..).mpr
  intro j b p
  obtain ⟨k,z,g⟩ := (tick_pack ..).mp p
  exact (glob ..).mp d k (by omega) g

theorem read_silent {t : Nat} (d : dst s w (silent t) t x) : dst s (read w) quiet t x :=
  read_tail ((Blocks.advance ..).mp d) (by omega)

theorem pack_silent {t : Nat} (d : dst s v quiet t x) : dst s (pack v) (silent t) t x := by
  rw [silent,Blocks.advance,show t+(4*t+5)=5*(t+1) by omega]
  exact pack_tail d

theorem read_cease (d : dst s w cease 0 h) : dst s (read w) stopMark 0 h := by
  intro x b
  obtain ⟨n,_,p⟩ := (eventually ..).mp (d x b)
  exact (eventually ..).mpr ⟨n,Nat.zero_le _,read_tail p (by omega)⟩

theorem pack_cease (d : dst s v stopMark 0 h) : dst s (pack v) cease 0 h := by
  intro x b
  obtain ⟨n,_,p⟩ := (eventually ..).mp (d x b)
  exact (eventually ..).mpr ⟨5*n,Nat.zero_le _,pack_tail p⟩

theorem read_renew (d : ∀ t, dst s w (renew t) 0 h) : dst s (read w) reset 0 h := by
  intro x b
  apply (glob ..).mpr
  intro t _ e
  exact (zero_iff ..).mp (d t x b) (fun y a u => e y a (read_silent u))

theorem pack_renew (d : dst s v reset 0 h) (t : Nat) : dst s (pack v) (renew t) 0 h := by
  intro x b
  apply (zero_iff ..).mpr
  intro e
  exact (glob ..).mp (d x b) t (Nat.zero_le _) (fun y a u => e y a (pack_silent u))

theorem decode (d : ∀ a, Tests a → dst s w a 0 h) : ∀ a, Basis a → dst s (read w) a 0 h := by
  intro a b
  rcases b with rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · exact read_silent (d _ (.inl rfl))
  · exact read_renew (fun t => d _ (.inr (.inr (.inl ⟨t,rfl⟩))))
  · exact read_cease (d _ (.inr (.inl rfl)))
  · exact (copy_iff i).mp (fun t => d _ (.inr (.inr (.inr (.inl ⟨t,i,rfl⟩)))))
  · exact (seek_iff i).mp (fun t => d _ (.inr (.inr (.inr (.inr ⟨t,i,rfl⟩)))))

theorem encode (d : ∀ a, Basis a → dst s v a 0 h) : ∀ a, Tests a → dst s (pack v) a 0 h := by
  intro a b
  rcases b with rfl|rfl|⟨t,rfl⟩|⟨t,i,rfl⟩|⟨t,i,rfl⟩
  · exact pack_silent (d _ (.inl rfl))
  · exact pack_cease (d _ (.inr (.inr (.inl rfl))))
  · exact pack_renew (d _ (.inr (.inl rfl))) t
  · have z : dst s (read (pack v)) (uniform i) 0 h := by
      rw [read_pack]
      exact d _ (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))
    exact (copy_iff i).mpr z t
  · have z : dst s (read (pack v)) (findLabel i) 0 h := by
      rw [read_pack]
      exact d _ (.inr (.inr (.inr (.inr ⟨i,rfl⟩))))
    exact (seek_iff i).mpr z t

/-- The translation itself needs no frame conditions. -/
theorem shared_iff (s : Slice H) (h : H) : Supports s h Basis ↔ Supports s h Tests :=
  ⟨fun ⟨v,d⟩ => ⟨pack v,encode d⟩,fun ⟨w,d⟩ => ⟨read w,decode d⟩⟩

theorem universal_iff {s : Slice H} (m : Memory s) (h : H) :
    TheoryUniversal s h ↔ Supports s h Tests :=
  (basis_iff m h).trans (shared_iff s h)

theorem semantic_iff (m : Memory s) (h : H) :
    Supports s h Tests ↔ ∀ P a, (EntailsAt s h P a ↔ Consequence P a) :=
  (shared_iff s h).symm.trans (semantic_test m h)

theorem adv_scopes (j : Nat) (a : BForm) : scopes (adv j a) = scopes a := by
  induction j with
  | zero => rfl
  | succ _ ih => exact ih

theorem bit_budget (t i : Nat) : scopes (bit t i) = [] ∧ extent (bit t i) = 1 := by
  cases i <;> simp [bit,adv_scopes,adv_bound,tick,scopes] <;> rfl

theorem first_budget (t i : Nat) : scopes (first t i) = [] ∧ extent (first t i) = 1 := by
  induction i with
  | zero => exact bit_budget t 0
  | succ i ih =>
    have p := bit_budget t (i+1)
    unfold extent at *
    simp [first,scopes,embed,Definitions.limit,ih,p]

theorem name_budget (t i : Nat) : scopes (name t i) = [] ∧ extent (name t i) = 1 := by
  have p := first_budget t i
  have q := bit_budget t (i+1)
  unfold extent at *
  simp [name,scopes,embed,Definitions.limit,p,q]

theorem budget (a : BForm) (p : Tests a) : extent a = 1 ∧ (scopes a).length ≤ 2 := by
  rcases p with rfl|rfl|⟨t,rfl⟩|⟨t,i,rfl⟩|⟨t,i,rfl⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.le_succ _⟩
  · simp [renew,silent,extent,adv_limit,adv_scopes,scopes,embed,Definitions.limit,
          always,sometimes,truth,implies,tick]
  · have p := bit_budget t i
    unfold extent at *
    simp [copyBit,adv_limit,adv_scopes,scopes,embed,Definitions.limit,implies,p]
  · have p := first_budget (t+1) i
    have q := bit_budget (t+1) (i+1)
    unfold extent at *
    simp [seek,name,adv_limit,adv_scopes,scopes,embed,Definitions.limit,p,q]

/- An effective enumeration. Walk the diagonals of ℕ × ℕ so that both
   the time and the requested letter can grow without bound. -/
def diagonal : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match diagonal n with
    | (0,j) => (j+1,0)
    | (i+1,j) => (i,j+1)

theorem diagonal_hit (i j : Nat) : ∃ n, diagonal n = (i,j) := by
  have walk (i j : Nat) (d : ∃ n, diagonal n = (i+j,0)) : ∃ n, diagonal n = (i,j) := by
    induction j generalizing i with
    | zero => exact d
    | succ j ih =>
      obtain ⟨n,b⟩ := ih (i+1) (by rw [show i+1+j=i+(j+1) by omega];exact d)
      exact ⟨n+1,by rw [diagonal,b]⟩
  have start (k : Nat) : ∃ n, diagonal n = (k,0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨n,b⟩ := walk 0 k (by rw [Nat.zero_add];exact ih)
      exact ⟨n+1,by rw [diagonal,b]⟩
  exact walk i j (start _)

def entry (t : Nat) : Nat → BForm
  | 0 => silent 0
  | 1 => cease
  | 2 => renew t
  | i+3 => if i%2=0 then copyBit t (i/2) else seek t (i/2)

theorem entry_add (t i : Nat) :
    entry t (i+3) = if i%2=0 then copyBit t (i/2) else seek t (i/2) := rfl

theorem entry_mem (t j : Nat) : Tests (entry t j) := by
  unfold Tests
  match j with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl ⟨t,rfl⟩))
  | i+3 =>
    rw [entry_add]
    split
    · exact .inr (.inr (.inr (.inl ⟨t,i/2,rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨t,i/2,rfl⟩)))

def test (n : Nat) := entry (diagonal n).1 (diagonal n).2

theorem enumerate (a : BForm) : Tests a ↔ ∃ n, a = test n := by
  have cover (t j : Nat) : ∃ n, entry t j = test n := by
    obtain ⟨n,d⟩ := diagonal_hit t j
    exact ⟨n,by rw [test,d]⟩
  refine ⟨fun b => ?_,?_⟩
  · rcases b with rfl|rfl|⟨t,rfl⟩|⟨t,i,rfl⟩|⟨t,i,rfl⟩
    · exact cover 0 0
    · exact cover 0 1
    · exact cover t 2
    · have d := cover t (2*i+3)
      rw [entry_add,if_pos (show 2*i%2=0 by omega),show 2*i/2=i by omega] at d
      exact d
    · have d := cover t (2*i+1+3)
      rw [entry_add,if_neg (show ¬(2*i+1)%2=0 by omega),show (2*i+1)/2=i by omega] at d
      exact d
  · rintro ⟨n,rfl⟩
    exact entry_mem _ _

theorem test_budget (n : Nat) : extent (test n) = 1 ∧ (scopes (test n)).length ≤ 2 :=
  budget _ (entry_mem _ _)

theorem sequence_iff (m : Memory s) (h : H) :
    TheoryUniversal s h ↔ ∃ v, ∀ n, dst s v (test n) 0 h := by
  rw [universal_iff m h]
  constructor
  · rintro ⟨v,d⟩
    exact ⟨v,fun n => d _ (entry_mem _ _)⟩
  · rintro ⟨v,d⟩
    refine ⟨v,fun a b => ?_⟩
    obtain ⟨n,rfl⟩ := (enumerate a).mp b
    exact d n

/-- Every finite part, with one joint assignment, can be realized in Drift. -/
theorem finite_drift :
    (∀ P : List BForm, (∀ a ∈ P, Tests a) → Shares D base P) ∧ ¬ Supports D base Tests := by
  obtain ⟨v,d⟩ := (shared_iff T root).mp basis_model
  exact ⟨fun P p => finite_transfer (h:=root) Tmem ⟨v,fun a b => d a (p a b)⟩,
    fun u => separation.2 ((universal_iff Dmem base).mpr u)⟩

/-- In the pure grammar, every formula has an atom. -/
theorem extent_positive (a : BForm) : 1 ≤ extent a := by
  induction a with
  | atom i => exact Nat.succ_le_succ (Nat.zero_le i)
  | neg _ ih | next _ ih | box _ ih => exact ih
  | conj f g ih _ | untilF f g ih _ =>
    exact Nat.le_trans ih (Nat.le_max_left (extent f) (extent g))

def Fits (letters boxes : Nat) := ∃ P : BForm → Prop,
  (∀ a, P a → extent a ≤ letters ∧ (scopes a).length ≤ boxes) ∧
  ∀ {A : Type} (r : Slice A) (x : A), Memory r → (TheoryUniversal r x ↔ Supports r x P)

/-- Both bounds are simultaneous. The lower bounds apply even without a
    computability restriction on the defining family. -/
theorem sharp (p k : Nat) : Fits p k ↔ 1 ≤ p ∧ 2 ≤ k := by
  constructor
  · rintro ⟨P,b,c⟩
    have u : ¬ ∀ a, P a → (scopes a).length ≤ 1 := fun d => no_unary P d c
    constructor
    · apply Classical.byContradiction
      intro l
      exact u (fun a e => False.elim (l (Nat.le_trans (extent_positive a) (b a e).1)))
    · apply Classical.byContradiction
      intro l
      exact u (fun a e => Nat.le_trans (b a e).2 (by omega))
  · rintro ⟨l,d⟩
    exact ⟨Tests,fun a e => ⟨Nat.le_trans (Nat.le_of_eq (budget a e).1) l,
      Nat.le_trans (budget a e).2 d⟩,fun _ x m => universal_iff m x⟩

/-- Unboundedly many unnested boxes cannot inspect classes off the
    designated history. This comparison preserves the very same valuation. -/
theorem flat (w : Val Tree) (a : BForm) (t : Nat) (b : depth a ≤ 1) :
    dst trim w a t root ↔ dst T w a t root := by
  induction a generalizing t with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih _ b)
  | next _ ih => exact ih _ b
  | box f _ =>
    have z : depth f = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ b)
    have p : (scopes f).length = 0 := by rw [pure_scopes f z];rfl
    exact forall_congr' fun y => imp_congr (trim_main ..)
      (one w f t y (Nat.le_trans (Nat.le_of_eq p) (Nat.zero_le _)) (.inr p))
  | conj f g ih jh =>
    obtain ⟨l,r⟩ := Nat.max_le.mp (show max (depth f) (depth g) ≤ 1 from b)
    exact and_congr (ih _ l) (jh _ r)
  | untilF f g ih jh =>
    obtain ⟨l,r⟩ := Nat.max_le.mp (show max (depth f) (depth g) ≤ 1 from b)
    simp only [dst,ih _ l,jh _ r]

theorem flat_profile (P : BForm → Prop) (b : ∀ a, P a → depth a ≤ 1) :
    Supports trim root P ↔ Supports T root P :=
  ⟨fun ⟨v,d⟩ => ⟨v,fun a g => (flat v a 0 (b a g)).mp (d a g)⟩,
   fun ⟨v,d⟩ => ⟨v,fun a g => (flat v a 0 (b a g)).mpr (d a g)⟩⟩

theorem no_flat (P : BForm → Prop) (b : ∀ a, P a → depth a ≤ 1) :
    ¬ (∀ {A : Type} (r : Slice A) (x : A), Memory r →
        (TheoryUniversal r x ↔ Supports r x P)) :=
  fun z => missing ((z trim root trim_mem).mpr ((flat_profile P b).mpr
    ((z T root Tmem).mp theory_universal)))

theorem depth_count (a : BForm) : depth a ≤ (scopes a).length := by
  induction a with
  | atom _ => exact Nat.le_refl _
  | neg _ ih | next _ ih => exact ih
  | box _ ih => exact Nat.succ_le_succ ih
  | conj _ _ ih jh | untilF _ _ ih jh =>
    simp only [depth,scopes,List.length_append]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_add_right ..),Nat.le_trans jh (Nat.le_add_left ..)⟩

theorem depth_budget (n : Nat) : depth (test n) ≤ 2 :=
  Nat.le_trans (depth_count _) (test_budget n).2

end Foundations.OneLetterBasis
