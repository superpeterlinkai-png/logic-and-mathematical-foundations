import Integration
set_option autoImplicit false

namespace Foundations.TurnOrder
open TraceGame Encoding
variable {k m : Nat}

/-- A controller who has seen the current environment move. -/
def Causal (τ : Stream m → Stream k) : Prop :=
  ∀ e w i, Agree e w i → ∀ j, τ e i j ↔ τ w i j

def EnvFirst (f : Finite k m) : Prop :=
  ∃ τ : Stream m → Stream k, Causal τ ∧ ∀ e, ∃ last, read (τ e) e last f 0

/-- The environment moves first and hence is strict in the controller's stream. -/
theorem against_strict (f : Finite k m) {τ : Stream m → Stream k} (h : Causal τ) :
    (∀ e, ∃ last, read (τ e) e last f 0) ↔
    ∀ σ : Stream k → Stream m, Strict σ →
      ∃ e, e = σ (τ e) ∧ ∃ last, read (τ e) e last f 0 := by
  constructor
  · intro p σ s
    obtain ⟨e,eq,_⟩ := Play.interaction s h
    exact ⟨e,eq,p e⟩
  · intro p e
    obtain ⟨w,eq,q⟩ := p (fun _ => e) (fun _ _ _ _ _ => Iff.rfl)
    change w = e at eq
    exact eq ▸ q

/-- A history of length i+1, with its final (current) move included. -/
abbrev HistoryStrategy (m k : Nat) :=
  (i : Nat) → (Fin (i+1) → Fin m → Prop) → Fin k → Prop

def onStream (s : HistoryStrategy m k) (e : Stream m) : Stream k :=
  fun i => s i (fun t => e t.val)

theorem onStream_causal (s : HistoryStrategy m k) : Causal (onStream s) := by
  intro e w i h j
  have eq : (fun t : Fin (i+1) => e t.val) = fun t => w t.val :=
    funext fun t => funext fun r => propext (h _ (Nat.le_of_lt_succ t.isLt) r)
  unfold onStream
  rw [eq]

def onHistory (τ : Stream m → Stream k) : HistoryStrategy m k :=
  fun i a => τ (fun t => if h : t < i+1 then a ⟨t,h⟩ else fun _ => False) i

theorem history_stream {τ : Stream m → Stream k} (h : Causal τ) :
    onStream (onHistory τ) = τ := by
  funext e i j
  apply propext
  apply h
  intro t ht a
  simp only [dif_pos (Nat.lt_succ_of_le ht)]

theorem history_iff (f : Finite k m) :
    EnvFirst f ↔ ∃ s : HistoryStrategy m k, ∀ e, ∃ last, read (onStream s e) e last f 0 := by
  constructor
  · rintro ⟨τ,h,p⟩
    exact ⟨onHistory τ,by rw [history_stream h]; exact p⟩
  · rintro ⟨s,p⟩
    exact ⟨onStream s,onStream_causal s,p⟩

/-- Reuse a leaf of the input, so neither alphabet must be enlarged. -/
def leaf : Finite k m → Finite k m
  | .play a => .play a
  | .reply a => .reply a
  | .neg a | .next a | .conj a _ | .untilF a _ => leaf a

def gate (f : Finite k m) : Finite k m :=
  .next (.neg (.conj (leaf f) (.neg (leaf f))))

theorem read_gate (f : Finite k m) (y : Stream k) (e : Stream m) (last i : Nat) :
    read y e last (gate f) i ↔ i < last := by
  simp [gate,TraceGame.read]

def recode (d : Finite k m) : Finite k m → Finite k m
  | .play a => .next (.play a)
  | .reply a => .reply a
  | .neg a => .neg (recode d a)
  | .conj a b => .conj (recode d a) (recode d b)
  | .next a => .next (.conj d (recode d a))
  | .untilF a b => .untilF (recode d a) (.conj d (recode d b))

def convert (f : Finite k m) := Finite.conj (gate f) (recode (gate f) f)

def dropFirst (y : Stream k) : Stream k := fun i => y (i+1)

def prepend (a : Fin k → Prop) (y : Stream k) : Stream k
  | 0 => a
  | i+1 => y i

theorem drop_prepend (a : Fin k → Prop) (y : Stream k) :
    dropFirst (prepend a y) = y := rfl

/-- The new final position supplies the last old controller value.
    It is unavailable as an old position for either temporal operator. -/
theorem recode_iff (w f : Finite k m) (y : Stream k) (e : Stream m)
    (last i : Nat) (hi : i ≤ last) :
    read y e (last+1) (recode (gate w) f) i ↔ read (dropFirst y) e last f i := by
  induction f generalizing i with
  | play j =>
    simp only [recode,TraceGame.read,dropFirst,and_iff_right (Nat.lt_succ_of_le hi)]
  | reply j => exact Iff.rfl
  | neg a ih => exact not_congr (ih i hi)
  | conj a b ih jh => exact and_congr (ih i hi) (jh i hi)
  | next a ih =>
    simp only [recode,TraceGame.read,and_not_self,not_false_eq_true,and_true]
    constructor
    · rintro ⟨_,h,q⟩
      have lt := Nat.lt_of_succ_lt_succ h
      exact ⟨lt,(ih _ lt).mp q⟩
    · rintro ⟨lt,q⟩
      exact ⟨Nat.lt_succ_of_le hi,Nat.succ_lt_succ lt,(ih _ lt).mpr q⟩
  | untilF a b ih jh =>
    simp only [recode,TraceGame.read,and_not_self,not_false_eq_true,and_true]
    constructor
    · rintro ⟨n,l,_,⟨hn,p⟩,q⟩
      have bnd := Nat.le_of_lt_succ hn
      exact ⟨n,l,bnd,(jh _ bnd).mp p,
        fun s u v => (ih s (Nat.le_trans (Nat.le_of_lt v) bnd)).mp (q s u v)⟩
    · rintro ⟨n,l,bnd,p,q⟩
      exact ⟨n,l,Nat.le_succ_of_le bnd,⟨Nat.lt_succ_of_le bnd,(jh _ bnd).mpr p⟩,
        fun s u v => (ih s (Nat.le_trans (Nat.le_of_lt v) bnd)).mpr (q s u v)⟩

theorem one_round_rejected (f : Finite k m) (y : Stream k) (e : Stream m) :
    ¬ read y e 0 (convert f) 0 := by
  simp only [convert,TraceGame.read,read_gate,Nat.lt_irrefl,false_and,not_false_eq_true]

theorem convert_iff (f : Finite k m) (y : Stream k) (e : Stream m) (last : Nat) :
    read y e (last+1) (convert f) 0 ↔ read (dropFirst y) e last f 0 := by
  rw [convert,TraceGame.read,read_gate,and_iff_right (Nat.zero_lt_succ _)]
  exact recode_iff f f y e last 0 (Nat.zero_le _)

theorem last_iff (f : Finite k m) (y : Stream k) (e : Stream m) (n : Nat) :
    read y e n (convert f) 0 ↔ ∃ last, n = last+1 ∧ read (dropFirst y) e last f 0 := by
  cases n with
  | zero => simp [one_round_rejected]
  | succ last => simp [convert_iff]

/-- No constraint on controller position 0 or environment position last+1. -/
theorem endpoints (f : Finite k m) {y z : Stream k} {e w : Stream m} {last : Nat}
    (a : ∀ i, i ≤ last → ∀ j, y (i+1) j ↔ z (i+1) j) (b : Agree e w last) :
    read y e (last+1) (convert f) 0 ↔ read z w (last+1) (convert f) 0 := by
  rw [convert_iff,convert_iff]
  exact read_prefix (y := dropFirst y) (z := dropFirst z) a b f 0 (Nat.zero_le _)

def postpone (a : Fin k → Prop) (τ : Stream m → Stream k) :=
  fun e => prepend a (τ e)

def recover (σ : Stream m → Stream k) := fun e => dropFirst (σ e)

theorem strict_postpone (a : Fin k → Prop) {τ : Stream m → Stream k} (h : Causal τ) :
    Strict (postpone a τ) := by
  intro e w i b j
  cases i with
  | zero => exact Iff.rfl
  | succ i => exact h e w i (fun _ t => b _ (Nat.lt_succ_of_le t)) j

theorem causal_recover {σ : Stream m → Stream k} (h : Strict σ) : Causal (recover σ) := by
  intro e w i b j
  exact h e w (i+1) (fun _ t => b _ (Nat.le_of_lt_succ t)) j

theorem reduce (f : Finite k m) : EnvFirst f ↔ Realizable (convert f) := by
  constructor
  · rintro ⟨τ,c,win⟩
    let a : Fin k → Prop := fun _ => False
    refine ⟨postpone a τ,strict_postpone a c,?_⟩
    intro e
    obtain ⟨last,p⟩ := win e
    exact ⟨last+1,(convert_iff ..).mpr p⟩
  · rintro ⟨σ,c,win⟩
    refine ⟨recover σ,causal_recover c,?_⟩
    intro e
    obtain ⟨n,p⟩ := win e
    obtain ⟨last,_,q⟩ := (last_iff ..).mp p
    exact ⟨last,q⟩

theorem size_leaf (f : Finite k m) : size (leaf f) = 1 := by
  induction f <;> simp only [leaf,size, *]

theorem size_gate (f : Finite k m) : size (gate f) = 6 := by
  simp [gate,size,size_leaf]

theorem size_recode (w f : Finite k m) : size (recode (gate w) f) ≤ 8 * size f := by
  induction f <;> simp only [recode,size,size_gate,size_leaf] <;> omega

theorem linear (f : Finite k m) : size (convert f) ≤ 8 * size f + 7 := by
  have h := size_recode f f
  simp only [convert,size,size_gate,size_leaf]
  omega


/-- Every winning instant can be shifted by precisely one round. -/
theorem bound_iff (f : Finite k m) (N : Nat) :
    (∃ τ : Stream m → Stream k, Causal τ ∧
      ∀ e, ∃ last, last ≤ N ∧ read (τ e) e last f 0) ↔
    (∃ σ : Stream m → Stream k, Strict σ ∧
      ∀ e, ∃ n, n ≤ N+1 ∧ read (σ e) e n (convert f) 0) := by
  constructor
  · rintro ⟨τ,c,win⟩
    let a : Fin k → Prop := fun _ => False
    refine ⟨postpone a τ,strict_postpone a c,?_⟩
    intro e
    obtain ⟨last,b,p⟩ := win e
    exact ⟨last+1,Nat.succ_le_succ b,(convert_iff ..).mpr p⟩
  · rintro ⟨σ,c,win⟩
    refine ⟨recover σ,causal_recover c,?_⟩
    intro e
    obtain ⟨n,b,p⟩ := win e
    obtain ⟨last,eq,q⟩ := (last_iff ..).mp p
    exact ⟨last,by omega,q⟩

/-- The stopping decision in the converted game needs no last reply. -/
theorem stops_before_reply (f : Finite k m) {σ : Stream m → Stream k} (s : Strict σ)
    (win : ∀ e, ∃ n, read (σ e) e n (convert f) 0) :
    ∃ (T : Stream m → Nat) (N : Nat),
      (∀ e, T e ≤ N ∧ read (σ e) e (T e) (convert f) 0 ∧
        ∀ i, i < T e → ¬read (σ e) e i (convert f) 0) ∧
      ∀ e w, Past e w (T e) → T e = T w := by
  obtain ⟨T,N,good,_⟩ := first_stop _ s win
  refine ⟨T,N,good,?_⟩
  have transfer (e w : Stream m) (p : Past e w (T e)) : T w ≤ T e := by
    have q := (good e).2.1
    obtain ⟨last,eq,_⟩ := (last_iff ..).mp q
    rw [eq] at p q ⊢
    have a : Agree e w last := fun _ b => p _ (Nat.lt_succ_of_le b)
    have b : ∀ i, i ≤ last → ∀ j, σ e (i+1) j ↔ σ w (i+1) j :=
      fun i h => s e w (i+1) fun _ u => p _ (Nat.lt_of_lt_of_le u (Nat.succ_le_succ h))
    exact Nat.le_of_not_gt fun lt => (good w).2.2 _ lt ((endpoints f b a).mp q)
  intro e w p
  have b := transfer e w p
  exact Nat.le_antisymm (transfer w e fun _ l j => (p _ (Nat.lt_of_lt_of_le l b) j).symm) b

open Blocks Integration Decision Singleton Repair
variable {I : Type}

theorem unsat [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    EnvFirst f ↔ ¬Tableau.Sat (embed I (encode (convert f))) := by
  rw [reduce,determined,sat_tree i,tree_iff]

theorem decide [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    Tableau.decideDTDS i (embed I (encode (convert f))) = false ↔ EnvFirst f :=
  (negative i _).trans (reduce f).symm

theorem original_iff (f : Finite k m) : Provable (sentence (convert f)) ↔ EnvFirst f :=
  (old_synthesis _).trans (reduce f).symm

theorem repaired_iff (f : Finite k m) : Repaired (sentence (convert f)) ↔ EnvFirst f :=
  (repaired_synthesis _).trans (reduce f).symm

theorem actual_size (I : Type) (f : Finite k m) :
    depth (encode (convert f)) = 2 ∧
    (Tableau.parts (embed I (encode (convert f)))).length + 1 = count (sentence (convert f)) ∧
    count (sentence (convert f)) ≤ (8 * size f + 7)*(k+25) + k*(k+3) + m*20 + 4*k + 121 := by
  obtain ⟨h,b⟩ := actual_bound I (convert f)
  have l := Nat.mul_le_mul_right (k+25) (linear f)
  exact ⟨depth_two _,h,by omega⟩

namespace Tests

theorem turn_order_matters :
    Realizable (convert TraceGame.Examples.matching) ∧ ¬Realizable TraceGame.Examples.matching :=
  ⟨(reduce _).mp TraceGame.Examples.current_reply_changes_game.1,
    TraceGame.Examples.current_reply_changes_game.2⟩

/-- For X true two rounds suffice, while a one-round prefix always fails. -/
theorem not_every_prefix (f : Finite k m) :
    EnvFirst (gate f) ∧ ¬∃ τ : Stream m → Stream k, ∀ e last, read (τ e) e last (gate f) 0 := by
  constructor
  · exact ⟨fun _ => Play.blank k,fun _ _ _ _ _ => Iff.rfl,
      fun _ => ⟨1,(read_gate ..).mpr (Nat.zero_lt_succ _)⟩⟩
  · rintro ⟨τ,p⟩
    exact Nat.lt_irrefl _ ((read_gate ..).mp (p (Play.blank m) 0))

/-- An extra environment bit at the artificial endpoint can fool either
    unguarded operator. The controller alphabet here is empty. -/
theorem unguarded_endpoint :
    ∃ e : Stream 1, let y := Play.blank 0
                   let p : Finite 0 1 := .reply 0
                   let g := Finite.neg p
                   read y e 1 (.next p) 0 ∧ ¬read y e 1 (convert (.next p)) 0 ∧
                   read y e 1 (.untilF g p) 0 ∧ ¬read y e 1 (convert (.untilF g p)) 0 := by
  let e : Stream 1 := fun i _ => i = 1
  refine ⟨e,?_⟩
  dsimp only
  have eq (f : Finite 0 1) : read (Play.blank 0) e 1 (convert f) 0 ↔
      read (dropFirst (Play.blank 0)) e 0 f 0 := convert_iff f _ _ 0
  rw [eq,eq]
  refine ⟨⟨Nat.zero_lt_succ _,rfl⟩,fun h => Nat.lt_irrefl _ h.1,
    ⟨1,Nat.zero_le _,Nat.le_refl _,rfl,?_⟩,?_⟩
  · intro i _ lt p
    change i = 1 at p
    omega
  · rintro ⟨i,_,le,p,_⟩
    change i = 1 at p
    omega
end Tests


/-- Positive future syntax with negation confined to letters. -/
inductive Co (k m : Nat) where
  | pos (a : Fin k ⊕ Fin m)
  | neg (a : Fin k ⊕ Fin m)
  | both (a b : Co k m)
  | either (a b : Co k m)
  | next (a : Co k m)
  | untilF (a b : Co k m)

namespace Co

def symbol : Fin k ⊕ Fin m → Finite k m
  | .inl j => .play j
  | .inr j => .reply j

def compile : Co k m → Finite k m
  | .pos a => symbol a
  | .neg a => .neg (symbol a)
  | .both a b => .conj (compile a) (compile b)
  | .either a b => .neg (.conj (.neg (compile a)) (.neg (compile b)))
  | .next a => .next (compile a)
  | .untilF a b => .untilF (compile a) (compile b)

def weight : Co k m → Nat
  | .pos _ | .neg _ => 1
  | .both a b | .either a b | .untilF a b => weight a + weight b + 1
  | .next a => weight a + 1

theorem symbol_size (a : Fin k ⊕ Fin m) : size (symbol a) = 1 := by
  cases a <;> rfl

theorem compile_size (a : Co k m) : size (compile a) ≤ 4 * weight a := by
  induction a <;> simp only [compile,size,weight,symbol_size] <;> omega

/-- Direct semantics on a nonempty finite word. In particular the next
    position must itself be an index of that word. -/
def holds {n : Nat} (word : Fin (n+1) → (Fin k ⊕ Fin m) → Prop) :
    Co k m → Fin (n+1) → Prop
  | .pos a, i => word i a
  | .neg a, i => ¬word i a
  | .both a b, i => holds word a i ∧ holds word b i
  | .either a b, i => holds word a i ∨ holds word b i
  | .next a, i => ∃ j, j.val = i.val+1 ∧ holds word a j
  | .untilF a b, i => ∃ j, i.val ≤ j.val ∧ holds word b j ∧
      ∀ r : Fin (n+1), i.val ≤ r.val → r.val < j.val → holds word a r

def pair (y : Stream k) (e : Stream m) (i : Nat) : Fin k ⊕ Fin m → Prop
  | .inl j => y i j
  | .inr j => e i j

def word (y : Stream k) (e : Stream m) (n : Nat) := fun i : Fin (n+1) => pair y e i.val

theorem either_iff (a b : Co k m) (y : Stream k) (e : Stream m) (n i : Nat) :
    read y e n (compile (.either a b)) i ↔
      read y e n (compile a) i ∨ read y e n (compile b) i := by
  simp only [compile,TraceGame.read]
  constructor
  · intro h
    by_cases p : read y e n (compile a) i
    · exact .inl p
    · exact .inr (Classical.byContradiction fun q => h ⟨p,q⟩)
  · intro h q
    exact h.elim q.1 q.2

theorem word_iff (a : Co k m) (y : Stream k) (e : Stream m) (n : Nat) (i : Fin (n+1)) :
    holds (word y e n) a i ↔ read y e n (compile a) i.val := by
  induction a generalizing i with
  | pos c | neg c => cases c <;> exact Iff.rfl
  | both a b ih jh => exact and_congr (ih i) (jh i)
  | either a b ih jh => exact (or_congr (ih i) (jh i)).trans (either_iff ..).symm
  | next a ih =>
    constructor
    · rintro ⟨j,eq,p⟩
      have h := (ih j).mp p
      rw [eq] at h
      exact ⟨by omega,h⟩
    · rintro ⟨lt,p⟩
      exact ⟨⟨i.val+1,Nat.lt_succ_of_le lt⟩,rfl,(ih _).mpr p⟩
  | untilF a b ih jh =>
    constructor
    · rintro ⟨j,l,p,q⟩
      refine ⟨j.val,l,Nat.le_of_lt_succ j.isLt,(jh _).mp p,?_⟩
      intro r u v
      let t : Fin (n+1) := ⟨r,Nat.lt_trans v j.isLt⟩
      exact (ih t).mp (q t u v)
    · rintro ⟨j,l,bnd,p,q⟩
      let t : Fin (n+1) := ⟨j,Nat.lt_succ_of_le bnd⟩
      exact ⟨t,l,(jh t).mpr p,fun r u v => (ih r).mpr (q _ u v)⟩

def finiteWin (a : Co k m) :=
  ∃ s : HistoryStrategy m k, ∀ e, ∃ n, holds (word (onStream s e) e n) a 0

theorem finite_iff (a : Co k m) : finiteWin a ↔ EnvFirst (compile a) := by
  rw [history_iff]
  exact exists_congr fun s => forall_congr' fun e => exists_congr fun n => word_iff a _ _ n 0

def infinite (y : Stream k) (e : Stream m) : Co k m → Nat → Prop
  | .pos a, i => pair y e i a
  | .neg a, i => ¬pair y e i a
  | .both a b, i => infinite y e a i ∧ infinite y e b i
  | .either a b, i => infinite y e a i ∨ infinite y e b i
  | .next a, i => infinite y e a (i+1)
  | .untilF a b, i => ∃ j, i ≤ j ∧ infinite y e b j ∧
      ∀ r, i ≤ r → r < j → infinite y e a r

theorem to_infinite (a : Co k m) (y : Stream k) (e : Stream m) (n i : Nat)
    (p : read y e n (compile a) i) : infinite y e a i := by
  induction a generalizing i with
  | pos c | neg c => cases c <;> exact p
  | both a b ih jh => exact ⟨ih _ p.1,jh _ p.2⟩
  | either a b ih jh => exact ((either_iff ..).mp p).imp (ih _) (jh _)
  | next a ih => exact ih _ p.2
  | untilF a b ih jh =>
    obtain ⟨j,l,_,r,s⟩ := p
    exact ⟨j,l,jh _ r,fun t u v => ih _ (s t u v)⟩

theorem common_bound {P : Nat → Nat → Prop} (i j : Nat)
    (h : ∀ r, i ≤ r → r < j → ∃ b, ∀ n, b ≤ n → P r n) :
    ∃ b, ∀ n, b ≤ n → ∀ r, i ≤ r → r < j → P r n := by
  induction j with
  | zero => exact ⟨0,fun _ _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ j ih =>
    obtain ⟨b,q⟩ := ih fun r u v => h r u (Nat.lt_succ_of_lt v)
    by_cases l : i ≤ j
    · obtain ⟨c,p⟩ := h j l (Nat.lt_succ_self _)
      refine ⟨max b c,?_⟩
      intro n bn r u v
      by_cases eq : r = j
      · subst r
        exact p n (by omega)
      · exact q n (by omega) r u (by omega)
    · exact ⟨0,fun _ _ _ u v => False.elim (l (Nat.le_trans u (Nat.le_of_lt_succ v)))⟩

theorem eventually_finite (a : Co k m) (y : Stream k) (e : Stream m) (i : Nat)
    (p : infinite y e a i) : ∃ b, ∀ n, b ≤ n → read y e n (compile a) i := by
  induction a generalizing i with
  | pos c | neg c => cases c <;> exact ⟨i,fun _ _ => p⟩
  | both a b ih jh =>
    obtain ⟨r,h⟩ := ih i p.1
    obtain ⟨s,q⟩ := jh i p.2
    exact ⟨max r s,fun n hn => ⟨h n (by omega),q n (by omega)⟩⟩
  | either a b ih jh =>
    cases p with
    | inl h =>
      obtain ⟨r,q⟩ := ih i h
      exact ⟨r,fun n hn => (either_iff ..).mpr (.inl (q n hn))⟩
    | inr h =>
      obtain ⟨r,q⟩ := jh i h
      exact ⟨r,fun n hn => (either_iff ..).mpr (.inr (q n hn))⟩
  | next a ih =>
    obtain ⟨r,h⟩ := ih (i+1) p
    exact ⟨max r (i+1),fun n hn => ⟨by omega,h n (by omega)⟩⟩
  | untilF a b ih jh =>
    obtain ⟨j,l,p,q⟩ := p
    obtain ⟨d,r⟩ := jh j p
    obtain ⟨c,s⟩ := common_bound (P := fun t n => read y e n (compile a) t) i j
      fun t u v => ih t (q t u v)
    exact ⟨max j (max c d),fun n hn => ⟨j,l,by omega,r n (by omega),s n (by omega)⟩⟩

def infiniteWin (a : Co k m) :=
  ∃ s : HistoryStrategy m k, ∀ e, infinite (onStream s e) e a 0

theorem infinite_iff (a : Co k m) : infiniteWin a ↔ finiteWin a := by
  rw [finite_iff,history_iff]
  refine exists_congr fun s => forall_congr' fun e => ⟨?_,?_⟩
  · intro p
    obtain ⟨b,q⟩ := eventually_finite a _ _ _ p
    exact ⟨b,q b (Nat.le_refl _)⟩
  · rintro ⟨n,p⟩
    exact to_infinite a _ _ n _ p

theorem lower_map [DecidableEq I] [Tableau.Enum I] (i : I) (a : Co k m) :
    infiniteWin a ↔ ¬Tableau.Sat (embed I (encode (convert (compile a)))) :=
  (infinite_iff a).trans ((finite_iff a).trans (unsat i _))

theorem lower_size (a : Co k m) :
    nodes (encode (convert (compile a))) ≤
      (32 * weight a + 7)*(k+25) + k*(k+3) + m*20 + 4*k + 120 := by
  have h := quadratic (convert (compile a))
  have b : size (convert (compile a)) ≤ 32 * weight a + 7 := by
    have l := linear (compile a)
    have r := compile_size a
    omega
  have c := Nat.mul_le_mul_right (k+25) b
  omega

end Co


/-
Specialization of the corridor game and the displayed formula in the
erratum to arXiv:2211.14913v2, PDF pp. 17–19. Height two, tile set {0,1},
both adjacency relations total. At every column the top belongs to Saboteur.
-/
namespace Corridor

abbrev Builder := (i : Nat) → (Fin i → Bool) → Bool

/-- With one column numbered 0 or several ending at j, Builder supplies
    the bottom of each column and Saboteur supplies the top. The full
    horizontal and vertical relations impose no further restrictions. -/
def tiled (z : Builder) (s : Nat → Bool) (j : Nat) : Prop :=
  z 0 (fun t => s t.val) = false ∧ s j = true

def wins : Prop := ∃ z : Builder, ∀ s : Nat → Bool, ∃ j, tiled z s j

theorem no_builder : ¬wins := by
  rintro ⟨z,h⟩
  obtain ⟨_,_,bad⟩ := h (fun _ => false)
  contradiction

/-- Bit 0 of the controller is its tile, bit 1 the row and bit 2 the turn.
    The environment has one tile bit and an interval-end bit. -/
def goal (y : Stream 3) (i : Nat) : Prop := y i 1 ∧ y i 0
def init (y : Stream 3) : Prop := ¬ y 0 0 ∧ ¬ y 0 1 ∧ ¬ y 0 2

def tick (y : Stream 3) (i : Nat) : Prop :=
  (y (i+1) 1 ↔ ¬ y i 1) ∧ (y i 2 ↔ ¬ y (i+1) 2)

def code (p : Prop) (t : Bool) := p ↔ t = true

theorem has_code (p : Prop) : ∃ t, code p t := by
  by_cases h : p
  · exact ⟨true,fun _ => rfl,fun _ => h⟩
  · exact ⟨false,fun q => False.elim (h q),fun q => by contradiction⟩

def vertical (y : Stream 3) (e : Stream 2) (i : Nat) : Prop :=
  ((y i 2 ∧ ¬ y i 1) → ∃ a b, code (e i 0) a ∧ code (y (i+1) 0) b) ∧
  ((¬ y i 2 ∧ ¬ y i 1) → ∃ a b, code (y i 0) a ∧ code (e (i+1) 0) b)

def played (y : Stream 3) (e : Stream 2) (i : Nat) (a : Bool) : Prop :=
  (y i 2 ∧ code (e i 0) a) ∨ (¬ y i 2 ∧ code (y i 0) a)

/-- Clause 5d. In the full relation any pair a,b is allowed. Positions are
    bounded by B, with B = True on the infinite trace. -/
def horizontalD (B : Nat → Prop) (y : Stream 3) (e : Stream 2) (i : Nat) : Prop :=
  ∃ a b, played y e i a ∧ ∃ j, i ≤ j ∧ B j ∧ played y e j b ∧
    (goal y j ∨ (B (j+1) ∧ e (j+1) 1))

/-- The other three horizontal disjuncts are left arbitrary. Even setting
    their disjunction to False does not prevent acceptance. -/
def printed (B : Nat → Prop) (other : Nat → Prop) (y : Stream 3) (e : Stream 2) : Prop :=
  init y ∧ ∃ j, B j ∧ goal y j ∧ ∀ i, i < j →
    B (i+1) ∧ tick y i ∧ (other i ∨ horizontalD B y e i) ∧ vertical y e i

/-- All three controller bits go from 0 to 1. In round 1 its own tile is
    inactive, but is the bit tested in the printed goal. -/
def dummy : HistoryStrategy 2 3 := fun i _ _ => i = 1

theorem accepted (e : Stream 2) (B other : Nat → Prop) (b : B 1) :
    printed B other (onStream dummy e) e := by
  refine ⟨by simp [init,onStream,dummy],
    1,b,⟨rfl,rfl⟩,?_⟩
  intro i hi
  have eq : i = 0 := by omega
  subst i
  obtain ⟨a,ha⟩ := has_code (onStream dummy e 0 0)
  obtain ⟨c,hc⟩ := has_code (e 1 0)
  have start : ¬onStream dummy e 0 2 := by intro h; cases h
  have turn : onStream dummy e 1 2 := rfl
  have step : tick (onStream dummy e) 0 := by simp [tick,onStream,dummy]
  refine ⟨b,step,.inr ?_,?_,?_⟩
  · exact ⟨a,c,.inr ⟨start,ha⟩,1,Nat.zero_le _,b,.inl ⟨turn,hc⟩,.inl ⟨rfl,rfl⟩⟩
  · exact fun p => False.elim (start p.1)
  · exact fun _ => ⟨a,c,ha,hc⟩

theorem false_positive :
    ¬wins ∧ ∃ s : HistoryStrategy 2 3, ∀ e other,
      printed (fun _ => True) other (onStream s e) e ∧
      printed (fun i => i ≤ 1) other (onStream s e) e := by
  exact ⟨no_builder,dummy,fun e other =>
    ⟨accepted e _ other trivial,accepted e _ other (Nat.le_refl _)⟩⟩

/-- On the all-zero environment the active tile at that top is indeed zero. -/
theorem idle_tile :
    let e := Play.blank 2
    let y := onStream dummy e
    goal y 1 ∧ played y e 1 false ∧ ¬ played y e 1 true := by
  simp [goal,played,code,onStream,dummy,Play.blank]

end Corridor

end Foundations.TurnOrder
