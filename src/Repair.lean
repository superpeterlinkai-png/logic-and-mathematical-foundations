import Singleton
import Agency

/- One-agent DTDS, keeping the two action operators primitive.
   Proof-theoretic elimination and the two-agent transfer in Singleton.md §5. -/
set_option autoImplicit false
namespace Foundations.Repair

open Singleton Singleton.F

/- The Boolean fragment of a Hilbert theory. A world decides every formula.
   Neither maximal extension nor propositional reasoning uses temporal completeness. -/

structure Point where
  v : F → Prop
  no : ∀ a, v (neg a) ↔ ¬v a
  both : ∀ a b, v (meet a b) ↔ v a ∧ v b

namespace Point
variable (w : Point)

theorem imp (a b : F) : w.v (arr a b) ↔ (w.v a → w.v b) := by
  rw [arr, w.no, w.both, w.no]
  exact ⟨fun p q => Classical.byContradiction fun n => p ⟨q,n⟩, fun p q => q.2 (p q.1)⟩

theorem either (a b : F) : w.v (joinF a b) ↔ w.v a ∨ w.v b := by
  rw [joinF, w.no, w.both, w.no, w.no]
  exact ⟨fun p => Classical.byContradiction fun q =>
    p ⟨fun h => q (.inl h), fun h => q (.inr h)⟩, fun p q => p.elim q.1 q.2⟩

theorem iffV (a b : F) : w.v (equivF a b) ↔ (w.v a ↔ w.v b) := by
  rw [equivF, w.both, w.imp, w.imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end Point

structure Theory where
  v : F → Prop
  base : ∀ {a}, Provable a → v a
  mp : ∀ {a b}, v a → v (arr a b) → v b

def original : Theory := ⟨Provable, fun p => p, Provable.mp⟩

structure World (T : Theory) extends Point where
  accepts : ∀ {a}, T.v a → v a

namespace World
variable {T : Theory} (w : World T)

theorem proof {a : F} (h : Provable a) : w.v a := w.accepts (T.base h)

theorem mp {a b : F} (ha : w.v a) (hab : w.v (arr a b)) : w.v b :=
  (w.imp a b).mp hab ha

theorem monotone (m : Op) {a b : F} (h : w.v (app m (arr a b))) :
    w.v (app m a) → w.v (app m b) :=
  fun p => w.mp p (w.mp h (w.proof (.dist m a b)))

end World

/- An elementary enumeration of the old syntax, needed for maximal extension. -/
def pair (a b : Nat) := (a+b)*(a+b) + a

theorem pair_lt {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  have k := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at k
  unfold pair
  omega

theorem pair_injective {a b c d : Nat} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have l : ¬a+b < c+d := fun h => Nat.ne_of_lt (pair_lt h) e
  have r : ¬c+d < a+b := fun h => Nat.ne_of_lt (pair_lt h) e.symm
  have s : a+b = c+d := by omega
  unfold pair at e
  rw [s] at e
  omega

def opCode : Op → Nat
  | .next => 0
  | .modal .box => 1
  | .modal .one => 2
  | .modal .joint => 3
  | .modal .ought => 4

theorem opCode_injective {m n : Op} (e : opCode m = opCode n) : m = n := by
  cases m <;> cases n <;> try rfl
  case modal.modal r s => cases r <;> cases s <;> first | rfl | contradiction
  all_goals rename_i r; cases r <;> contradiction

def code : F → Nat
  | .atom p => 5*p
  | .neg a => 5*code a + 1
  | .meet a b => 5*pair (code a) (code b) + 2
  | .app m a => 5*pair (opCode m) (code a) + 3
  | .untilF a b => 5*pair (code a) (code b) + 4

theorem code_injective (a z : F) : code a = code z → a = z := by
  induction a generalizing z with
  | atom n =>
    cases z <;> rw [code, code] <;> intro e <;> first | omega | exact congrArg atom (by omega)
  | neg a ih =>
    cases z <;> rw [code, code] <;> intro e <;> try omega
    exact congrArg neg (ih _ (by omega))
  | meet a b ih jh =>
    cases z <;> rw [code, code] <;> intro e <;> try omega
    rename_i x y
    have h := pair_injective (a := code a) (b := code b) (c := code x) (d := code y) (by omega)
    rw [ih x h.1, jh y h.2]
  | app m a ih =>
    cases z <;> rw [code,code] <;> intro e <;> try omega
    rename_i n x
    have h := pair_injective (a := opCode m) (b := code a) (c := opCode n) (d := code x) (by omega)
    rw [opCode_injective h.1, ih x h.2]
  | untilF a b ih jh =>
    cases z <;> rw [code, code] <;> intro e <;> try omega
    rename_i x y
    have h := pair_injective (a := code a) (b := code b) (c := code x) (d := code y) (by omega)
    rw [ih x h.1, jh y h.2]

open Classical in
noncomputable def item (n : Nat) : F :=
  if h : ∃ a, code a = n then Classical.choose h else atom 0

theorem listed (a : F) : item (code a) = a := by
  have h : ∃ b, code b = code a := ⟨a, rfl⟩
  rw [item, dif_pos h]
  exact code_injective _ _ (Classical.choose_spec h)

def bot := meet (atom 0) (neg (atom 0))

theorem false_at (w : Point) : ¬w.v bot := by
  rw [bot, w.both, w.no]
  exact fun h => h.2 h.1

namespace Theory
variable (T : Theory)

theorem pc {a : F} (h : ∀ w : Point, w.v a) : T.v a :=
  T.base (.pc a fun v n m => h ⟨v,n,m⟩)

def add (a : F) : Theory where
  v b := T.v (arr a b)
  base := by
    intro b h
    apply T.mp (T.base h)
    apply T.pc
    intro w
    rw [w.imp, w.imp]
    exact fun x _ => x
  mp := by
    intro x y hx hxy
    apply T.mp hxy
    apply T.mp hx
    apply T.pc
    intro w
    simp only [w.imp]
    exact fun p q r => q r (p r)

theorem here (a : F) : (T.add a).v a := by
  apply T.pc
  intro w
  rw [w.imp]
  exact id

theorem more (a : F) {b : F} (h : T.v b) : (T.add a).v b := by
  apply T.mp h
  apply T.pc
  intro w
  rw [w.imp,w.imp]
  exact fun p _ => p

def Consistent : Prop := ¬T.v bot

theorem assume_negative {a : F} (h : ¬T.v a) : (T.add (neg a)).Consistent := by
  intro bad
  apply h
  apply T.mp bad
  apply T.pc
  intro w
  change w.v (arr (arr (neg a) bot) a)
  rw [w.imp, w.imp, w.no]
  exact fun p => Classical.byContradiction fun n => false_at w (p n)

open Classical in
noncomputable def decideAt (a : F) := if T.v a then T else T.add (neg a)

theorem decide_more (a : F) {b : F} (h : T.v b) : (T.decideAt a).v b := by
  rw [decideAt]
  split
  · exact h
  · exact T.more _ h

theorem decides (a : F) : (T.decideAt a).v a ∨ (T.decideAt a).v (neg a) := by
  rw [decideAt]
  split
  · exact .inl ‹_›
  · exact .inr (T.here _)

theorem consistent_step (a : F) (h : T.Consistent) : (T.decideAt a).Consistent := by
  rw [decideAt]
  split
  · exact h
  · exact T.assume_negative ‹_›

noncomputable def chain : Nat → Theory
  | 0 => T
  | n+1 => (chain n).decideAt (item n)

theorem chain_more {a : F} {n m : Nat} (e : n ≤ m) (p : (T.chain n).v a) :
    (T.chain m).v a := by
  induction e with
  | refl => exact p
  | step _ ih => exact decide_more _ _ ih

theorem chain_ok (c : T.Consistent) (n : Nat) : (T.chain n).Consistent := by
  induction n with
  | zero => exact c
  | succ n ih => exact consistent_step _ _ ih

def closure : Theory where
  v a := ∃ n, (T.chain n).v a
  base := fun h => ⟨0,T.base h⟩
  mp := by
    rintro a b ⟨n,p⟩ ⟨m,q⟩
    exact ⟨max n m,(T.chain (max n m)).mp (T.chain_more (Nat.le_max_left _ _) p)
      (T.chain_more (Nat.le_max_right _ _) q)⟩

theorem decides_all (a : F) : T.closure.v a ∨ T.closure.v (neg a) := by
  have p := (T.chain (code a)).decides (item (code a))
  have h : (T.chain (code a + 1)).v a ∨ (T.chain (code a + 1)).v (neg a) := by
    rw [chain, listed]
    rw [listed] at p
    exact p
  exact h.imp (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩)

theorem and_closed (a b : F) : T.v (meet a b) ↔ T.v a ∧ T.v b := by
  constructor
  · intro h
    constructor
    · apply T.mp h
      apply T.pc
      intro w
      rw [w.imp,w.both]
      exact And.left
    · apply T.mp h
      apply T.pc
      intro w
      rw [w.imp,w.both]
      exact And.right
  · rintro ⟨p,q⟩
    apply T.mp q
    apply T.mp p
    apply T.pc
    intro w
    rw [w.imp,w.imp,w.both]
    exact And.intro

theorem neg_closed (c : T.Consistent) (a : F) :
    T.closure.v (neg a) ↔ ¬T.closure.v a := by
  constructor
  · intro h p
    have bad : T.closure.v bot := by
      apply T.closure.mp h
      apply T.closure.mp p
      apply T.closure.pc
      intro w
      rw [w.imp,w.imp,w.no]
      exact fun q n => False.elim (n q)
    obtain ⟨n,x⟩ := bad
    exact T.chain_ok c n x
  · exact fun h => (T.decides_all a).resolve_left h

theorem counterpoint {a : F} (na : ¬T.v a) : ∃ w : World T, ¬ w.v a := by
  let S := T.add (neg a)
  have c : S.Consistent := T.assume_negative na
  let w : World T :=
    { v := S.closure.v, no := S.neg_closed c, both := S.closure.and_closed
      accepts := fun p => ⟨0,T.more _ p⟩ }
  exact ⟨w,(w.no a).mp ⟨0,T.here _⟩⟩

theorem all {a : F} (h : ∀ w : World T, w.v a) : T.v a := by
  apply Classical.byContradiction
  intro n
  obtain ⟨w,nw⟩ := T.counterpoint n
  exact nw (h w)

end Theory


def Normal (T : Theory) : Prop := ∀ m {a}, T.v a → T.v (app m a)
theorem original_normal : Normal original := fun m _ p => Provable.nec m p

namespace World
variable {T : Theory} (w : World T)

/-- The local assumptions of a modal successor form a propositional theory. -/
def inner (m : Op) : Theory where
  v a := w.v (app m a)
  base := fun p => w.proof (.nec m p)
  mp := fun p q => w.monotone m q p

def link (m : Rel) (z : World T) : Prop :=
  ∀ a, w.v (atR m a) → z.v a

theorem modal (norm : Normal T) (m : Rel) (a : F) :
    w.v (atR m a) ↔ ∀ z : World T, w.link m z → z.v a := by
  constructor
  · exact fun h _ e => e a h
  · intro every
    apply (w.inner (.modal m)).all
    intro y
    let z : World T :=
      { toPoint := y.toPoint
        accepts := fun h => y.accepts (w.accepts (norm (.modal m) h)) }
    exact every z (fun _ h => y.accepts h)

theorem possible (norm : Normal T) (m : Rel) (a : F) :
    w.v (neg (atR m (neg a))) ↔ ∃ z : World T, w.link m z ∧ z.v a := by
  rw [w.no, w.modal norm]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun n => h fun z e => (z.no _).mpr fun p => n ⟨z,e,p⟩
  · rintro ⟨z,e,p⟩ h
    exact (z.no _).mp (h z e) p

theorem s5 (m : Rel) (hm : m ≠ .ought) :
    Equivalence (fun x y : World T => x.link m y) := by
  refine ⟨fun x a p => x.mp p (x.proof (.refl m hm a)), ?_, ?_⟩
  · intro x y xy a h
    apply Classical.byContradiction
    intro n
    have noM := (x.no _).mpr (show ¬x.v (atR m a) from
      fun p => n (x.mp p (x.proof (.refl m hm a))))
    exact (y.no _).mp (xy _ (x.mp noM (x.proof (.five m hm a)))) h
  · exact fun {x _ _} xy yz a p => yz a (xy _ (x.mp p (x.proof (.four m hm a))))

theorem xneg (a : F) : w.v (X (neg a)) ↔ ¬ w.v (X a) := by
  have f := (w.iffV _ _).mp (w.proof (.xfunc a))
  rw [w.no] at f
  exact ⟨fun n p => f.mp p n, fun h => Classical.byContradiction fun n => h (f.mpr n)⟩

def shift (norm : Normal T) : World T where
  v a := w.v (X a)
  no := w.xneg
  both := (w.inner .next).and_closed
  accepts := fun h => w.accepts (norm .next h)

theorem until_next (a b : F) :
    w.v (untilF a b) ↔ w.v a ∨ (w.v b ∧ w.v (X (untilF a b))) := by
  have f := (w.iffV _ _).mp (w.proof (.ufix a b))
  rw [w.either,w.both] at f
  exact f

end World

/-- Exactly the old proofs plus the missing scheme, closed again under every rule. -/
inductive Repaired : F → Prop where
  | old {a} : Provable a → Repaired a
  | rev (a) : Repaired (Singleton.reverse a)
  | mp {a b} : Repaired a → Repaired (arr a b) → Repaired b
  | nec (m) {a} : Repaired a → Repaired (app m a)
  | uind {c a} (b) : Repaired (arr c (meet (neg a) (X c))) →
      Repaired (arr c (neg (untilF a b)))

def fixed : Theory := ⟨Repaired, Repaired.old, Repaired.mp⟩
theorem fixed_normal : Normal fixed := fun m _ p => Repaired.nec m p

def ExactValid (a : F) : Prop := ∀ (H : Type) (s : Auxiliary H), Exact s → Valid s a

theorem repaired_sound {a : F} (p : Repaired a) : ExactValid a := by
  intro H s ex
  induction p with
  | old h => exact sound s h
  | rev b => exact reverse_valid s ex b
  | mp _ _ p q => exact fun v t h => (arrow s v t h _ _).mp (q v t h) (p v t h)
  | nec m _ ih =>
    cases m with
    | next => exact fun v t h => ih v (t+1) h
    | modal _ => exact fun v t _ k _ => ih v t k
  | uind b _ ih => exact until_induction s _ b _ ih

def reduceRel : Rel → Rel
  | .joint => .one
  | r => r

def reduceOp : Op → Op
  | .modal r => .modal (reduceRel r)
  | .next => .next

def erase : F → F
  | .atom p => atom p
  | .neg a => neg (erase a)
  | .meet a b => meet (erase a) (erase b)
  | .app m a => app (reduceOp m) (erase a)
  | .untilF a b => untilF (erase a) (erase b)

theorem erase_twice (a : F) : erase (erase a) = erase a := by
  induction a with
  | app m a ih =>
    have e : reduceOp (reduceOp m) = reduceOp m := by
      cases m with
      | next => rfl
      | modal r => cases r <;> rfl
    rw [erase,erase,e,ih]
  | _ => simp only [erase, *]

theorem identity_arrow (a : F) : Provable (arr a a) := by
  apply original.pc
  intro w
  rw [w.imp]
  exact id

theorem derived_a4 (a : F) : Provable (arr (atR .one (X a)) (X (atR .box a))) := by
  apply original.all
  intro w
  rw [w.imp]
  exact fun p => w.mp (w.mp p (w.proof (.a3 _))) (w.proof (.a4 _))

theorem still_s5 {m : Rel} (hm : m ≠ .ought) : reduceRel m ≠ .ought := by
  cases m <;> first | contradiction | intro h; contradiction

theorem erase_proof {a : F} (p : Provable a) : Provable (erase a) := by
  induction p with
  | pc a h =>
    exact .pc _ fun v n j => h (fun b => v (erase b))
      (fun _ => n _) (fun _ _ => j _ _)
  | dist m a b => exact .dist (reduceOp m) (erase a) (erase b)
  | refl _ h _ => exact .refl _ (still_s5 h) _
  | four _ h _ => exact .four _ (still_s5 h) _
  | five _ h _ => exact .five _ (still_s5 h) _
  | a1 _ => exact .a1 _
  | a2 _ => exact .a2 _
  | a3 _ => exact identity_arrow _
  | a4 _ => exact derived_a4 _
  | a5 _ => exact .a5 _
  | a6 _ => exact .a6 _
  | a7 _ => exact .a7 _
  | a8 _ => exact .a8 _
  | xfunc _ => exact .xfunc _
  | ufix _ _ => exact .ufix _ _
  | uind b _ ih => exact .uind (erase b) ih
  | mp _ _ p q => exact .mp p q
  | nec m _ p => exact .nec (reduceOp m) p

theorem erase_repaired {a : F} (p : Repaired a) : Provable (erase a) := by
  induction p with
  | old q => exact erase_proof q
  | rev _ => exact identity_arrow _
  | mp _ _ p q => exact .mp p q
  | nec m _ q => exact .nec (reduceOp m) q
  | uind b _ ih => exact .uind (erase b) ih

/-- The difference of the two until formulae would perpetually exclude the first
    goal. The argument needs only forward implications on the goal and guard. -/
theorem until_mono {T : Theory} (norm : Normal T)
    (ind : ∀ {c a} (b : F), T.v (arr c (meet (neg a) (X c))) →
      T.v (arr c (neg (untilF a b))))
    {a b d e : F} (pa : T.v (arr a d)) (pb : T.v (arr b e)) :
    T.v (arr (untilF a b) (untilF d e)) := by
  let u := untilF a b
  let z := untilF d e
  let c := meet u (neg z)
  have step : T.v (arr c (meet (neg a) (X c))) := by
    apply T.all
    intro w
    rw [w.imp,w.both _ (X c),w.no a]
    intro h
    obtain ⟨hu,hz⟩ := (w.both _ _).mp h
    have nz := (w.no z).mp hz
    have na : ¬ w.v a := fun p =>
      nz ((w.until_next d e).mpr (.inl (w.mp p (w.accepts pa))))
    obtain ⟨hb,xu⟩ := ((w.until_next a b).mp hu).resolve_left na
    have ne : ¬ w.v (X z) := fun p =>
      nz ((w.until_next d e).mpr (.inr ⟨w.mp hb (w.accepts pb),p⟩))
    exact ⟨na,((w.shift norm).both _ _).mpr ⟨xu,(w.xneg _).mpr ne⟩⟩
  have inv := ind b step
  apply T.all
  intro w
  rw [w.imp]
  intro p
  apply Classical.byContradiction
  intro q
  have bad : w.v c := (w.both _ _).mpr ⟨p,(w.no _).mpr q⟩
  exact (w.no _).mp (w.mp bad (w.accepts inv)) p

theorem until_congr {a b d e : F} (pa : Repaired (equivF a d))
    (pb : Repaired (equivF b e)) :
    Repaired (equivF (untilF a b) (untilF d e)) := by
  obtain ⟨ax,ay⟩ := (fixed.and_closed _ _).mp pa
  obtain ⟨bx,by'⟩ := (fixed.and_closed _ _).mp pb
  exact (fixed.and_closed _ _).mpr
    ⟨until_mono fixed_normal Repaired.uind ax bx,
     until_mono fixed_normal Repaired.uind ay by'⟩

theorem equivalence (a : F) : Repaired (equivF a (erase a)) := by
  induction a with
  | atom n =>
    exact (fixed.and_closed _ _).mpr ⟨fixed.base (identity_arrow _),fixed.base (identity_arrow _)⟩
  | neg a ih =>
    apply fixed.all
    intro w
    rw [w.iffV,erase,w.no,w.no]
    exact not_congr ((w.iffV _ _).mp (w.accepts ih))
  | meet a b ih jh =>
    apply fixed.all
    intro w
    rw [w.iffV,erase,w.both,w.both]
    exact and_congr ((w.iffV _ _).mp (w.accepts ih)) ((w.iffV _ _).mp (w.accepts jh))
  | app m a ih =>
    obtain ⟨f,g⟩ := (fixed.and_closed _ _).mp ih
    apply fixed.all
    intro w
    rw [w.iffV,erase]
    have same : w.v (app m a) ↔ w.v (app m (erase a)) :=
      ⟨w.monotone _ (w.accepts (fixed_normal m f)),w.monotone _ (w.accepts (fixed_normal m g))⟩
    refine same.trans ?_
    cases m with
    | next => exact Iff.rfl
    | modal r =>
      cases r with
      | joint =>
        exact ⟨fun p => w.mp p (w.accepts (Repaired.rev _)),
          fun p => w.mp p (w.proof (.a3 _))⟩
      | _ => exact Iff.rfl
  | untilF _ _ ih jh => exact until_congr ih jh

theorem elimination (a : F) : Repaired a ↔ Provable (erase a) := by
  refine ⟨erase_repaired, ?_⟩
  intro p
  exact Repaired.mp (.old p) ((fixed.and_closed _ _).mp (equivalence a)).2

theorem conservative {a : F} (unchanged : erase a = a) : Repaired a ↔ Provable a := by
  rw [elimination,unchanged]

theorem strict_extension : Repaired theta ∧ ¬ Provable theta :=
  ⟨.rev _,unprovable⟩


/- Two agents. false is the first agent, true the second.
   The grand-coalition symbol remains distinct from both individual symbols. -/
namespace Pair

abbrev Form := Agency.Formula Bool
abbrev Mode := Agency.Mode Bool
def mbox := Agency.Formula.modal (Agency.Mode.box : Mode)
def act (i : Bool) := Agency.Formula.modal (Agency.Mode.stit i)
def joint := Agency.Formula.modal (Agency.Mode.grand : Mode)
def duty (i : Bool) := Agency.Formula.modal (Agency.Mode.ought i)
def imp (a b : Form) := Agency.Formula.neg (.both a (.neg b))
def either (a b : Form) := Agency.Formula.neg (.both (.neg a) (.neg b))
def iffF (a b : Form) := Agency.Formula.both (imp a b) (imp b a)
def pos (a : Form) := Agency.Formula.neg (mbox (.neg a))

def taut (a : Form) : Prop :=
  ∀ v : Form → Prop, (∀ b, v (.neg b) ↔ ¬v b) →
    (∀ b c, v (.both b c) ↔ v b ∧ v c) → v a

def s5 : Mode → Prop
  | .ought _ => False
  | _ => True

/-- Definition 5 instantiated at exactly two agents. -/
inductive Theorem2 : Form → Prop where
  | pc (a : Form) : taut a → Theorem2 a
  | dist (m : Mode) (a b : Form) :
      Theorem2 (imp (.modal m (imp a b)) (imp (.modal m a) (.modal m b)))
  | nextK (a b : Form) : Theorem2 (imp (.next (imp a b)) (imp (.next a) (.next b)))
  | refl (m : Mode) (hm : s5 m) (a : Form) : Theorem2 (imp (.modal m a) a)
  | four (m : Mode) (hm : s5 m) (a : Form) :
      Theorem2 (imp (.modal m a) (.modal m (.modal m a)))
  | five (m : Mode) (hm : s5 m) (a : Form) :
      Theorem2 (imp (.neg (.modal m a)) (.modal m (.neg (.modal m a))))
  | a1 (i) (a : Form) : Theorem2 (imp (mbox a) (act i a))
  | a2 (a b : Form) : Theorem2 (imp (.both (pos (act false a)) (pos (act true b)))
      (pos (.both (act false a) (act true b))))
  | a3 (a b : Form) : Theorem2 (imp (.both (act false a) (act true b)) (joint (.both a b)))
  | a4 (a : Form) : Theorem2 (imp (joint (.next a)) (.next (mbox a)))
  | a5 (i) (a : Form) : Theorem2 (imp (mbox a) (duty i a))
  | a6 (i) (a : Form) : Theorem2 (imp (duty i a) (.neg (duty i (.neg a))))
  | a7 (i) (a : Form) : Theorem2 (imp (duty i a) (duty i (act i a)))
  | a8 (i) (a : Form) : Theorem2 (imp (duty i a) (mbox (duty i a)))
  | xfunc (a : Form) : Theorem2 (iffF (.next a) (.neg (.next (.neg a))))
  | ufix (a b : Form) :
      Theorem2 (iffF (.untilF a b) (either a (.both b (.next (.untilF a b)))))
  | uind {c a : Form} (b : Form) :
      Theorem2 (imp c (.both (.neg a) (.next c))) → Theorem2 (imp c (.neg (.untilF a b)))
  | mp {a b : Form} : Theorem2 a → Theorem2 (imp a b) → Theorem2 b
  | nec (m : Mode) {a : Form} : Theorem2 a → Theorem2 (.modal m a)
  | necX {a : Form} : Theorem2 a → Theorem2 (.next a)

def upMode : Rel → Mode
  | .box => .box
  | .one => .stit false
  | .joint => .stit false
  | .ought => .ought false

def downMode : Mode → Rel
  | .box => .box
  | .stit false => .one
  | .stit true => .box
  | .grand => .one
  | .ought false => .ought
  | .ought true => .box

def up : F → Form
  | .atom p => .atom p
  | .neg a => .neg (up a)
  | .meet a b => .both (up a) (up b)
  | .app .next a => .next (up a)
  | .app (.modal m) a => .modal (upMode m) (up a)
  | .untilF a b => .untilF (up a) (up b)

def down : Form → F
  | .atom p => .atom p
  | .neg a => .neg (down a)
  | .both a b => .meet (down a) (down b)
  | .next a => X (down a)
  | .modal m a => atR (downMode m) (down a)
  | .untilF a b => .untilF (down a) (down b)

theorem round_trip (a : F) : down (up a) = erase a := by
  induction a with
  | app m a ih =>
    cases m with
    | next => rw [up,down,erase,ih]; rfl
    | modal m => rw [up,down,erase,ih]; cases m <;> rfl
  | _ => simp only [erase,up,down, *]

theorem up_erase (a : F) : up (erase a) = up a := by
  induction a with
  | app m a ih =>
    cases m with
    | next => simp only [erase,reduceOp,up,ih]
    | modal m => simp only [erase,reduceOp,up,ih]; cases m <;> rfl
  | _ => simp only [erase,up, *]

theorem down_s5 {m : Mode} (e : s5 m) : downMode m ≠ .ought := by
  cases m with
  | ought _ => exact False.elim e
  | stit i => cases i <;> intro h <;> contradiction
  | _ => intro h; contradiction

/-- A2 after sending the second action to historical necessity. -/
theorem reduced_independence (a b : F) :
    Provable (arr (meet (dia (atR .one a)) (dia (atR .box b)))
      (dia (meet (atR .one a) (atR .box b)))) := by
  apply original.all
  intro w
  rw [w.imp,w.both]
  rintro ⟨p,q⟩
  obtain ⟨x,hx,xa⟩ := (w.possible original_normal .box _).mp p
  obtain ⟨y,hy,yb⟩ := (w.possible original_normal .box _).mp q
  have rel := World.s5 (T := original) .box (by intro h; contradiction)
  have step : y.link .box x := rel.trans (rel.symm hy) hx
  have xb := step _ (y.mp yb (y.proof (.four .box (by intro h; contradiction) b)))
  exact (w.possible original_normal .box _).mpr ⟨x,hx,(x.both _ _).mpr ⟨xa,xb⟩⟩

theorem reduced_joint (a b : F) :
    Provable (arr (meet (atR .one a) (atR .box b)) (atR .one (meet a b))) := by
  apply original.all
  intro w
  rw [w.imp,w.both]
  rintro ⟨p,q⟩
  exact ((w.inner (.modal .one)).and_closed _ _).mpr ⟨p,w.mp q (w.proof (.a1 _))⟩

theorem reduced_serial (a : F) : Provable (arr (atR .box a) (neg (atR .box (neg a)))) := by
  apply original.all
  intro w
  rw [w.imp,w.no]
  have r (b : F) := w.proof (.refl .box (by intro h; contradiction) b)
  exact fun p q => (w.no _).mp (w.mp q (r _)) (w.mp p (r _))

theorem proof_down {a : Form} (p : Theorem2 a) : Provable (down a) := by
  induction p with
  | pc _ h =>
    exact .pc _ fun v n j => h (fun b => v (down b)) (fun _ => n _) (fun _ _ => j _ _)
  | dist m a b => exact .dist (.modal (downMode m)) (down a) (down b)
  | nextK a b => exact .dist .next (down a) (down b)
  | refl _ h _ => exact .refl _ (down_s5 h) _
  | four _ h _ => exact .four _ (down_s5 h) _
  | five _ h _ => exact .five _ (down_s5 h) _
  | a1 i _ => cases i with
    | false => exact .a1 _
    | true => exact identity_arrow _
  | a2 _ _ => exact reduced_independence _ _
  | a3 _ _ => exact reduced_joint _ _
  | a4 _ => exact derived_a4 _
  | a5 i _ => cases i with
    | false => exact .a5 _
    | true => exact identity_arrow _
  | a6 i _ => cases i with
    | false => exact .a6 _
    | true => exact reduced_serial _
  | a7 i _ => cases i with
    | false => exact .a7 _
    | true => exact .four .box (by intro h; contradiction) _
  | a8 i _ => cases i with
    | false => exact .a8 _
    | true => exact .four .box (by intro h; contradiction) _
  | xfunc _ => exact .xfunc _
  | ufix _ _ => exact .ufix _ _
  | uind b _ ih => exact .uind (down b) ih
  | mp _ _ p q => exact .mp p q
  | nec m _ p => exact .nec (.modal (downMode m)) p
  | necX _ p => exact .nec .next p

theorem imp_value (v : Form → Prop) (n : ∀ a, v (.neg a) ↔ ¬v a)
    (j : ∀ a b, v (.both a b) ↔ v a ∧ v b) (a b : Form) :
    v (imp a b) ↔ (v a → v b) := by
  rw [imp,n,j,n]
  exact ⟨fun p q => Classical.byContradiction fun h => p ⟨q,h⟩, fun p q => q.2 (p q.1)⟩

theorem self (a : Form) : Theorem2 (imp a a) :=
  .pc _ fun v n j => (imp_value v n j _ _).mpr id

theorem compose {a b c : Form} (h : Theorem2 (imp a b)) (k : Theorem2 (imp b c)) :
    Theorem2 (imp a c) := by
  apply Theorem2.mp k
  apply Theorem2.mp h
  apply Theorem2.pc
  intro v n j
  simp only [imp_value v n j]
  exact fun p q r => q (p r)

/-- A two-agent proof that a guarantee by agent one is a joint guarantee. -/
theorem first_joint (a : Form) : Theorem2 (imp (act false a) (joint a)) := by
  let b := imp a a
  have lift : Theorem2 (imp (act false a) (.both (act false a) (act true b))) := by
    apply Theorem2.mp (Theorem2.nec (.stit true) (self a))
    apply Theorem2.pc
    intro v n j
    rw [imp_value v n j,imp_value v n j,j]
    exact fun p q => ⟨q,p⟩
  have forget : Theorem2 (imp (.both a b) a) := by
    apply Theorem2.pc
    intro v n j
    rw [imp_value v n j,j]
    exact And.left
  have jointForget := Theorem2.mp (Theorem2.nec .grand forget) (.dist .grand _ _)
  exact compose (compose lift (.a3 a b)) jointForget

theorem up_s5 {m : Rel} (h : m ≠ .ought) : s5 (upMode m) := by
  cases m <;> first | exact True.intro | contradiction

theorem proof_up {a : F} (p : Provable a) : Theorem2 (up a) := by
  induction p with
  | pc _ h =>
    exact .pc _ fun v n j => h (fun b => v (up b)) (fun _ => n _) (fun _ _ => j _ _)
  | dist m a b => cases m with
    | modal r => exact .dist (upMode r) (up a) (up b)
    | next => exact .nextK _ _
  | refl _ h _ => exact .refl _ (up_s5 h) _
  | four _ h _ => exact .four _ (up_s5 h) _
  | five _ h _ => exact .five _ (up_s5 h) _
  | a1 _ => exact .a1 false _
  | a2 _ => exact self _
  | a3 _ => exact self _
  | a4 a => exact compose (first_joint (.next (up a))) (.a4 _)
  | a5 _ => exact .a5 false _
  | a6 _ => exact .a6 false _
  | a7 _ => exact .a7 false _
  | a8 _ => exact .a8 false _
  | xfunc _ => exact .xfunc _
  | ufix _ _ => exact .ufix _ _
  | uind b _ ih => exact .uind (up b) ih
  | mp _ _ p q => exact .mp p q
  | nec m _ p => cases m with
    | modal r => exact .nec (upMode r) p
    | next => exact .necX p

theorem proof_iff (a : F) : Repaired a ↔ Theorem2 (up a) := by
  rw [elimination]
  constructor
  · intro p
    have q := proof_up p
    rw [up_erase] at q
    exact q
  · intro p
    have q := proof_down p
    rw [round_trip] at q
    exact q


/-- Definitions 3 and 4. D2 is written using one representative per agent.
    Relations are confined to a single time coordinate. -/
structure Frame (H : Type) where
  inhabited : Nonempty H
  r : Mode → Nat → H → H → Prop
  eqv : ∀ m, s5 m → ∀ t, Equivalence (r m t)
  d1 : ∀ i t h k, r (.stit i) t h k → r .box t h k
  d2 : ∀ t h k u, r .box t h k → r .box t h u →
    ∃ y, r (.stit false) t k y ∧ r (.stit true) t u y
  d3 : ∀ t h k, r .grand t h k ↔ r (.stit false) t h k ∧ r (.stit true) t h k
  d4 : ∀ t h k, r .box (t+1) h k → r .grand t h k
  d5 : ∀ i t h k, r (.ought i) t h k → r .box t h k
  d6 : ∀ i t h, ∃ k, r (.ought i) t h k
  d7 : ∀ i t h k u, r (.ought i) t h k → r (.stit i) t k u → r (.ought i) t h u
  d8 : ∀ i t h k u, r .box t h k → r (.ought i) t k u → r (.ought i) t h u

variable {H : Type} (d : Frame H) (s : Auxiliary H)

def holds (v : Val H) : Form → Nat → H → Prop
  | .atom p => v p
  | .neg a => fun t h => ¬holds v a t h
  | .both a b => fun t h => holds v a t h ∧ holds v b t h
  | .modal m a => fun t h => ∀ k, d.r m t h k → holds v a t k
  | .next a => fun t h => holds v a (t+1) h
  | .untilF a b => fun t h =>
      ∃ u, t ≤ u ∧ holds v a u h ∧ ∀ j, t ≤ j → j < u → holds v b j h

def Valid2 (a : Form) : Prop := ∀ (K : Type) (b : Frame K) v t h, holds b v a t h

def reduct : Auxiliary H where
  inhabited := d.inhabited
  r m := d.r (upMode m)
  eqv := fun _ hm => d.eqv _ (up_s5 hm)
  d1 := d.d1 false
  d2 := fun t _ k p => ⟨k,p,(d.eqv (.stit false) True.intro t).refl k⟩
  d3sub := fun _ _ _ p => p
  d4 := fun t h k p => ((d.d3 t h k).mp (d.d4 t h k p)).1
  d5 := d.d5 false
  d6 := d.d6 false
  d7 := d.d7 false
  d8 := d.d8 false

theorem reduct_exact : Exact (reduct d) := fun _ _ _ p => p

/-- Agent two has one permitted action at every moment. This interprets all
    two-agent formulae, including those outside the image of up. -/
def expand : Frame H where
  inhabited := s.inhabited
  r m := s.r (downMode m)
  eqv := fun _ hm => s.eqv _ (down_s5 hm)
  d1 := by
    intro i
    cases i with
    | false => exact s.d1
    | true => exact fun _ _ _ p => p
  d2 := by
    intro t h k u hk hu
    have eq := s.eqv .box (by intro e; contradiction) t
    exact ⟨k,(s.eqv .one (by intro e; contradiction) t).refl k,eq.trans (eq.symm hu) hk⟩
  d3 := fun t h k => ⟨fun p => ⟨p,s.d1 t h k p⟩,And.left⟩
  d4 := fun t h k p => s.d3sub t h k (s.d4 t h k p)
  d5 := by
    intro i
    cases i with
    | false => exact s.d5
    | true => exact fun _ _ _ p => p
  d6 := by
    intro i
    cases i with
    | false => exact s.d6
    | true => exact fun t h => ⟨h,(s.eqv .box (by intro e; contradiction) t).refl h⟩
  d7 := by
    intro i
    cases i with
    | false => exact s.d7
    | true => exact fun t _ _ _ p q => (s.eqv .box (by intro e; contradiction) t).trans p q
  d8 := by
    intro i
    cases i with
    | false => exact s.d8
    | true => exact fun t _ _ _ p q => (s.eqv .box (by intro e; contradiction) t).trans p q

theorem eval_up (v : Val H) (a : F) (t : Nat) (h : H) :
    holds d v (up a) t h ↔ eval (reduct d) v a t h := by
  induction a generalizing t h with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih t h)
  | meet _ _ ih jh => exact and_congr (ih t h) (jh t h)
  | app m _ ih =>
    cases m with
    | next => exact ih (t+1) h
    | modal _ =>
      exact ⟨fun p k e => (ih t k).mp (p k e),fun p k e => (ih t k).mpr (p k e)⟩
  | untilF _ _ ih jh =>
    constructor
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(ih u h).mp p,fun j l r => (jh j h).mp (q j l r)⟩
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(ih u h).mpr p,fun j l r => (jh j h).mpr (q j l r)⟩

theorem eval_down (v : Val H) (a : Form) (t : Nat) (h : H) :
    holds (expand s) v a t h ↔ eval s v (down a) t h := by
  induction a generalizing t h with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih t h)
  | both _ _ ih jh => exact and_congr (ih t h) (jh t h)
  | next _ ih => exact ih (t+1) h
  | modal _ _ ih =>
    exact ⟨fun p k e => (ih t k).mp (p k e),fun p k e => (ih t k).mpr (p k e)⟩
  | untilF _ _ ih jh =>
    constructor
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(ih u h).mp p,fun j l r => (jh j h).mp (q j l r)⟩
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(ih u h).mpr p,fun j l r => (jh j h).mpr (q j l r)⟩

theorem eval_erased (ex : Exact s) (v : Val H) (a : F) (t : Nat) (h : H) :
    eval s v a t h ↔ eval s v (erase a) t h :=
  (equiv_eval s v t h _ _).mp (repaired_sound (equivalence a) H s ex v t h)

theorem valid_iff (a : F) : ExactValid a ↔ Valid2 (up a) := by
  constructor
  · intro p K b v t h
    exact (eval_up b v a t h).mpr (p K _ (reduct_exact b) v t h)
  · intro p K b ex v t h
    have h' := (eval_down b v (up a) t h).mp (p K (expand b) v t h)
    rw [round_trip] at h'
    exact (eval_erased b ex v a t h).mpr h'

theorem erase_valid_iff (a : F) :
    ExactValid a ↔ ∀ (K : Type) (b : Auxiliary K), Valid b (erase a) := by
  constructor
  · intro p K b v t h
    rw [← round_trip]
    exact (eval_down b v (up a) t h).mp ((valid_iff a).mp p K (expand b) v t h)
  · intro p K b ex v t h
    exact (eval_erased b ex v a t h).mpr (p K b v t h)

/-- Relative sufficiency of exactly the indicated part of the two-agent result. -/
theorem relative_complete (twoComplete : ∀ a, Valid2 (up a) → Theorem2 (up a))
    (a : F) : ExactValid a ↔ Repaired a :=
  ⟨fun p => (proof_iff a).mpr (twoComplete a ((valid_iff a).mp p)),repaired_sound⟩

theorem from_pair (twoComplete : ∀ a, Valid2 a → Theorem2 a)
    (a : F) : ExactValid a ↔ Repaired a :=
  relative_complete (fun _ => twoComplete _) a

theorem exact_dependency :
    (∀ a, ExactValid a → Repaired a) ↔ (∀ a, Valid2 (up a) → Theorem2 (up a)) :=
  ⟨fun p a h => (proof_iff a).mp (p a ((valid_iff a).mpr h)),
   fun p a => (relative_complete p a).mp⟩

end Pair
end Foundations.Repair

