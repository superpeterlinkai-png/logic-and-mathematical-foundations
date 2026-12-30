import Fine

/- Local consequence for singleton DTDS. Only closed theorems may use
   necessitation and temporal induction without discharging assumptions. -/
set_option autoImplicit false

namespace Foundations.Consequence
open Singleton Singleton.F Repair

abbrev Context := F → Prop

/-- Local hypotheses, theorems and modus ponens. -/
inductive Derives (T : Theory) (Γ : Context) : F → Prop where
  | hyp {a} : Γ a → Derives T Γ a
  | thm {a} : T.v a → Derives T Γ a
  | mp {a b} : Derives T Γ a → Derives T Γ (arr a b) → Derives T Γ b

variable {T : Theory} {Γ Δ : Context} {a b : F}

def extend (T : Theory) (Γ : Context) : Theory where
  v := Derives T Γ
  base h := .thm (T.base h)
  mp := Derives.mp

theorem cut (useΔ : ∀ c, Δ c → Derives T Γ c) (d : Derives T Δ a) :
    Derives T Γ a := by
  induction d with
  | hyp h => exact useΔ _ h
  | thm h => exact .thm h
  | mp _ _ p q => exact .mp p q

def listedBy (L : List F) : Context := fun a => a ∈ L

def pack : List F → F
  | [] => neg bot
  | a :: L => meet a (pack L)

def Uses (Γ : Context) (L : List F) := ∀ a, a ∈ L → Γ a

theorem pack_at (x : Point) (L : List F) : x.v (pack L) ↔ Uses x.v L := by
  induction L with
  | nil =>
    exact ⟨fun _ _ p => (by cases p),fun _ => (x.no _).mpr (false_at x)⟩
  | cons a L ih =>
    rw [pack,x.both,ih]
    constructor
    · rintro ⟨ha,hL⟩ b hb
      cases hb with
      | head => exact ha
      | tail _ m => exact hL _ m
    · exact fun h => ⟨h a (.head _),fun b m => h b (.tail _ m)⟩

theorem pack_proof {L : List F} (p : Uses Γ L) : Derives T Γ (pack L) := by
  apply (extend T Γ).all
  intro x
  exact (pack_at x.toPoint L).mpr fun b m => x.accepts (Derives.hyp (p b m))

/-- Extract a finite support from the inductively defined proof. -/
theorem finite_support : Derives T Γ a ↔ ∃ L, Uses Γ L ∧ T.v (arr (pack L) a) := by
  constructor
  · intro d
    induction d with
    | @hyp a h =>
      refine ⟨[a],?_,?_⟩
      · intro b m
        have m := (List.mem_cons.mp m).resolve_right (fun e => by cases e)
        exact m.symm ▸ h
      · apply T.pc
        intro x
        rw [x.imp,pack_at]
        exact fun p => p _ (.head _)
    | thm h =>
      exact ⟨[],fun _ m => (by cases m),T.more _ h⟩
    | @mp a b _ _ ih jh =>
      obtain ⟨L,u,p⟩ := ih
      obtain ⟨M,v,q⟩ := jh
      refine ⟨L ++ M,fun c m => (Canonical.in_join.mp m).elim (u c) (v c),?_⟩
      apply T.all
      intro x
      rw [x.imp,pack_at]
      intro h
      have pl := (pack_at x.toPoint L).mpr fun c m => h c (Canonical.in_join.mpr (.inl m))
      have pm := (pack_at x.toPoint M).mpr fun c m => h c (Canonical.in_join.mpr (.inr m))
      exact x.mp (x.mp pl (x.accepts p)) (x.mp pm (x.accepts q))
  · rintro ⟨_,u,p⟩
    exact .mp (pack_proof u) (.thm p)

theorem deduction (T : Theory) (L : List F) (a : F) :
    Derives T (listedBy L) a ↔ T.v (arr (pack L) a) := by
  constructor
  · intro p
    obtain ⟨M,u,d⟩ := finite_support.mp p
    apply T.all
    intro x
    rw [x.imp,pack_at]
    exact fun h => x.mp ((pack_at _ M).mpr fun c m => h c (u c m)) (x.accepts d)
  · exact fun p => .mp (pack_proof (fun _ m => m)) (.thm p)

abbrev ClassOfFrames := ∀ {H : Type}, Auxiliary H → Prop

def allFrames : ClassOfFrames := fun _ => True

def Entails (C : ClassOfFrames) (Γ : Context) (a : F) : Prop :=
  ∀ {H : Type} (s : Auxiliary H), C s → ∀ (v : Val H) t h,
    (∀ c, Γ c → eval s v c t h) → eval s v a t h

theorem pack_eval {H : Type} (s : Auxiliary H) (v : Val H) (t : Nat) (h : H) (L : List F) :
    eval s v (pack L) t h ↔ ∀ c, c ∈ L → eval s v c t h :=
  pack_at ⟨fun c => eval s v c t h,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩ L

theorem internalize (C : ClassOfFrames) (L : List F) (a : F) :
    Entails C (listedBy L) a ↔ ∀ (H : Type) (s : Auxiliary H), C s → Valid s (arr (pack L) a) :=
  ⟨fun p _ s e v t h => (arrow s v t h _ _).mpr fun u =>
      p s e v t h ((pack_eval s v t h L).mp u),
   fun p _ s e v t h u => (arrow s v t h _ _).mp (p _ s e v t h)
      ((pack_eval s v t h L).mpr u)⟩

theorem finite_original (L : List F) (a : F) :
    Entails allFrames (listedBy L) a ↔ Derives original (listedBy L) a := by
  rw [internalize,deduction,← show Provable (arr (pack L) a) ↔ original.v (arr (pack L) a) from Iff.rfl,
      ← Canonical.original_complete]
  exact ⟨fun p H s => p H s trivial,fun p H s _ => p H s⟩

theorem finite_repaired (L : List F) (a : F) :
    Entails Exact (listedBy L) a ↔ Derives fixed (listedBy L) a := by
  rw [internalize,deduction]
  exact Canonical.repaired_complete _

def checkLocal (repair : Bool) (L : List F) (a : F) : Bool :=
  let q := arr (pack L) a
  Fine.fast (if repair then erase q else q)

theorem check_original (L : List F) (a : F) :
    checkLocal false L a = true ↔ Entails allFrames (listedBy L) a := by
  rw [finite_original,deduction]
  exact Fine.fast_iff _

theorem check_repaired (L : List F) (a : F) :
    checkLocal true L a = true ↔ Entails Exact (listedBy L) a := by
  rw [finite_repaired,deduction]
  exact Fine.fast_repaired_iff _

theorem local_sound {C : ClassOfFrames}
    (base : ∀ c, T.v c → ∀ (H : Type) (s : Auxiliary H), C s → Valid s c)
    (p : Derives T Γ a) : Entails C Γ a := by
  intro H s e v t h u
  induction p with
  | hyp p => exact u _ p
  | thm p => exact base _ p H s e v t h
  | mp _ _ p q => exact (arrow s v t h _ _).mp q p

theorem sound_original (d : Derives original Γ a) : Entails allFrames Γ a :=
  local_sound (T := original) (fun _ p _ s _ => sound s p) d

theorem sound_repaired (d : Derives fixed Γ a) : Entails Exact Γ a :=
  local_sound (T := fixed) (fun _ p => repaired_sound p) d

def erased (Γ : Context) : Context := fun b => ∃ a, Γ a ∧ erase a = b

theorem elimination_syntax (Γ : Context) (a : F) :
    Derives fixed Γ a ↔ Derives original (erased Γ) (erase a) := by
  constructor
  · intro d
    induction d with
    | hyp h => exact .hyp ⟨_,h,rfl⟩
    | thm p => exact .thm (erase_repaired p)
    | mp _ _ p q => exact .mp p q
  · intro d
    have back : ∀ c, Derives original (erased Γ) c → Derives fixed Γ c := by
      intro c h
      induction h with
      | hyp m =>
        obtain ⟨b,g,rfl⟩ := m
        exact .mp (.hyp g) (.thm (((fixed.and_closed _ _).mp (equivalence b)).1))
      | thm p => exact .thm (Repaired.old p)
      | mp _ _ p q => exact .mp p q
    exact .mp (back _ d) (.thm (((fixed.and_closed _ _).mp (equivalence a)).2))

theorem changed_frame {H : Type} (s : Auxiliary H) (v : Val H) (a : F) (t : Nat) (h : H) :
    eval (Pair.reduct (Pair.expand s)) v a t h ↔ eval s v (erase a) t h := by
  rw [← Pair.eval_up,Pair.eval_down,Pair.round_trip]

theorem elimination_semantics (Γ : Context) (a : F) :
    Entails Exact Γ a ↔ Entails allFrames (erased Γ) (erase a) := by
  constructor
  · intro p H s _ v t h u
    apply (changed_frame s v a t h).mp
    exact p _ (Pair.reduct_exact _) v t h fun c g =>
      (changed_frame s v c t h).mpr (u _ ⟨c,g,rfl⟩)
  · intro p H s e v t h u
    apply (Pair.eval_erased s e v a t h).mpr
    apply p s trivial v t h
    rintro _ ⟨c,g,rfl⟩
    exact (Pair.eval_erased s e v c t h).mp (u c g)

theorem context_fixed (g : ∀ c, Γ c → erase c = c) : erased Γ = Γ := by
  funext c
  apply propext
  constructor
  · rintro ⟨d,h,rfl⟩
    rw [g d h]
    exact h
  · exact fun h => ⟨c,h,g c h⟩

theorem conservative (g : ∀ c, Γ c → erase c = c) (p : erase a = a) :
    (Derives fixed Γ a ↔ Derives original Γ a) ∧
    (Entails Exact Γ a ↔ Entails allFrames Γ a) := by
  rw [elimination_syntax Γ a,elimination_semantics Γ a,context_fixed g,p]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- An unchanged query alone does not guarantee conservativity. -/
theorem changed_answer :
    let p := atom 0
    let Γ := listedBy [atR .joint p]
    let q := atR .one p
    erase q = q ∧ Derives fixed Γ q ∧ ¬Entails allFrames Γ q := by
  refine ⟨rfl,.mp (.hyp (List.Mem.head _)) (.thm (Repaired.rev _)),?_⟩
  intro d
  apply fails
  apply (arrow two witness 0 true _ _).mpr
  intro j
  apply d two trivial witness 0 true
  intro c m
  change c ∈ [_] at m
  have m := (List.mem_cons.mp m).resolve_right (fun e => by cases e)
  exact m.symm ▸ j

/- Transport at the full canonical successor. No fairness for arbitrary
   positive eventualities is assumed here. -/
namespace Orbit
open Canonical

def target (z : W) : Context := fun b => ∃ a, z.v a ∧ X a = b

def body : F → F
  | app .next a => a
  | b => b

theorem identify {x y : W} (p : ∀ a, y.v a → x.v a) : x = y := by
  have eq : x.v = y.v := by
    funext a
    apply propext
    exact ⟨fun h => Classical.byContradiction fun n =>
      (x.no a).mp (p _ ((y.no a).mpr n)) h,p a⟩
  rcases x with ⟨⟨_,_,_⟩,_⟩
  rcases y with ⟨⟨_,_,_⟩,_⟩
  cases eq
  rfl

/-- All finite predictions can be amalgamated into one predecessor.
    The modal base here is x's inner theory, not a set of global rules. -/
theorem lift_step {x z : W} (e : box (step x) z) :
    ∃ w, joint x w ∧ step w = z := by
  let T := x.inner (.modal .joint)
  have con : ¬ Derives T (target z) bot := by
    intro d
    obtain ⟨L,u,p⟩ := finite_support.mp d
    obtain ⟨w,j,r⟩ := (next_edge (L.map body) x).2 z e
    have ok : w.v (pack L) := by
      apply (pack_at w.toPoint L).mpr
      intro c m
      obtain ⟨b,g,rfl⟩ := u c m
      have mem : b ∈ L.map body := List.mem_map_of_mem body m
      exact (r b mem).mpr g
    exact false_at w.toPoint (w.mp ok (j _ p))
  obtain ⟨y,_⟩ := (extend T (target z)).counterpoint con
  let w : W := ⟨y.toPoint,fun p => y.accepts ((extend T (target z)).base p)⟩
  refine ⟨w,fun _ h => y.accepts (Derives.thm h),identify ?_⟩
  exact fun b g => y.accepts (Derives.hyp ⟨b,g,rfl⟩)

/-- Histories are indexed by their initial canonical point. -/
def run (x : W) : Nat → W
  | 0 => x
  | n+1 => step (run x n)

def past (t : Nat) (x y : W) := ∀ u, u < t → joint (run x u) (run y u)

def related (m : Rel) (t : Nat) (x y : W) :=
  past t x y ∧ (run x t).link m (run y t)

theorem past_eqv (t : Nat) : Equivalence (past t) :=
  ⟨fun _ _ _ => eq_joint.refl _,fun h u l => eq_joint.symm (h u l),
   fun h g u l => eq_joint.trans (h u l) (g u l)⟩

theorem related_eqv (m : Rel) (p : m ≠ .ought) (t : Nat) : Equivalence (related m t) := by
  have e := World.s5 (T := original) m p
  have r := past_eqv t
  exact ⟨fun _ => ⟨r.refl _,e.refl _⟩,fun h => ⟨r.symm h.1,e.symm h.2⟩,
    fun f g => ⟨r.trans f.1 g.1,e.trans f.2 g.2⟩⟩

theorem back (t : Nat) (x z : W) (p : box (run x t) z) :
    ∃ y, past t x y ∧ run y t = z := by
  induction t generalizing z with
  | zero => exact ⟨z,fun _ h => False.elim (Nat.not_lt_zero _ h),rfl⟩
  | succ t ih =>
    obtain ⟨w,j,e⟩ := lift_step (x := run x t) p
    obtain ⟨y,q,ey⟩ := ih w (d1 (d3sub j))
    refine ⟨y,?_,by rw [run,ey,e]⟩
    intro u l
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | inl he => rw [he,ey]; exact j
    | inr lt => exact q u lt

theorem back_rel (m : Rel) (t : Nat) (x z : W) (p : (run x t).link m z) :
    ∃ y, related m t x y ∧ run y t = z := by
  obtain ⟨y,q,e⟩ := back t x z (contained m _ _ p)
  exact ⟨y,⟨q,e.symm ▸ p⟩,e⟩

def model (seed : W) : Auxiliary W where
  inhabited := ⟨seed⟩
  r := related
  eqv := related_eqv
  d1 := fun _ _ _ p => ⟨p.1,Canonical.d1 p.2⟩
  d2 := fun t _ y p => ⟨y,p,(related_eqv .one (by intro h; contradiction) t).refl y⟩
  d3sub := fun _ _ _ p => ⟨p.1,Canonical.d3sub p.2⟩
  d4 := fun t _ _ p =>
    ⟨fun u l => p.1 u (Nat.lt_succ_of_lt l),p.1 t (Nat.lt_succ_self _)⟩
  d5 := fun _ _ _ p => ⟨p.1,Canonical.d5 p.2⟩
  d6 := by
    intro t x
    obtain ⟨z,p⟩ := Canonical.d6 (run x t)
    obtain ⟨y,q,_⟩ := back_rel .ought t x z p
    exact ⟨y,q⟩
  d7 := fun t _ _ _ p q => ⟨(past_eqv t).trans p.1 q.1,Canonical.d7 p.2 q.2⟩
  d8 := fun t _ _ _ p q => ⟨(past_eqv t).trans p.1 q.1,Canonical.d8 p.2 q.2⟩

def valuation : Val W := fun i t x => (run x t).v (atom i)

theorem modal (m : Rel) (t : Nat) (x : W) (a : F) :
    (run x t).v (atR m a) ↔ ∀ y, related m t x y → (run y t).v a := by
  rw [(run x t).modal original_normal]
  constructor
  · exact fun p y g => p _ g.2
  · intro p z e
    obtain ⟨y,q,rfl⟩ := back_rel m t x z e
    exact p y q

/-- The finite direction of UFix holds even without a fair path. -/
theorem witnessed (x : W) (t u : Nat) (le : t ≤ u)
    (g : (run x u).v a) (r : ∀ j, t ≤ j → j < u → (run x j).v b) :
    (run x t).v (untilF a b) := by
  have aux : ∀ n i, t ≤ i → i + n = u → (run x i).v (untilF a b) := by
    intro n
    induction n with
    | zero =>
      intro i _ e
      have ie : i = u := e
      rw [ie]
      exact ((run x u).until_next _ _).mpr (.inl g)
    | succ n ih =>
      intro i ti e
      exact ((run x i).until_next _ _).mpr (.inr
        ⟨r i ti (by omega),ih (i+1) (by omega) (by omega)⟩)
  exact aux (u-t) t (Nat.le_refl _) (by omega)

end Orbit

/-- true admits only positive occurrences of U, false only negative ones.
    Negation changes polarity, and the two arguments of U are monotone. -/
def Pol : Bool → F → Prop
  | _, atom _ => True
  | π, neg a => Pol (!π) a
  | π, meet a b => Pol π a ∧ Pol π b
  | π, app _ a => Pol π a
  | π, untilF a b => π = true ∧ Pol π a ∧ Pol π b

theorem pol_erase (π : Bool) (a : F) : Pol π (erase a) ↔ Pol π a := by
  induction a generalizing π <;> simp only [erase,Pol, *]

namespace Orbit
open Canonical

theorem transport (seed : W) (a : F) (t : Nat) (x : W) :
    (Pol true a → eval (model seed) valuation a t x → (run x t).v a) ∧
    (Pol false a → (run x t).v a → eval (model seed) valuation a t x) := by
  induction a generalizing t x with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg a ih =>
    rw [(run x t).no]
    exact ⟨fun p h r => h ((ih t x).2 p r),fun p h r => h ((ih t x).1 p r)⟩
  | meet a b ih jh =>
    rw [(run x t).both]
    simp only [Pol]
    exact ⟨fun p h => ⟨(ih t x).1 p.1 h.1,(jh t x).1 p.2 h.2⟩,
           fun p h => ⟨(ih t x).2 p.1 h.1,(jh t x).2 p.2 h.2⟩⟩
  | app m a ih =>
    cases m with
    | next => exact ih (t+1) x
    | modal r =>
      exact ⟨fun p h => (modal r t x a).mpr fun y e => (ih t y).1 p (h y e),
             fun p h y e => (ih t y).2 p ((modal r t x a).mp h y e)⟩
  | untilF a b ih jh =>
    simp only [Pol]
    constructor
    · rintro ⟨_,pa,pb⟩ ⟨u,le,g,q⟩
      exact witnessed x t u le ((ih u x).1 pa g)
        fun j tj ju => (jh j x).1 pb (q j tj ju)
    · rintro ⟨e,_⟩
      contradiction

end Orbit

/-- Non-derivability in this fragment gives a simultaneous countermodel at zero. -/
theorem polar_countermodel (g : ∀ c, Γ c → Pol false c) (p : Pol true a)
    (d : ¬ Derives original Γ a) :
    ∃ (H : Type) (s : Auxiliary H) (v : Val H) (h : H),
      (∀ c, Γ c → eval s v c 0 h) ∧ ¬ eval s v a 0 h := by
  obtain ⟨w,n⟩ := (extend original Γ).counterpoint d
  let x : Canonical.W := ⟨w.toPoint,fun r => w.accepts (Derives.thm r)⟩
  refine ⟨_,Orbit.model x,Orbit.valuation,x,?_,?_⟩
  · exact fun c m => (Orbit.transport x c 0 x).2 (g c m) (w.accepts (Derives.hyp m))
  · exact fun e => n ((Orbit.transport x a 0 x).1 p e)

theorem strong_original (g : ∀ c, Γ c → Pol false c) (p : Pol true a) :
    Entails allFrames Γ a ↔ Derives original Γ a := by
  refine ⟨fun h => Classical.byContradiction fun d => ?_,sound_original⟩
  obtain ⟨_,s,v,x,u,n⟩ := polar_countermodel g p d
  exact n (h s trivial v 0 x u)

theorem strong_repaired (g : ∀ c, Γ c → Pol false c) (p : Pol true a) :
    Entails Exact Γ a ↔ Derives fixed Γ a := by
  rw [elimination_semantics,elimination_syntax]
  apply strong_original _ ((pol_erase true a).mpr p)
  rintro _ ⟨c,m,rfl⟩
  exact (pol_erase false c).mpr (g c m)

/- Incomparable sufficient condition. Arbitrarily many instantaneous
   constraints can coexist with a fixed finite set of temporal tests. -/
def Observable (L : List F) : F → Prop
  | atom _ => True
  | neg a => Observable L a
  | meet a b => Observable L a ∧ Observable L b
  | app (.modal _) a => Observable L a
  | app .next a => a ∈ L ∧ Observable L a
  | untilF a b => untilF a b ∈ L ∧ Observable L a ∧ Observable L b

open Canonical in
theorem observable_truth (L : List F) (seed : W) (a : F) (p : Observable L a)
    (t : Nat) (x : History L) :
    (x.atTime t).v a ↔ eval (frame L seed) (val L) a t x := by
  induction a generalizing t x with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact ((x.atTime t).no _).trans (not_congr (ih p t x))
  | meet _ _ ih jh =>
    exact ((x.atTime t).both _ _).trans (and_congr (ih p.1 t x) (jh p.2 t x))
  | app m a ih =>
    cases m with
    | next => exact (x_truth p.1 t x).trans (ih p.2 (t+1) x)
    | modal r =>
      exact (modal_truth L r a t x).trans
        ⟨fun h y e => (ih p t y).mp (h y e),fun h y e => (ih p t y).mpr (h y e)⟩
  | untilF a b ih jh =>
    refine (u_truth p.1 t x).trans ?_
    constructor
    · rintro ⟨u,tu,g,q⟩
      exact ⟨u,tu,(ih p.2.1 u x).mp g,fun j l r => (jh p.2.2 j x).mp (q j l r)⟩
    · rintro ⟨u,tu,g,q⟩
      exact ⟨u,tu,(ih p.2.1 u x).mpr g,fun j l r => (jh p.2.2 j x).mpr (q j l r)⟩

open Canonical in
theorem uniform_original (L : List F) (g : ∀ c, Γ c → Observable L c) (p : Observable L a) :
    Entails allFrames Γ a ↔ Derives original Γ a := by
  refine ⟨fun h => Classical.byContradiction fun d => ?_,sound_original⟩
  obtain ⟨w,n⟩ := (extend original Γ).counterpoint d
  let x : W := ⟨w.toPoint,fun r => w.accepts (Derives.thm r)⟩
  obtain ⟨y,e⟩ := (paths L).at_zero x
  have actual : ∀ c, Γ c → eval (frame L x) (val L) c 0 y := by
    intro c m
    apply (observable_truth L x c (g c m) 0 y).mp
    rw [e]
    exact w.accepts (Derives.hyp m)
  have z := (observable_truth L x a p 0 y).mpr (h _ trivial _ 0 y actual)
  rw [e] at z
  exact n z

theorem observable_erase {L : List F} (p : Observable L a) : Observable (L.map erase) (erase a) := by
  induction a with
  | atom _ => exact trivial
  | neg _ ih => exact ih p
  | meet _ _ ih jh => exact And.intro (ih p.1) (jh p.2)
  | app m _ ih =>
    cases m with
    | next => exact And.intro (List.mem_map_of_mem erase p.1) (ih p.2)
    | modal _ => exact ih p
  | untilF _ _ ih jh =>
    exact And.intro (List.mem_map_of_mem erase p.1) (And.intro (ih p.2.1) (jh p.2.2))

theorem uniform_repaired (L : List F) (g : ∀ c, Γ c → Observable L c) (p : Observable L a) :
    Entails Exact Γ a ↔ Derives fixed Γ a := by
  rw [elimination_semantics,elimination_syntax]
  apply uniform_original (L.map erase) _ (observable_erase p)
  rintro _ ⟨c,m,rfl⟩
  exact observable_erase (g c m)

theorem weaken_rules (d : Derives original Γ a) : Derives fixed Γ a := by
  induction d with
  | hyp g => exact .hyp g
  | thm g => exact .thm (Repaired.old g)
  | mp _ _ i j => exact .mp i j

/-- Exact test for *all* unchanged queries. The context itself may mention J. -/
theorem conservative_syntax_iff (Γ : Context) :
    (∀ a, erase a = a → (Derives fixed Γ a ↔ Derives original Γ a)) ↔
    (∀ c, Γ c → Derives original Γ (erase c)) := by
  constructor
  · intro h c m
    apply (h _ (erase_twice c)).mp
    exact .mp (.hyp m) (.thm (((fixed.and_closed _ _).mp (equivalence c)).1))
  · intro h a e
    constructor
    · intro p
      have d := (elimination_syntax Γ a).mp p
      rw [e] at d
      apply cut _ d
      rintro _ ⟨c,m,rfl⟩
      exact h c m
    · exact weaken_rules

theorem conservative_semantics_iff (Γ : Context) :
    (∀ a, erase a = a → (Entails Exact Γ a ↔ Entails allFrames Γ a)) ↔
    (∀ c, Γ c → Entails allFrames Γ (erase c)) := by
  constructor
  · intro h c m
    apply (h _ (erase_twice c)).mp
    intro H s e v t x u
    exact (Pair.eval_erased s e v c t x).mp (u _ m)
  · intro h a e
    constructor
    · intro p H s _ v t x u
      have d := (elimination_semantics Γ a).mp p s trivial v t x
      rw [e] at d
      apply d
      rintro _ ⟨c,m,rfl⟩
      exact h c m s trivial v t x u
    · exact fun d _ s _ => d s trivial

/-- A finite witness fixes the exact delay before the target. Earlier
    occurrences of the target are allowed, just as in Definition 4.9. -/
def stage (a b : F) : Nat → F
  | 0 => a
  | n+1 => meet b (X (stage a b n))

theorem stage_eval {H : Type} (s : Auxiliary H) (v : Val H) (a b : F)
    (n t : Nat) (x : H) :
    eval s v (stage a b n) t x ↔
    eval s v a (t+n) x ∧ ∀ j, t ≤ j → j < t+n → eval s v b j x := by
  induction n generalizing t with
  | zero => exact ⟨fun p => ⟨p,fun _ l r => False.elim (Nat.not_lt_of_ge l r)⟩,And.left⟩
  | succ n ih =>
    change (eval s v b t x ∧ eval s v (stage a b n) (t+1) x) ↔ _
    rw [ih,show t+1+n = t+(n+1) by omega]
    constructor
    · rintro ⟨p,q,h⟩
      refine ⟨q,?_⟩
      intro j l r
      exact (Nat.eq_or_lt_of_le l).elim (fun e => e ▸ p) (fun k => h j k r)
    · rintro ⟨q,h⟩
      exact ⟨h t (Nat.le_refl _) (by omega),q,fun j l r => h j (by omega) r⟩

theorem until_stages {H : Type} (s : Auxiliary H) (v : Val H) (t : Nat) (x : H) (a b : F) :
    eval s v (untilF a b) t x ↔ ∃ n, eval s v (stage a b n) t x := by
  constructor
  · rintro ⟨u,l,g,q⟩
    refine ⟨u-t,(stage_eval s v a b _ t x).mpr ?_⟩
    rw [Nat.add_sub_of_le l]
    exact ⟨g,q⟩
  · rintro ⟨n,z⟩
    exact ⟨t+n,Nat.le_add_right _ _,(stage_eval s v a b _ t x).mp z⟩

theorem omega_cases (C : ClassOfFrames) (Γ : Context) (a b q : F) :
    Entails C Γ (arr (untilF a b) q) ↔ ∀ n, Entails C Γ (arr (stage a b n) q) := by
  constructor
  · intro d n H s e v t x h
    exact (arrow s v t x _ _).mpr fun p => (arrow s v t x _ _).mp (d s e v t x h)
      ((until_stages s v t x a b).mpr ⟨n,p⟩)
  · intro d H s e v t x h
    apply (arrow s v t x _ _).mpr
    intro p
    obtain ⟨n,r⟩ := (until_stages s v t x a b).mp p
    exact (arrow s v t x _ _).mp (d n s e v t x h) r

theorem pol_stage (pa : Pol false a) (pb : Pol false b) (n : Nat) :
    Pol false (stage a b n) := by
  induction n with
  | zero => exact pa
  | succ _ ih => exact And.intro pb ih

/-- One countable family of ordinary finite-support proofs suffices for
    this additional positive U hypothesis. Supports can depend on n. -/
theorem omega_repaired {q : F} (g : ∀ c, Γ c → Pol false c)
    (pa : Pol false a) (pb : Pol false b) (pq : Pol true q) :
    Entails Exact Γ (arr (untilF a b) q) ↔ ∀ n, Derives fixed Γ (arr (stage a b n) q) := by
  rw [omega_cases]
  exact forall_congr' fun n => strong_repaired g (And.intro (pol_stage pa pb n) pq)

/- Two satisfiable premise sets exhibit distinct limits of the polarity
   theorem. The countermodels have just one history. -/
namespace Delay

def single : Auxiliary Unit where
  inhabited := ⟨()⟩
  r := fun _ _ _ _ => True
  eqv := fun _ _ _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  d1 := fun _ _ _ _ => trivial
  d2 := fun _ _ _ _ => ⟨(),trivial,trivial⟩
  d3sub := fun _ _ _ _ => trivial
  d4 := fun _ _ _ _ => trivial
  d5 := fun _ _ _ _ => trivial
  d6 := fun _ _ => ⟨(),trivial⟩
  d7 := fun _ _ _ _ _ _ => trivial
  d8 := fun _ _ _ _ _ _ => trivial

theorem exact_single : Exact single := fun _ _ _ _ => trivial

def p := atom 0
def q := atom 1
def top := arr p p
def eventually := untilF p top

def after : Nat → F
  | 0 => neg p
  | n+1 => X (after n)

def denials : Context := fun c => ∃ n, after n = c
def pending : Context := fun c => denials c ∨ c = joinF eventually q

theorem after_eval {H : Type} (s : Auxiliary H) (v : Val H) (t : Nat) (h : H) (n : Nat) :
    eval s v (after n) t h ↔ ¬eval s v p (t+n) h := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n ih =>
    change eval s v (after n) (t+1) h ↔ _
    rw [ih,show t+1+n = t+(n+1) by omega]

theorem deny (C : ClassOfFrames) : Entails C denials (neg eventually) := by
  rintro H s _ v t x h ⟨u,l,g,_⟩
  have n := (after_eval s v t x (u-t)).mp (h _ ⟨u-t,rfl⟩)
  rw [Nat.add_sub_of_le l] at n
  exact n g

theorem answer (C : ClassOfFrames) : Entails C pending q := by
  intro H s e v t x h
  have n : ¬ eval s v eventually t x := deny C s e v t x fun c g => h c (.inl g)
  exact ((disj s v t x _ _).mp (h _ (.inr rfl))).resolve_left n

theorem jointly_satisfiable :
    ∃ v, (∀ c, denials c → eval single v c 0 ()) ∧
         (∀ c, pending c → eval single v c 0 ()) := by
  let v : Val Unit := fun i _ _ => i = 1
  have sat : ∀ c, denials c → eval single v c 0 () := by
    rintro _ ⟨n,rfl⟩
    exact (after_eval single v _ _ _).mpr (Nat.zero_ne_one)
  refine ⟨v,sat,?_⟩
  rintro c (g | rfl)
  · exact sat _ g
  · exact (disj single v 0 () _ _).mpr (.inr rfl)

def late (n : Nat) : Val Unit := fun i t _ => i = 0 ∧ t = n

theorem eventually_late (n : Nat) : eval single (late n) eventually 0 () :=
  ⟨n,Nat.zero_le _,⟨rfl,rfl⟩,fun j _ _ => (arrow _ _ j _ _ _).mpr id⟩

theorem postpone {L : List F} (u : Uses pending L) :
    ∃ k, ∀ n, k ≤ n → ∀ c, c ∈ L → eval single (late n) c 0 () := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ m => by cases m⟩
  | cons c L ih =>
    obtain ⟨k,h⟩ := ih fun d m => u d (.tail _ m)
    have extend : ∃ l, ∀ n, l ≤ n → eval single (late n) c 0 () := by
      rcases u c (.head _) with ⟨m,rfl⟩ | rfl
      · refine ⟨m+1,fun n le => (after_eval _ _ _ _ _).mpr ?_⟩
        intro e
        have eq : 0 + m = n := e.2
        omega
      · exact ⟨0,fun n _ => (disj _ _ _ _ _ _).mpr (.inl (eventually_late n))⟩
    obtain ⟨l,e⟩ := extend
    refine ⟨max k l,?_⟩
    intro n le d m
    cases m with
    | head => exact e n (Nat.le_trans (Nat.le_max_right _ _) le)
    | tail _ r => exact h n (Nat.le_trans (Nat.le_max_left _ _) le) _ r

theorem no_finite_pending {L : List F} (u : Uses pending L) :
    ¬Entails Exact (listedBy L) q := by
  obtain ⟨k,h⟩ := postpone u
  intro d
  have e : 1 = 0 ∧ 0 = k := d single exact_single (late k) 0 () (h k (Nat.le_refl _))
  exact Nat.one_ne_zero e.1

theorem no_finite_denials {L : List F} (u : Uses denials L) :
    ¬Entails Exact (listedBy L) (neg eventually) := by
  obtain ⟨k,h⟩ := postpone (L := L) (fun c m => Or.inl (u c m))
  exact fun d => d single exact_single (late k) 0 () (h k (Nat.le_refl _)) (eventually_late k)

theorem no_derivation {Γ : Context} {a : F}
    (p : ∀ L, Uses Γ L → ¬Entails Exact (listedBy L) a) :
    ¬ Derives fixed Γ a ∧ ¬ Derives original Γ a := by
  have no : ¬ Derives fixed Γ a := by
    intro d
    obtain ⟨L,u,r⟩ := finite_support.mp d
    exact p L u ((finite_repaired L a).mpr ((deduction _ _ _).mpr r))
  exact ⟨no,fun d => no (weaken_rules d)⟩

theorem negative_query :
    Entails Exact denials (neg eventually) ∧ Entails allFrames denials (neg eventually) ∧
    ¬ Derives fixed denials (neg eventually) ∧ ¬ Derives original denials (neg eventually) :=
  ⟨deny _,deny _,no_derivation (fun _ u => no_finite_denials u)⟩

theorem positive_hypothesis :
    Entails Exact pending q ∧ Entails allFrames pending q ∧
    ¬ Derives fixed pending q ∧ ¬ Derives original pending q :=
  ⟨answer _,answer _,no_derivation (fun _ u => no_finite_pending u)⟩

/-- The original rules are global. Applying either directly to an open
    pointwise hypothesis fails on an exact one-history frame. -/
theorem no_local_nec :
    ¬Entails Exact (listedBy [p]) (X p) := by
  intro h
  have e := h single exact_single (late 0) 0 () (by
    intro c m
    cases m with
    | head => exact ⟨rfl,rfl⟩
    | tail _ z => cases z)
  exact Nat.one_ne_zero e.2

theorem no_local_uind :
    ¬Entails Exact (listedBy [arr top (meet (neg p) (X top))])
      (arr top (neg eventually)) := by
  intro h
  have k : ∀ t, eval single (late 1) top t () := fun t => (arrow _ _ t _ _ _).mpr id
  have e := h single exact_single (late 1) 0 () (by
    intro c m
    cases m with
    | head => exact (arrow _ _ _ _ _ _).mpr fun _ =>
        ⟨fun z => Nat.zero_ne_one z.2,k 1⟩
    | tail _ z => cases z)
  exact (arrow _ _ _ _ _ _).mp e (k 0) (eventually_late 1)

end Delay

/- The two tests for conservativity can themselves diverge over an
   infinite, satisfiable context. -/
namespace Separation
open Delay

def test := Singleton.reverse (atom 2)
def extra := arr test (neg eventually)
def Γstar : Context := fun c => denials c ∨ c = extra

theorem unchanged_after (n : Nat) : erase (after n) = after n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg X ih

theorem satisfiable : ∃ v, ∀ c, Γstar c → eval single v c 0 () := by
  obtain ⟨v,d,_⟩ := jointly_satisfiable
  refine ⟨v,?_⟩
  rintro c (g | rfl)
  · exact d c g
  · exact (arrow _ _ _ _ _ _).mpr fun _ => deny Exact single exact_single v 0 () d

theorem semantic_agreement :
    ∀ a, erase a = a → (Entails Exact Γstar a ↔ Entails allFrames Γstar a) := by
  apply (conservative_semantics_iff Γstar).mpr
  rintro c (⟨n,rfl⟩ | rfl)
  · rw [unchanged_after]
    intro H s _ v t x h
    exact h _ (.inl ⟨n,rfl⟩)
  · intro H s _ v t x h
    apply (arrow _ _ _ _ _ _).mpr
    intro _
    exact deny allFrames s trivial v t x (fun c g => h c (.inl g))

def branch (n : Nat) : Val Bool := fun i t h =>
  (i = 0 ∧ t = n) ∨ (i = 2 ∧ h = true)

theorem branch_failure (n : Nat) : ¬eval two (branch n) test 0 true := by
  intro a
  have j : eval two (branch n) (atR .joint (atom 2)) 0 true :=
    fun _ e => .inr ⟨rfl,Eq.symm e⟩
  have e := (arrow _ _ _ _ _ _).mp a j false (.inl rfl)
  exact e.elim (fun q => by cases q.1) (fun q => Bool.false_ne_true q.2)

theorem finite_branch {L : List F} (u : Uses Γstar L) :
    ∃ k, ∀ n, k ≤ n → ∀ c, c ∈ L → eval two (branch n) c 0 true := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ m => by cases m⟩
  | cons c L ih =>
    obtain ⟨k,h⟩ := ih fun d m => u d (.tail _ m)
    have extend : ∃ l, ∀ n, l ≤ n → eval two (branch n) c 0 true := by
      rcases u c (.head _) with ⟨m,rfl⟩ | rfl
      · refine ⟨m+1,fun n le => (after_eval _ _ _ _ _).mpr ?_⟩
        rintro (⟨_,e⟩ | ⟨e,_⟩)
        · omega
        · contradiction
      · exact ⟨0,fun n _ => (arrow _ _ _ _ _ _).mpr
          fun g => False.elim (branch_failure n g)⟩
    obtain ⟨l,e⟩ := extend
    refine ⟨max k l,?_⟩
    intro n le d m
    cases m with
    | head => exact e n (Nat.le_trans (Nat.le_max_right _ _) le)
    | tail _ r => exact h n (Nat.le_trans (Nat.le_max_left _ _) le) _ r

theorem syntactic_difference :
    erase (neg eventually) = neg eventually ∧
    Derives fixed Γstar (neg eventually) ∧ ¬ Derives original Γstar (neg eventually) := by
  refine ⟨rfl,.mp (.thm (Repaired.rev (atom 2))) (.hyp (.inr rfl)),?_⟩
  intro d
  obtain ⟨L,u,g⟩ := finite_support.mp d
  obtain ⟨n,h⟩ := finite_branch u
  have e := (arrow _ _ _ _ _ _).mp (sound two g (branch n) 0 true)
    ((pack_eval _ _ _ _ L).mpr (h n (Nat.le_refl n)))
  exact e ⟨n,Nat.zero_le _,Or.inl ⟨rfl,rfl⟩,fun j _ _ => (arrow _ _ j _ _ _).mpr id⟩

end Separation

end Foundations.Consequence
