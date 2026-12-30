import Repair
import Agency

/- A direct one-agent completeness proof. Keep all canonical modal relations,
   relax only the time relation on finitely many tests, then use fair histories. -/
set_option autoImplicit false
namespace Foundations.Canonical

open Singleton Singleton.F Repair

abbrev W := World original

def box : W → W → Prop := fun x => x.link .box
def one : W → W → Prop := fun x => x.link .one
def joint : W → W → Prop := fun x => x.link .joint
def ought : W → W → Prop := fun x => x.link .ought
def step (x : W) : W := x.shift original_normal

theorem eq_box : Equivalence box := World.s5 .box (by intro e; contradiction)
theorem eq_one : Equivalence one := World.s5 .one (by intro e; contradiction)
theorem eq_joint : Equivalence joint := World.s5 .joint (by intro e; contradiction)

theorem d1 {x y : W} (h : one x y) : box x y :=
  fun a p => h a (x.mp p (x.proof (.a1 _)))

theorem d3sub {x y : W} (h : joint x y) : one x y :=
  fun a p => h a (x.mp p (x.proof (.a3 _)))

theorem d5 {x y : W} (h : ought x y) : box x y :=
  fun a p => h a (x.mp p (x.proof (.a5 _)))

theorem d6 (x : W) : ∃ y, ought x y := by
  let a := arr (atom 0) (atom 0)
  have oa : x.v (atR .ought a) := x.proof (.nec _ (identity_arrow _))
  have p := x.mp oa (x.proof (.a6 _))
  obtain ⟨y,xy,_⟩ := (x.possible original_normal .ought a).mp p
  exact ⟨y,xy⟩

theorem d7 {x y z : W} (xy : ought x y) (yz : one y z) : ought x z :=
  fun a p => yz a (xy _ (x.mp p (x.proof (.a7 _))))

theorem d8 {x y z : W} (xy : box x y) (yz : ought y z) : ought x z :=
  fun a p => yz a (xy _ (x.mp p (x.proof (.a8 _))))

def cells : Agency.Cells W where
  same := box
  joint := joint
  eqM := eq_box
  eqG := eq_joint
  refines := fun h => d1 (d3sub h)

/- Finite Boolean tests. The following constructions use the original language.
   A type has a single characteristic formula even when the list is empty. -/

theorem in_join {α : Type} {a : α} {l r : List α} :
    a ∈ l ++ r ↔ a ∈ l ∨ a ∈ r := by
  induction l with
  | nil =>
    exact ⟨Or.inr,fun h => h.elim (fun n => by cases n) id⟩
  | cons x xs ih =>
    rw [List.cons_append,List.mem_cons,List.mem_cons,ih]
    exact ⟨fun h => h.elim (fun p => .inl (.inl p)) (Or.imp Or.inr id),
      fun h => h.elim (Or.imp id Or.inl) (fun p => .inr (.inr p))⟩

def Agree (fs : List F) (x y : W) : Prop := ∀ a, a ∈ fs → (x.v a ↔ y.v a)

theorem agree_refl (fs : List F) (x : W) : Agree fs x x := fun _ _ => Iff.rfl

theorem agree_symm {fs : List F} {x y : W} (e : Agree fs x y) : Agree fs y x :=
  fun a h => (e a h).symm

theorem agree_trans {fs : List F} {x y z : W} (e : Agree fs x y) (f : Agree fs y z) :
    Agree fs x z := fun a h => (e a h).trans (f a h)

def rows : List F → List F
  | [] => [neg bot]
  | a :: fs => (rows fs).map (meet a) ++ (rows fs).map (meet (neg a))

theorem describe (fs : List F) (x : W) :
    ∃ c, c ∈ rows fs ∧ ∀ y : W, y.v c ↔ Agree fs x y := by
  induction fs with
  | nil =>
    exact ⟨neg bot,List.Mem.head _,fun y =>
      ⟨fun _ _ m => (by cases m),fun _ => (y.no _).mpr (false_at y.toPoint)⟩⟩
  | cons a fs ih =>
    obtain ⟨c,hc,h⟩ := ih
    by_cases hx : x.v a
    · refine ⟨meet a c,in_join.mpr (.inl (List.mem_map_of_mem _ hc)),?_⟩
      intro y
      rw [y.both,h]
      constructor
      · rintro ⟨p,q⟩ b hb
        cases hb with
        | head => exact ⟨fun _ => p,fun _ => hx⟩
        | tail _ m => exact q b m
      · exact fun q => ⟨(q a (.head _)).mp hx,fun b m => q b (.tail _ m)⟩
    · refine ⟨meet (neg a) c,in_join.mpr (.inr (List.mem_map_of_mem _ hc)),?_⟩
      intro y
      rw [y.both,y.no,h]
      constructor
      · rintro ⟨p,q⟩ b hb
        cases hb with
        | head => exact ⟨fun n => False.elim (hx n),fun n => False.elim (p n)⟩
        | tail _ m => exact q b m
      · exact fun q => ⟨fun n => hx ((q a (.head _)).mpr n),fun b m => q b (.tail _ m)⟩

theorem finite_union (fs : List F) (keep : F → Prop) :
    ∃ b, ∀ x : W, x.v b ↔ ∃ a, a ∈ fs ∧ keep a ∧ x.v a := by
  induction fs with
  | nil =>
    refine ⟨bot,fun x => ⟨fun p => False.elim (false_at _ p),?_⟩⟩
    rintro ⟨_,m,_⟩
    cases m
  | cons a fs ih =>
    obtain ⟨b,h⟩ := ih
    by_cases ka : keep a
    · refine ⟨joinF a b,?_⟩
      intro x
      rw [x.either,h]
      constructor
      · intro p
        cases p with
        | inl q => exact ⟨a,.head _,ka,q⟩
        | inr q =>
          obtain ⟨r,m,t⟩ := q
          exact ⟨r,.tail _ m,t⟩
      · rintro ⟨r,m,k,p⟩
        cases m with
        | head => exact .inl p
        | tail _ e => exact .inr ⟨r,e,k,p⟩
    · refine ⟨b,?_⟩
      intro x
      rw [h]
      constructor
      · rintro ⟨r,m,t⟩
        exact ⟨r,.tail _ m,t⟩
      · rintro ⟨r,m,k,p⟩
        cases m with
        | head => exact False.elim (ka k)
        | tail _ e => exact ⟨r,e,k,p⟩

theorem definable (fs : List F) (P : W → Prop)
    (ext : ∀ x y, Agree fs x y → P x → P y) : ∃ c, ∀ x : W, x.v c ↔ P x := by
  obtain ⟨c,h⟩ := finite_union (rows fs) (fun a => ∀ y : W, y.v a → P y)
  refine ⟨c,?_⟩
  intro x
  rw [h]
  constructor
  · rintro ⟨_,_,k,p⟩
    exact k x p
  · intro p
    obtain ⟨a,m,s⟩ := describe fs x
    exact ⟨a,m,fun y q => ext x y ((s y).mp q) p,(s x).mpr (agree_refl _ _)⟩

/- Keep every canonical state and all instantaneous relations. Only X is
   relaxed. Its candidate edges agree on the finite list of target formulae,
   with the coverage condition from Agency.Cells. -/

def compatible (fs : List F) (x y : W) := Agree fs (step x) y

def edge (fs : List F) := cells.MaxEdge (compatible fs)

theorem lift (fs : List F) : cells.Lifts (edge fs) := cells.max_lifts _

/-- D4 after finite observation: if z shares the moment of the canonical
    successor, an alternative in the same joint cell predicts z's whole row. -/
theorem next_edge (fs : List F) (x : W) : edge fs x (step x) := by
  refine ⟨agree_refl _ _,?_⟩
  intro z hz
  obtain ⟨a,_,defA⟩ := describe fs z
  have maybe : x.v (neg (atR .joint (neg (X a)))) := by
    rw [x.no]
    intro n
    have blocked : x.v (atR .joint (X (neg a))) := by
      apply (x.modal original_normal _ _).mpr
      exact fun w h => (w.xneg _).mpr ((w.no _).mp (h _ n))
    have none : (step x).v (atR .box (neg a)) := x.mp blocked (x.proof (.a4 _))
    exact (z.no _).mp (hz _ none) ((defA z).mpr (agree_refl _ _))
  obtain ⟨w,xw,p⟩ := (x.possible original_normal .joint (X a)).mp maybe
  exact ⟨w,xw,agree_symm ((defA (step w)).mp p)⟩

def predicts (a : F) := neg (atR .joint (neg (X a)))

def tests (fs : List F) := fs.map X ++ (rows fs).map predicts

/-- All outgoing edges are determined by the current X bits and by which
    complete successor rows are possible in the current joint action. -/
theorem edge_transfer {fs : List F} {x y z : W}
    (q : Agree (tests fs) x y) (e : edge fs x z) : edge fs y z := by
  constructor
  · intro a m
    have t := q (X a) (in_join.mpr (.inl (List.mem_map_of_mem X m)))
    exact t.symm.trans (e.1 a m)
  · intro u zu
    obtain ⟨w,hx,hc⟩ := e.2 u zu
    obtain ⟨a,m,defA⟩ := describe fs u
    have px : x.v (predicts a) :=
      (x.possible original_normal .joint (X a)).mpr
        ⟨w,hx,(defA (step w)).mpr (agree_symm hc)⟩
    have py := (q _ (in_join.mpr (.inr (List.mem_map_of_mem predicts m)))).mp px
    obtain ⟨v,hv,p⟩ := (y.possible original_normal .joint (X a)).mp py
    exact ⟨v,hv,agree_symm ((defA (step v)).mp p)⟩


/- Progress is a theorem of the calculus. A failed search for a goal would
   define a syntactic invariant, which UInd excludes even at a nonstandard
   canonical point. -/

def pass : F → W → Prop
  | .untilF a b => fun x => ¬x.v (untilF a b) ∨ x.v a
  | _ => fun _ => True

theorem bad_definable (fs : List F) (a b : F) :
    ∃ c, ∀ x : W, x.v c ↔ ¬ Agency.Reach (edge fs) (pass (untilF a b)) x := by
  apply definable (a :: untilF a b :: tests fs)
  intro x y h nx ry
  apply nx
  cases ry with
  | hit p =>
    apply Agency.Reach.hit
    have g := h a (.head _)
    have u := h _ (.tail _ (.head _))
    exact Or.imp (fun n k => n (u.mp k)) g.mpr p
  | step e r =>
    have t : Agree (tests fs) y x := fun f m => (h f (.tail _ (.tail _ m))).symm
    exact .step (edge_transfer t e) r

theorem progress_until (fs : List F) (a b : F) (x : W) :
    Agency.Reach (edge fs) (pass (untilF a b)) x := by
  obtain ⟨c,h⟩ := bad_definable fs a b
  have closed : Provable (arr c (meet (neg a) (X c))) := by
    apply original.all
    intro w
    rw [w.imp,w.both,w.no]
    intro p
    have nw := (h w).mp p
    exact ⟨fun q => nw (.hit (Or.inr q)),(h (step w)).mpr
      fun r => nw (.step (next_edge fs w) r)⟩
  have invariant := Provable.uind b closed
  apply Classical.byContradiction
  intro no
  have n := (x.no _).mp (x.mp ((h x).mpr no) (x.proof invariant))
  exact no (.hit (Or.inl n))

theorem progress (fs : List F) (x : W) (a : F) :
    Agency.Reach (edge fs) (pass a) x := by
  cases a with
  | untilF a b => exact progress_until fs a b x
  | _ => exact .hit True.intro

abbrev Job (fs : List F) := {a : F // a ∈ fs}

def jobs : (fs : List F) → List (Job fs)
  | [] => []
  | a :: fs => ⟨a,.head _⟩ :: (jobs fs).map (fun i => ⟨i.val,.tail _ i.property⟩)

theorem job_cover (fs : List F) (j : Job fs) : j ∈ jobs fs := by
  induction fs with
  | nil => cases j.property
  | cons a fs ih =>
    rcases j with ⟨b,m⟩
    cases m with
    | head => exact .head _
    | tail _ p =>
      exact .tail _ (List.mem_map_of_mem
        (fun i : Job fs => (⟨i.val,.tail a i.property⟩ : Job (a :: fs))) (ih ⟨b,p⟩))

def paths (fs : List F) : Agency.Paths W (Job fs) where
  cells := cells
  edge := edge fs
  pass j := pass j.val
  jobs := jobs fs
  cover := job_cover fs
  lift := lift fs
  serial x := ⟨step x,next_edge fs x⟩
  progress x j := progress fs x j.val

abbrev History (fs : List F) := (paths fs).History

def rel (fs : List F) (m : Rel) (t : Nat) (h k : History fs) :=
  (paths fs).Same h k t ∧ (h.atTime t).link m (k.atTime t)

theorem same_eqv (fs : List F) (t : Nat) :
    Equivalence (fun h k : History fs => (paths fs).Same h k t) := by
  refine ⟨fun _ => ⟨eq_box.refl _,fun _ _ => eq_joint.refl _⟩,?_,?_⟩
  · exact fun p => ⟨eq_box.symm p.1,fun n nt => eq_joint.symm (p.2 n nt)⟩
  · exact fun p q => ⟨eq_box.trans p.1 q.1,
      fun n nt => eq_joint.trans (p.2 n nt) (q.2 n nt)⟩

theorem rel_eqv (fs : List F) (m : Rel) (hm : m ≠ .ought) (t : Nat) :
    Equivalence (rel fs m t) := by
  have s := same_eqv fs t
  have r := World.s5 (T := original) m hm
  exact ⟨fun _ => ⟨s.refl _,r.refl _⟩,fun p => ⟨s.symm p.1,r.symm p.2⟩,
    fun p q => ⟨s.trans p.1 q.1,r.trans p.2 q.2⟩⟩

theorem serial_ought (fs : List F) (t : Nat) (h : History fs) :
    ∃ k, rel fs .ought t h k := by
  obtain ⟨y,hy⟩ := d6 (h.atTime t)
  obtain ⟨k,hk,e⟩ := (paths fs).back h t y (d5 hy)
  exact ⟨k,hk,e.symm ▸ hy⟩

/-- Only the inhabitance field needs a seed. The frame includes every fair
    history, regardless of its initial world. -/
def frame (fs : List F) (seed : W) : Auxiliary (History fs) where
  inhabited := by
    obtain ⟨h,_⟩ := (paths fs).at_zero seed
    exact ⟨h⟩
  r := rel fs
  eqv := rel_eqv fs
  d1 := fun _ _ _ h => ⟨h.1,d1 h.2⟩
  d2 := fun t _ k p => ⟨k,p,(rel_eqv fs .one (by intro h; contradiction) t).refl k⟩
  d3sub := fun _ _ _ h => ⟨h.1,d3sub h.2⟩
  d4 := fun t h k p => (paths fs).d4 h k t p.1
  d5 := fun _ _ _ h => ⟨h.1,d5 h.2⟩
  d6 := serial_ought fs
  d7 := fun t _ _ _ p q => ⟨(same_eqv fs t).trans p.1 q.1,d7 p.2 q.2⟩
  d8 := fun t _ _ _ p q => ⟨(same_eqv fs t).trans p.1 q.1,d8 p.2 q.2⟩

def val (fs : List F) : Val (History fs) := fun p t h => (h.atTime t).v (atom p)

theorem contained (m : Rel) (x y : W) (e : x.link m y) : box x y := by
  cases m with
  | box => exact e
  | one => exact d1 e
  | joint => exact d1 (d3sub e)
  | ought => exact d5 e

theorem modal_truth (fs : List F) (m : Rel) (a : F) (t : Nat) (h : History fs) :
    (h.atTime t).v (atR m a) ↔ ∀ k, rel fs m t h k → (k.atTime t).v a := by
  rw [(h.atTime t).modal original_normal]
  have back := (paths fs).modal_iff (fun x y => x.link m y)
    (contained m) (fun x => x.v a) h t
  exact back.symm.trans ⟨fun p k e => p k e.1 e.2,fun p k u z => p k ⟨u,z⟩⟩

theorem x_truth {fs : List F} {a : F} (m : a ∈ fs) (t : Nat) (h : History fs) :
    (h.atTime t).v (X a) ↔ (h.atTime (t+1)).v a := (h.step t).1 a m

theorem u_truth {fs : List F} {a b : F} (m : untilF a b ∈ fs)
    (t : Nat) (h : History fs) :
    (h.atTime t).v (untilF a b) ↔
      Agency.Until (fun j => (h.atTime j).v a) (fun j => (h.atTime j).v b) t := by
  apply (paths fs).until_value h ⟨_,m⟩ (fun x => x.v (untilF a b))
    (fun x => x.v a) (fun x => x.v b)
  · intro x y e
    exact (x.until_next a b).trans (or_congr Iff.rfl (and_congr Iff.rfl (e.1 _ m)))
  · exact fun _ p => p


def sub : F → List F
  | .atom p => [atom p]
  | .neg a => neg a :: sub a
  | .meet a b => meet a b :: (sub a ++ sub b)
  | .app m a => app m a :: sub a
  | .untilF a b => untilF a b :: (sub a ++ sub b)

theorem self_mem (a : F) : a ∈ sub a := by
  cases a <;> exact .head _

def Covered (fs : List F) (a : F) := ∀ b, b ∈ sub a → b ∈ fs

theorem truth (fs : List F) (seed : W) (a : F) (cover : Covered fs a)
    (t : Nat) (h : History fs) :
    (h.atTime t).v a ↔ eval (frame fs seed) (val fs) a t h := by
  induction a generalizing t h with
  | atom _ => exact Iff.rfl
  | neg _ ih =>
    exact ((h.atTime t).no _).trans (not_congr (ih (fun _ m => cover _ (.tail _ m)) t h))
  | meet _ _ ih jh =>
    exact ((h.atTime t).both _ _).trans
      (and_congr (ih (fun _ m => cover _ (.tail _ (in_join.mpr (.inl m)))) t h)
        (jh (fun _ m => cover _ (.tail _ (in_join.mpr (.inr m)))) t h))
  | app m a ih =>
    have c : Covered fs a := fun _ p => cover _ (.tail _ p)
    cases m with
    | next => exact (x_truth (c _ (self_mem _)) t h).trans (ih c (t+1) h)
    | modal r =>
      exact (modal_truth fs r a t h).trans
        ⟨fun p k e => (ih c t k).mp (p k e),fun p k e => (ih c t k).mpr (p k e)⟩
  | untilF a b ih jh =>
    have g := ih (fun _ m => cover _ (.tail _ (in_join.mpr (.inl m))))
    have s := jh (fun _ m => cover _ (.tail _ (in_join.mpr (.inr m))))
    refine (u_truth (cover _ (self_mem _)) t h).trans ?_
    constructor
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(g u h).mp p,fun j l r => (s j h).mp (q j l r)⟩
    · rintro ⟨u,tu,p,q⟩
      exact ⟨u,tu,(g u h).mpr p,fun j l r => (s j h).mpr (q j l r)⟩

theorem countermodel {a : F} (n : ¬Provable a) :
    ∃ (H : Type) (s : Auxiliary H) (v : Val H) (h : H), ¬eval s v a 0 h := by
  obtain ⟨x,nx⟩ := original.counterpoint n
  obtain ⟨h,e⟩ := (paths (sub a)).at_zero x
  refine ⟨_,frame (sub a) x,val (sub a),h,?_⟩
  intro p
  have yes := (truth (sub a) x a (fun _ m => m) 0 h).mpr p
  rw [e] at yes
  exact nx yes

theorem original_complete (a : F) :
    (∀ (H : Type) (s : Auxiliary H), Valid s a) ↔ Provable a := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro n
    obtain ⟨H,s,v,h,e⟩ := countermodel n
    exact e (all H s v 0 h)
  · exact fun p _ s => sound s p

/-- No assumption of two-agent completeness. -/
theorem repaired_complete (a : F) : ExactValid a ↔ Repaired a := by
  rw [Pair.erase_valid_iff,original_complete,elimination]

theorem exact_countermodel {a : F} (n : ¬Repaired a) :
    ∃ (H : Type) (s : Auxiliary H) (v : Val H) (h : H), Exact s ∧ ¬eval s v a 0 h := by
  obtain ⟨H,s,v,h,fail⟩ := countermodel (a := erase a) (fun p => n ((elimination a).mpr p))
  refine ⟨H,Pair.reduct (Pair.expand s),v,h,Pair.reduct_exact _,?_⟩
  intro yes
  have u := (Pair.eval_up _ v a 0 h).mpr yes
  have d := (Pair.eval_down s v (Pair.up a) 0 h).mp u
  rw [Pair.round_trip] at d
  exact fail d

theorem pair_fragment (a : F) :
    Pair.Valid2 (Pair.up a) ↔ Pair.Theorem2 (Pair.up a) := by
  rw [← Pair.valid_iff,← Pair.proof_iff,repaired_complete]

/-- For extensions closed under the rules of Definition 5, containing all
    valid formulae is equivalent to proving every instance of the scheme. -/
theorem repair_criterion (T : Theory) (norm : Normal T)
    (ind : ∀ {c a} (b : F), T.v (arr c (meet (neg a) (X c))) →
      T.v (arr c (neg (untilF a b)))) :
    (∀ a, ExactValid a → T.v a) ↔ (∀ a, T.v (Singleton.reverse a)) := by
  constructor
  · exact fun complete a => complete _ (repaired_sound (.rev a))
  · intro rev a valid
    have p := (repaired_complete a).mp valid
    clear valid
    induction p with
    | old q => exact T.base q
    | rev b => exact rev b
    | mp _ _ h k => exact T.mp h k
    | nec m _ h => exact norm m h
    | uind b _ h => exact ind b h
end Foundations.Canonical

