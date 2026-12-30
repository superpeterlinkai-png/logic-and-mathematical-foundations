/- Rong and Ding, arXiv:2510.22175v3, Definitions 1, 3–6.
   The one-agent Hilbert calculus is sound on a larger class of frames. -/
set_option autoImplicit false
namespace Foundations.Singleton

inductive Rel where
  | box | one | joint | ought

inductive Op where
  | modal (m : Rel)
  | next

inductive F where
  | atom (id : Nat)
  | neg (a : F)
  | meet (a b : F)
  | app (m : Op) (a : F)
  | untilF (goal guard : F)

open F

def arr (a b : F) := neg (meet a (neg b))
def joinF (a b : F) := neg (meet (neg a) (neg b))
def equivF (a b : F) := meet (arr a b) (arr b a)
def atR (m : Rel) := app (.modal m)
def X := app .next
def dia (a : F) := neg (atR .box (neg a))

/-- All Boolean valuations of the propositional skeleton. -/
def PC (a : F) : Prop :=
  ∀ v : F → Prop, (∀ b, v (neg b) ↔ ¬v b) →
    (∀ b c, v (meet b c) ↔ v b ∧ v c) → v a

/-- Definition 5 with a singleton index set. K and Nec include X. -/
inductive Provable : F → Prop where
  | pc (a : F) : PC a → Provable a
  | dist (m : Op) (a b : F) :
      Provable (arr (app m (arr a b)) (arr (app m a) (app m b)))
  | refl (m : Rel) (hm : m ≠ .ought) (a : F) : Provable (arr (atR m a) a)
  | four (m : Rel) (hm : m ≠ .ought) (a : F) :
      Provable (arr (atR m a) (atR m (atR m a)))
  | five (m : Rel) (hm : m ≠ .ought) (a : F) :
      Provable (arr (neg (atR m a)) (atR m (neg (atR m a))))
  | a1 (a : F) : Provable (arr (atR .box a) (atR .one a))
  | a2 (a : F) : Provable (arr (dia (atR .one a)) (dia (atR .one a)))
  | a3 (a : F) : Provable (arr (atR .one a) (atR .joint a))
  | a4 (a : F) : Provable (arr (atR .joint (X a)) (X (atR .box a)))
  | a5 (a : F) : Provable (arr (atR .box a) (atR .ought a))
  | a6 (a : F) : Provable (arr (atR .ought a) (neg (atR .ought (neg a))))
  | a7 (a : F) : Provable (arr (atR .ought a) (atR .ought (atR .one a)))
  | a8 (a : F) : Provable (arr (atR .ought a) (atR .box (atR .ought a)))
  | xfunc (a : F) : Provable (equivF (X a) (neg (X (neg a))))
  | ufix (a b : F) : Provable (equivF (untilF a b) (joinF a (meet b (X (untilF a b)))))
  | uind {c a : F} (b : F) : Provable (arr c (meet (neg a) (X c))) →
      Provable (arr c (neg (untilF a b)))
  | mp {a b : F} : Provable a → Provable (arr a b) → Provable b
  | nec (m : Op) {a : F} : Provable a → Provable (app m a)

/-- D0 is built into time slices. The joint relation is explicitly an equivalence.
    D2 is expressed by choosing one representative of the only selected action. -/
structure Auxiliary (H : Type) where
  inhabited : Nonempty H
  r : Rel → Nat → H → H → Prop
  eqv : ∀ m, m ≠ .ought → ∀ t, Equivalence (r m t)
  d1 : ∀ t h k, r .one t h k → r .box t h k
  d2 : ∀ t h k, r .box t h k → ∃ u, r .box t h u ∧ r .one t k u
  d3sub : ∀ t h k, r .joint t h k → r .one t h k
  d4 : ∀ t h k, r .box (t+1) h k → r .joint t h k
  d5 : ∀ t h k, r .ought t h k → r .box t h k
  d6 : ∀ t h, ∃ k, r .ought t h k
  d7 : ∀ t h k u, r .ought t h k → r .one t k u → r .ought t h u
  d8 : ∀ t h k u, r .box t h k → r .ought t k u → r .ought t h u

variable {H : Type} (s : Auxiliary H)

def Exact : Prop := ∀ t h k, s.r .one t h k → s.r .joint t h k

abbrev Val (H : Type) := Nat → Nat → H → Prop

def eval (v : Val H) : F → Nat → H → Prop
  | .atom p => v p
  | .neg a => fun t h => ¬eval v a t h
  | .meet a b => fun t h => eval v a t h ∧ eval v b t h
  | .app (.modal m) a => fun t h => ∀ k, s.r m t h k → eval v a t k
  | .app .next a => fun t h => eval v a (t+1) h
  | .untilF a b => fun t h =>
      ∃ u, t ≤ u ∧ eval v a u h ∧ ∀ j, t ≤ j → j < u → eval v b j h

def Valid (a : F) : Prop := ∀ v t h, eval s v a t h

theorem arrow (v : Val H) (t : Nat) (h : H) (a b : F) :
    eval s v (arr a b) t h ↔ (eval s v a t h → eval s v b t h) :=
  ⟨fun p q => Classical.byContradiction fun n => p ⟨q, n⟩,
    fun p q => q.2 (p q.1)⟩

theorem disj (v : Val H) (t : Nat) (h : H) (a b : F) :
    eval s v (joinF a b) t h ↔ (eval s v a t h ∨ eval s v b t h) := by
  constructor
  · intro p
    exact Classical.byContradiction fun n =>
      p ⟨fun x => n (.inl x), fun y => n (.inr y)⟩
  · intro p q
    exact p.elim q.1 q.2

theorem equiv_eval (v : Val H) (t : Nat) (h : H) (a b : F) :
    eval s v (equivF a b) t h ↔ (eval s v a t h ↔ eval s v b t h) := by
  change (eval s v (arr a b) t h ∧ eval s v (arr b a) t h) ↔ _
  rw [arrow, arrow]
  exact ⟨fun p => ⟨p.1,p.2⟩, fun p => ⟨p.mp,p.mpr⟩⟩

theorem until_step (v : Val H) (t : Nat) (h : H) (a b : F) :
    eval s v (untilF a b) t h ↔
      eval s v a t h ∨ (eval s v b t h ∧ eval s v (untilF a b) (t+1) h) := by
  constructor
  · rintro ⟨u,tu,g,q⟩
    cases Nat.eq_or_lt_of_le tu with
    | inl e => exact .inl (e.symm ▸ g)
    | inr lt => exact .inr ⟨q t (Nat.le_refl t) lt, u, lt, g,
        fun j tj ju => q j (Nat.le_of_succ_le tj) ju⟩
  · intro p
    cases p with
    | inl g => exact ⟨t,Nat.le_refl t,g,fun _ tj jt => False.elim (Nat.not_lt_of_ge tj jt)⟩
    | inr q =>
      obtain ⟨b0,u,tu,g,b1⟩ := q
      refine ⟨u,Nat.le_of_succ_le tu,g,?_⟩
      intro j tj ju
      exact (Nat.eq_or_lt_of_le tj).elim (fun e => e ▸ b0) (fun lt => b1 j lt ju)

theorem until_induction (a b c : F) (p : Valid s (arr c (meet (neg a) (X c)))) :
    Valid s (arr c (neg (untilF a b))) := by
  intro v t h
  apply (arrow s v t h _ _).mpr
  intro now future
  have step : ∀ j, eval s v c j h → ¬eval s v a j h ∧ eval s v c (j+1) h :=
    fun j => (arrow s v j h _ _).mp (p v j h)
  have keep : ∀ u, t ≤ u → eval s v c u h := by
    intro u tu
    induction tu with
    | refl => exact now
    | step _ ih => exact (step _ ih).2
  obtain ⟨u,tu,g,_⟩ := future
  exact (step u (keep u tu)).1 g

theorem sound {a : F} (proof : Provable a) : Valid s a := by
  induction proof with
  | pc _ valid =>
    exact fun v t h => valid (fun b => eval s v b t h) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  | dist m a b =>
    intro v t h
    rw [arrow, arrow]
    cases m with
    | next => exact (arrow s v (t+1) h a b).mp
    | modal r => exact fun p q k hk => (arrow s v t k a b).mp (p k hk) (q k hk)
  | refl m hm _ =>
    exact fun v t h => (arrow s v t h _ _).mpr fun p => p h ((s.eqv m hm t).refl h)
  | four m hm _ =>
    exact fun v t h => (arrow s v t h _ _).mpr fun p _ hk u ku => p u ((s.eqv m hm t).trans hk ku)
  | five m hm _ =>
    intro v t h
    have e := s.eqv m hm t
    exact (arrow s v t h _ _).mpr fun p _ hk q => p fun u hu => q u (e.trans (e.symm hk) hu)
  | a1 _ => exact fun v t h => (arrow s v t h _ _).mpr fun p k hk => p k (s.d1 t h k hk)
  | a2 _ => exact fun v t h => (arrow s v t h _ _).mpr id
  | a3 _ => exact fun v t h => (arrow s v t h _ _).mpr fun p k hk => p k (s.d3sub t h k hk)
  | a4 _ => exact fun v t h => (arrow s v t h _ _).mpr fun p k hk => p k (s.d4 t h k hk)
  | a5 _ => exact fun v t h => (arrow s v t h _ _).mpr fun p k hk => p k (s.d5 t h k hk)
  | a6 _ =>
    intro v t h
    obtain ⟨k,hk⟩ := s.d6 t h
    exact (arrow s v t h _ _).mpr fun p q => q k hk (p k hk)
  | a7 _ =>
    exact fun v t h => (arrow s v t h _ _).mpr
      fun p k hk u ku => p u (s.d7 t h k u hk ku)
  | a8 _ =>
    exact fun v t h => (arrow s v t h _ _).mpr
      fun p k hk u ku => p u (s.d8 t h k u hk ku)
  | xfunc _ =>
    exact fun v t h => (equiv_eval s v t h _ _).mpr
      ⟨fun p q => q p, fun p => Classical.byContradiction p⟩
  | ufix a b =>
    intro v t h
    rw [equiv_eval, disj]
    exact until_step s v t h a b
  | uind b _ ih => exact until_induction s _ b _ ih
  | mp _ _ hp hq => exact fun v t h => (arrow s v t h _ _).mp (hq v t h) (hp v t h)
  | nec m _ ih =>
    intro v t h
    cases m with
    | next => exact ih v (t+1) h
    | modal _ => exact fun k _ => ih v t k

def reverse (a : F) := arr (atR .joint a) (atR .one a)
def theta := reverse (atom 0)

theorem reverse_valid (exactD3 : Exact s) (a : F) : Valid s (reverse a) :=
  fun v t h => (arrow s v t h _ _).mpr fun p k hk => p k (exactD3 t h k hk)

theorem correspondence : Valid s theta ↔ Exact s := by
  constructor
  · intro valid t h k hk
    let v : Val H := fun _ _ u => s.r .joint t h u
    have allJoint : eval s v (atR .joint (atom 0)) t h := fun _ p => p
    exact (arrow s v t h _ _).mp (valid v t h) allJoint k hk
  · exact fun e => reverse_valid s e (atom 0)

/-- Direction used by the proof of Lemma 4 and at the end of Section 4.3. -/
def Image : Prop :=
  ∃ (K : Type) (d : Auxiliary K), Exact d ∧ ∃ π : K → H,
    (∀ h, ∃ x, π x = h) ∧
    (∀ m t x y, d.r m t x y → s.r m t (π x) (π y)) ∧
    (∀ m t x k, s.r m t (π x) k → ∃ y, π y = k ∧ d.r m t x y)

theorem image_iff_exact : Image s ↔ Exact s := by
  constructor
  · rintro ⟨K,d,e,π,onto,forth,back⟩ t h k hk
    obtain ⟨x,rfl⟩ := onto h
    obtain ⟨y,rfl,xy⟩ := back .one t x k hk
    exact forth .joint t x y (e t x y xy)
  · intro e
    exact ⟨H,s,e,id,fun h => ⟨h,rfl⟩,fun _ _ _ _ p => p,fun _ _ _ k p => ⟨k,rfl,p⟩⟩

def split (t : Nat) (h k : Bool) : Prop := t = 0 ∨ h = k

theorem split_equivalence (t : Nat) : Equivalence (split t) := by
  refine ⟨fun _ => .inr rfl, ?_, ?_⟩
  · exact fun {_ _} p => p.elim Or.inl (fun e => .inr e.symm)
  · exact fun {_ _ _} p q => p.elim Or.inl fun e =>
      q.elim Or.inl fun f => .inr (e.trans f)

def two : Auxiliary Bool where
  inhabited := ⟨false⟩
  r := fun m t h k => match m with
    | .joint => h = k
    | _ => split t h k
  eqv := by
    intro m _ t
    cases m with
    | joint => exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    | _ => exact split_equivalence t
  d1 := fun _ _ _ p => p
  d2 := fun _ _ k p => ⟨k,p,Or.inr rfl⟩
  d3sub := fun _ _ _ p => Or.inr p
  d4 := fun t _ _ p => p.elim (fun e => False.elim (Nat.succ_ne_zero t e)) id
  d5 := fun _ _ _ p => p
  d6 := fun _ h => ⟨h,Or.inr rfl⟩
  d7 := fun t _ _ _ p q => (split_equivalence t).trans p q
  d8 := fun t _ _ _ p q => (split_equivalence t).trans p q

def witness : Val Bool := fun p t h => p = 0 ∧ t = 0 ∧ h = true

theorem strict : ¬ Exact two :=
  fun e => Bool.false_ne_true (Eq.symm (e 0 true false (.inl rfl)))

theorem no_image : ¬ Image two :=
  fun p => strict ((image_iff_exact two).mp p)

theorem fails : ¬ eval two witness theta 0 true := by
  intro p
  have joint : eval two witness (atR .joint (atom 0)) 0 true :=
    fun _ hk => ⟨rfl,rfl,Eq.symm hk⟩
  have one := (arrow two witness 0 true _ _).mp p joint
  exact Bool.false_ne_true (one false (.inl rfl)).2.2

theorem unprovable : ¬ Provable theta :=
  fun p => fails (sound two p witness 0 true)

theorem incompleteness :
    (∀ (K : Type) (f : Auxiliary K), Exact f → Valid f theta) ∧ ¬ Provable theta :=
  ⟨fun _ f e => reverse_valid f e (atom 0), unprovable⟩

end Foundations.Singleton
