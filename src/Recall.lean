set_option autoImplicit false
namespace Foundations.Recall

abbrev Slice (H : Type) := Nat → H → H → Prop
variable {H I : Type} {r : Slice H}

structure Memory (r : Slice H) : Prop where
  eqv : ∀ t, Equivalence (r t)
  back : ∀ t h k, r (t+1) h k → r t h k

-- D0 is built into the types. D3 defines joint as intersection.
structure Expansion (I : Type) (r : Slice H) where
  act : I → Slice H
  ought : I → Slice H
  boxEq : ∀ t, Equivalence (r t)
  actEq : ∀ i t, Equivalence (act i t)
  d1 : ∀ i t h k, act i t h k → r t h k
  d2 : ∀ t h (f : I → H), (∀ i, r t h (f i)) →
    ∃ u, r t h u ∧ ∀ i, act i t (f i) u
  d4 : ∀ t h k, r (t+1) h k → ∀ i, act i t h k
  d5 : ∀ i t h k, ought i t h k → r t h k
  d6 : ∀ i t h, ∃ k, ought i t h k
  d7 : ∀ i t h k u, ought i t h k → act i t k u → ought i t h u
  d8 : ∀ i t h k u, r t h k → ought i t k u → ought i t h u

theorem forget (i : I) (d : Expansion I r) : Memory r :=
  ⟨d.boxEq,fun t h k p => d.d1 i t h k (d.d4 t h k p i)⟩

def extend (I : Type) (m : Memory r) : Expansion I r where
  act := fun _ => r
  ought := fun _ => r
  boxEq := m.eqv
  actEq := fun _ => m.eqv
  d1 := fun _ _ _ _ p => p
  d2 := fun t h _ f => ⟨h, (m.eqv t).refl h,fun i => (m.eqv t).symm (f i)⟩
  d4 := fun t h k p _ => m.back t h k p
  d5 := fun _ _ _ _ p => p
  d6 := fun _ t h => ⟨h,(m.eqv t).refl h⟩
  d7 := fun _ t _ _ _ p q => (m.eqv t).trans p q
  d8 := fun _ t _ _ _ p q => (m.eqv t).trans p q

theorem past (m : Memory r) (s t : Nat) (h k : H) (le : s ≤ t)
    (p : r t h k) : r s h k := by
  induction le with
  | refl => exact p
  | step _ ih => exact ih (m.back _ _ _ p)

def ByState (r : Slice H) : Prop :=
  ∃ (L : Type) (state : Nat → H → L),
    (∀ t u h k, state t h = state u k → t = u) ∧
    (∀ t h k, state (t+1) h = state (t+1) k → state t h = state t k) ∧
    (∀ t h k, r t h k ↔ state t h = state t k)

theorem states : ByState r ↔ Memory r := by
  constructor
  · rintro ⟨_,_,_,back,e⟩
    refine ⟨fun t => ⟨?_,?_,?_⟩,?_⟩
    · exact fun h => (e t h h).mpr rfl
    · exact fun {h k} p => (e t k h).mpr ((e t h k).mp p).symm
    · exact fun {h k u} p q => (e t h u).mpr (((e t h k).mp p).trans ((e t k u).mp q))
    · exact fun t h k p => (e t h k).mpr (back t h k ((e _ h k).mp p))
  · intro m
    let state := fun t h => (t,r t h)
    have e : ∀ t h k, r t h k ↔ state t h = state t k := by
      intro t h k
      have a := m.eqv t
      constructor
      · intro p
        exact Prod.ext rfl (funext fun u => propext
          ⟨fun q => a.trans (a.symm p) q, fun q => a.trans p q⟩)
      · intro p
        have w : r t h = r t k := congrArg Prod.snd p
        exact (congrFun w k).mpr (a.refl k)
    exact ⟨_,state,fun _ _ _ _ p => congrArg Prod.fst p,
      fun t h k p => (e _ _ _).mp (m.back t h k ((e _ _ _).mpr p)),e⟩

-- Source uses guard U target. Destination has U(target, guard).
inductive KForm where
  | atom (p : Nat)
  | neg (a : KForm)
  | conj (a b : KForm)
  | know (a : KForm)
  | next (a : KForm)
  | untilF (guard goal : KForm)

inductive BForm where
  | atom (p : Nat)
  | neg (a : BForm)
  | conj (a b : BForm)
  | box (a : BForm)
  | next (a : BForm)
  | untilF (goal guard : BForm)

def tr : KForm → BForm
  | .atom p => .atom p
  | .neg a => .neg (tr a)
  | .conj a b => .conj (tr a) (tr b)
  | .know a => .box (tr a)
  | .next a => .next (tr a)
  | .untilF a b => .untilF (tr b) (tr a)

abbrev Val (H : Type) := Nat → Nat → H → Prop

def src (s : Slice H) (v : Val H) : KForm → Nat → H → Prop
  | .atom p => v p
  | .neg a => fun t h => ¬ src s v a t h
  | .conj a b => fun t h => src s v a t h ∧ src s v b t h
  | .know a => fun t h => ∀ k, s t h k → src s v a t k
  | .next a => fun t h => src s v a (t+1) h
  | .untilF a b => fun t h => ∃ u, t ≤ u ∧ src s v b u h ∧
       ∀ j, t ≤ j → j < u → src s v a j h

def dst (s : Slice H) (v : Val H) : BForm → Nat → H → Prop
  | .atom p => v p
  | .neg a => fun t h => ¬ dst s v a t h
  | .conj a b => fun t h => dst s v a t h ∧ dst s v b t h
  | .box a => fun t h => ∀ k, s t h k → dst s v a t k
  | .next a => fun t h => dst s v a (t+1) h
  | .untilF b a => fun t h => ∃ u, t ≤ u ∧ dst s v b u h ∧
       ∀ j, t ≤ j → j < u → dst s v a j h

theorem preserve (s : Slice H) (v : Val H) (f : KForm) :
    dst s v (tr f) = src s v f := by
  induction f <;> simp_all only [tr,dst,src]

theorem sat (i : I) (f : KForm) (t : Nat) (h : H) :
    (∃ (s : Slice H) (v : Val H), ByState s ∧ src s v f t h) ↔
    (∃ (s : Slice H) (v : Val H), Nonempty (Expansion I s) ∧ dst s v (tr f) t h) := by
  constructor
  · rintro ⟨s,v,b,p⟩
    exact ⟨s,v,⟨extend I (states.mp b)⟩,by rw [preserve]; exact p⟩
  · rintro ⟨s,v,⟨d⟩,p⟩
    rw [preserve] at p
    exact ⟨s,v,states.mpr (forget i d),p⟩

end Foundations.Recall
