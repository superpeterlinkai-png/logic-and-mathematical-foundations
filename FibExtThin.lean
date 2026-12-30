import FibSplit
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree Polarity LinearSplit
variable {H D : Type} {s : Slice H} {v : Val H} {h : H} {r : Slice D}
  {a q : BForm} {π : D → H}

/-- Histories are determined by their classes through all finite times.
    DTDS permits distinct histories that stay equivalent forever. -/
def Distinct (s : Slice H) := ∀ g w, (∀ t, s t g w) → g=w

theorem fan_dist : Distinct fan := fun _ _ d => fan_distinct d

theorem once_left : ¬Sharp.Splits fan none := by
  intro z
  obtain ⟨t,w,_,u,b⟩ := z (some 0) (fun _ b => ⟨fun _ => b,fun _ => trivial⟩) 1
  cases w with
  | none => exact Nat.not_succ_le_zero _ ((u 1 (Nat.le_refl _)).mpr trivial)
  | some i =>
    have k : i=0 := by
      have a : ¬1 ≤ i := fun c => Nat.not_succ_le_zero _ ((u 1 (Nat.le_refl _)).mpr c)
      omega
    exact b (k ▸ (LinearSplit.memory.eqv t).refl _)

/-- The negative outer boxes, if present, all have the same argument q.
    All boxes strictly inside another are positive. -/
def Thin (q : BForm) : Bool → BForm → Prop
  | _, .atom _ => True
  | p, .neg f => Thin q (!p) f
  | p, .next f => Thin q p f
  | p, .box f => (p=true ∨ f=q) ∧ mono p f
  | p, .conj f g | p, .untilF f g => Thin q p f ∧ Thin q p g

theorem clear (z : (scopes a).length=0) (p : Bool) (q : BForm) : Thin q p a := by
  induction a generalizing p with
  | atom _ => trivial
  | neg _ ih | next _ ih => exact ih z _
  | box f _ => exact False.elim (Nat.succ_ne_zero _ z)
  | conj x y ih jh | untilF x y ih jh =>
    change (scopes x ++ scopes y).length=0 at z
    rw [List.length_append] at z
    exact ⟨ih (by omega) _,jh (by omega) _⟩

theorem one (z : (scopes a).length≤1) (p : Bool) : ∃ q, Thin q p a := by
  induction a generalizing p with
  | atom _ => exact ⟨atom 0,trivial⟩
  | neg _ ih | next _ ih => exact ih z _
  | box f _ =>
    change (scopes f).length+1≤1 at z
    exact ⟨f,.inr rfl,empty (List.length_eq_zero.mp (by omega)) p⟩
  | conj x y ih jh | untilF x y ih jh =>
    change (scopes x ++ scopes y).length≤1 at z
    rw [List.length_append] at z
    by_cases b : (scopes x).length=0
    · obtain ⟨q,r⟩ := jh (by omega) p
      exact ⟨q,clear b p q,r⟩
    obtain ⟨q,r⟩ := ih (by omega) p
    exact ⟨q,r,clear (a:=y) (by omega) p q⟩

theorem two (z : (scopes a).length≤2) (p : Bool) :
    inside false p a ∨ ∃ q, Thin q p a := by
  induction a generalizing p with
  | atom _ => exact .inl trivial
  | neg _ ih | next _ ih => exact ih z _
  | box f _ =>
    change (scopes f).length+1≤2 at z
    rcases single (a:=f) (by omega) with u|u <;> cases p
    · exact .inl u
    · exact .inr ⟨f,.inr rfl,u⟩
    · exact .inr ⟨f,.inr rfl,u⟩
    · exact .inl u
  | conj x y ih jh | untilF x y ih jh =>
    change (scopes x ++ scopes y).length≤2 at z
    rw [List.length_append] at z
    by_cases b : (scopes x).length≤1
    · by_cases c : (scopes y).length≤1
      · exact .inl ⟨no_inner b _ _,no_inner c _ _⟩
      rcases jh (by omega) p with d|⟨q,r⟩
      · exact .inl ⟨no_inner b _ _,d⟩
      exact .inr ⟨q,clear (a:=x) (by omega) p q,r⟩
    rcases ih (by omega) p with d|⟨q,r⟩
    · exact .inl ⟨d,no_inner (a:=y) (by omega) _ _⟩
    exact .inr ⟨q,r,clear (a:=y) (by omega) p q⟩

def Down (s : Slice H) (r : Slice D) (π : D → H) :=
  ∀ t g w, r t g w → s t (π g) (π w)

theorem down (u : Down s r π) (v : Val H) (a : BForm) (t : Nat) (g : D) :
    (mono true a → dst s v a t (π g) → dst r (Sample.atoms v π) a t g) ∧
    (mono false a → dst r (Sample.atoms v π) a t g → dst s v a t (π g)) := by
  induction a generalizing t g with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e b => e ((ih t g).2 z b),fun z e b => e ((ih t g).1 z b)⟩
  | next _ ih => exact ih _ g
  | box _ ih =>
    exact ⟨fun z e w b => (ih t w).1 z.2 (e _ (u t g w b)),fun z => Bool.noConfusion z.1⟩
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih t g).1 z.1 e.1,(jh t g).1 z.2 e.2⟩,
      fun z e => ⟨(ih t g).2 z.1 e.1,(jh t g).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,b⟩ => ⟨n,l,(ih n g).1 z.1 e,fun j d c => (jh j g).1 z.2 (b j d c)⟩,
      fun z ⟨n,l,e,b⟩ => ⟨n,l,(ih n g).2 z.1 e,fun j d c => (jh j g).2 z.2 (b j d c)⟩⟩

def Tests (s : Slice H) (v : Val H) (q : BForm) (r : Slice D) (π : D → H) (g : D) :=
  ∀ t, (∀ w, r t g w → dst s v q t (π w)) → dst s v (box q) t (π g)

theorem thin_transfer {g : D} (u : Down s r π) (b : Tests s v q r π g) (a : BForm) (t : Nat) :
    (Thin q true a → dst s v a t (π g) → dst r (Sample.atoms v π) a t g) ∧
    (Thin q false a → dst r (Sample.atoms v π) a t g → dst s v a t (π g)) := by
  induction a generalizing t with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e c => e ((ih t).2 z c),fun z e c => e ((ih t).1 z c)⟩
  | next _ ih => exact ih _
  | box f _ =>
    refine ⟨fun z e w l => (down u v f t w).1 z.2 (e _ (u t g w l)),?_⟩
    intro z e
    have d : f=q := z.1.resolve_left (by decide)
    subst f
    exact b t (fun w l => (down u v q t w).2 z.2 (e w l))
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih t).1 z.1 e.1,(jh t).1 z.2 e.2⟩,
      fun z e => ⟨(ih t).2 z.1 e.1,(jh t).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,c⟩ => ⟨n,l,(ih n).1 z.1 e,fun j d f => (jh j).1 z.2 (c j d f)⟩,
      fun z ⟨n,l,e,c⟩ => ⟨n,l,(ih n).2 z.1 e,fun j d f => (jh j).2 z.2 (c j d f)⟩⟩

/-- One witness is sampled at each time and made a singleton at the
    next time. All universal requirements continue to hold by restriction. -/
theorem thin_model (m : Memory s) (e : dst s v a 0 h) (z : Thin q true a) :
    ∃ w, dst fan w a 0 none := by
  have pick (t : Nat) : ∃ w, s t h w ∧ (dst s v q t w → dst s v (box q) t h) := by
    by_cases b : ∃ w, s t h w ∧ ¬dst s v q t w
    · obtain ⟨w,u,l⟩ := b
      exact ⟨w,u,fun y => False.elim (l y)⟩
    exact ⟨h,(m.eqv t).refl _,fun _ w u => Classical.byContradiction fun y => b ⟨w,u,y⟩⟩
  let p : Option Nat → H := fun x => x.elim h (fun t => Classical.choose (pick t))
  have d (i : Nat) : s i h (p (some i)) ∧
      (dst s v q i (p (some i)) → dst s v (box q) i h) := Classical.choose_spec (pick i)
  have heart (t : Nat) (x : Option Nat) (l : HoldsTo t x) : s t h (p x) := by
    cases x with
    | none => exact (m.eqv t).refl _
    | some i => exact past m t i _ _ l (d i).1
  have u : Down s fan p := by
    intro t x y b
    by_cases l : HoldsTo t x
    · exact (m.eqv _).trans ((m.eqv _).symm (heart _ _ l))
        (heart _ _ ((b t (Nat.le_refl _)).mp l))
    have k : ¬HoldsTo t y := fun j => l ((b t (Nat.le_refl _)).mpr j)
    suffices x=y by rw [this];exact (m.eqv _).refl _
    cases x with
    | none => exact False.elim (l trivial)
    | some i =>
      cases y with
      | none => exact False.elim (k trivial)
      | some j =>
        change ¬t≤i at l
        change ¬t≤j at k
        exact congrArg some (Nat.le_antisymm ((b i (by omega)).mp (Nat.le_refl _))
          ((b j (by omega)).mpr (Nat.le_refl _)))
  have c : Tests s v q fan p none :=
    fun t w => (d t).2 (w (some t) (fun _ b => ⟨fun _ => b,fun _ => trivial⟩))
  exact ⟨_,(thin_transfer u c a 0).1 z e⟩

end Foundations.FibExt
