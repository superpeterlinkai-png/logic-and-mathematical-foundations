import BridgeExtract
set_option autoImplicit false
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso
variable {f : BForm} {U : Nat → Pool f}

/-- One copy of each admissible departing class. n is its last time at the root. -/
structure Port (U : Nat → Pool f) where
  n : Nat
  V : Nat → Pool f
  prev : Prev R V
  ok : ∀ t, OK (V t)
  cov : (graph bit R V prev).Cover f
  incoming : ∀ u, V 0 u → ∃ y, U n y ∧ R y u

abbrev State (U : Nat → Pool f) := Option (Port U) × Row f

def level (U : Nat → Pool f) (t : Nat) : Option (Port U) → Pool f
  | none => U t
  | some d => fun x => d.n < t ∧ d.V (t-(d.n+1)) x

def parent (t : Nat) : Option (Port U) → Option (Port U)
  | none => none
  | some d => if d.n=t then none else some d

def build (U : Nat → Pool f) (p : Prev R U) : Graph (Option (Port U)) (State U) where
  color := Prod.fst
  lab x := bit x.2
  live t x := level U t x.1 x.2
  edge t x y := x.1=parent t y.1 ∧ R x.2 y.2
  parent := fun t _ _ _ _ a b e => a.1.trans ((congrArg (parent t) e).trans b.1.symm)
  prev := by
    rintro t ⟨_|d,y⟩ h
    · obtain ⟨x,l,r⟩ := p t y h
      exact ⟨(none,x),l,rfl,r⟩
    · change d.n<t+1 ∧ d.V (t+1-(d.n+1)) y at h
      by_cases u : d.n=t
      · rw [u,Nat.sub_self] at h
        obtain ⟨x,l,r⟩ := d.incoming y h.2
        rw [u] at l
        exact ⟨(none,x),l,(if_pos u).symm,r⟩
      · rw [show t+1-(d.n+1)=t-(d.n+1)+1 by omega] at h
        obtain ⟨x,l,r⟩ := d.prev _ y h.2
        exact ⟨(some d,x),⟨by change d.n<t;omega,l⟩,(if_neg u).symm,r⟩

theorem level_ok (z : ∀ t, OK (U t)) (t : Nat) (c : Option (Port U)) :
    OK (level U t c) := by
  cases c with
  | none => exact z t
  | some d =>
    intro x h
    have a : d.n<t := h.1
    rw [show level U t (some d)=d.V (t-(d.n+1)) from funext (fun q =>
      propext ⟨And.right,fun u => ⟨a,u⟩⟩)] at h ⊢
    exact d.ok _ x h

theorem checked (p : Prev R U) (z : ∀ t, OK (U t)) (a : BForm) (e : In (parts f) a) :
    (build U p).Check a := by
  induction a with
  | atom _ => trivial
  | neg a ih =>
    exact ⟨ih (fun x d => e x (.tail _ d)),fun n q h => level_ok z n q.1 q.2 h ⟨_,own e⟩⟩
  | conj a b ih jh =>
    exact ⟨ih (fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))),
      jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d))),
      fun n q h => level_ok z n q.1 q.2 h ⟨_,own e⟩⟩
  | box a ih =>
    refine ⟨ih (fun x d => e x (.tail _ d)),fun n q h => ?_⟩
    have v : bit q.2 (box a) ↔ ∀ y, level U n q.1 y → bit y a :=
      level_ok z n q.1 q.2 h ⟨_,own e⟩
    refine v.trans ⟨fun d u l b => d u.2 ?_,fun d y l => d (q.1,y) l rfl⟩
    change q.1=u.1 at b
    rw [b]
    exact l
  | next a ih => exact ⟨ih (fun x d => e x (.tail _ d)),fun _ _ _ h => h.2 ⟨_,own e⟩⟩
  | untilF b a ih jh =>
    exact ⟨ih (fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))),
      jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d))),
      fun _ _ _ h => h.2 ⟨_,own e⟩⟩

def Can {C Q : Type} (G : Graph C Q) (f : BForm) (n : Nat) (x : Q) :=
  ∃ y, G.Good f y n ∧ y n=x

theorem prepend {C Q : Type} {G : Graph C Q} {n : Nat} {x y : Q}
    (l : G.live n x) (d : G.edge n x y) (h : Can G f (n+1) y) : Can G f n x := by
  obtain ⟨p,z,rfl⟩ := h
  let q := fun t => if t=n then x else p t
  have e (t : Nat) (a : n+1 ≤ t) : p t=q t := (if_neg (show t ≠ n by omega)).symm
  refine ⟨q,⟨?_,G.tail _ e f z.2⟩,if_pos rfl⟩
  intro t a
  rw [←e (t+1) (by omega)]
  by_cases b : t=n
  · subst t
    rw [show q n=x from if_pos rfl]
    exact ⟨l,d⟩
  · rw [←e t (by omega)]
    exact z.1 t (by omega)

theorem slide {C Q : Type} {G : Graph C Q} {p : Prev R U}
    {x : Nat → Q} {y : Nat → State U} (a : BForm) (z : G.Fair x a)
    (k : Nat) (l : ∀ i b, G.lab (x i) b ↔ bit (y (i+k)).2 b) :
    (build U p).Fair y a := by
  induction a with
  | atom _ => trivial
  | neg _ ih | next _ ih | box _ ih => exact ih z
  | conj _ _ ih jh => exact ⟨ih z.1,jh z.2⟩
  | untilF b a ih jh =>
    refine ⟨ih z.1,jh z.2.1,fun t => ?_⟩
    obtain ⟨i,d,h⟩ := z.2.2 t
    exact ⟨i+k,by omega,h.imp (not_congr (l i _)).mp (l i _).mp⟩

end Foundations.Bridge
