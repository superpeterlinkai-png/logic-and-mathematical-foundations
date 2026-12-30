import LogCheck
/-! A fixed frame with two constrained levels on an extra branch. -/
set_option autoImplicit false
namespace Foundations.LogCheck
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical
variable {j n t : Nat}
abbrev W (j : Nat) := Sum Tree (Fin j × Fin j × Tree)
def origin (j : Nat) : W j := .inl root
def zone : W j → Option (Fin j)
  | .inl _ => none
  | .inr x => some x.1
def nextZone : W j → Option (Fin j)
  | .inl _ => none
  | .inr x => some x.2.1
def data : W j → Tree
  | .inl x => x
  | .inr x => x.2.2

def F (j : Nat) (t : Nat) (x y : W j) :=
  (1≤t → (zone x=none ↔ zone y=none)) ∧
  (2≤t → zone x=zone y) ∧
  (3≤t → nextZone x=nextZone y) ∧
  (zone x=none ∨ 4≤t → T t (data x) (data y))

theorem mem (j : Nat) : Memory (F j) := by
  constructor
  · intro t
    refine ⟨fun x => ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl,fun _ => (Tmem.eqv t).refl _⟩,?_,?_⟩
    · intro x y e
      refine ⟨fun b => (e.1 b).symm,fun b => (e.2.1 b).symm,fun b => (e.2.2.1 b).symm,?_⟩
      intro g
      by_cases u : 1≤t
      · exact (Tmem.eqv t).symm (e.2.2.2 (g.imp_left (e.1 u).mpr))
      exact fun _ h => by omega
    intro x y z a b
    refine ⟨fun u => (a.1 u).trans (b.1 u),fun u => (a.2.1 u).trans (b.2.1 u),fun u => (a.2.2.1 u).trans (b.2.2.1 u),?_⟩
    intro g
    by_cases u : 1≤t
    · exact (Tmem.eqv t).trans (a.2.2.2 g) (b.2.2.2 (g.imp_left (a.1 u).mp))
    exact fun _ h => by omega
  intro t x y e
  exact ⟨fun u => e.1 (by omega),fun u => e.2.1 (by omega),fun u => e.2.2.1 (by omega),fun g =>
    Tmem.back _ _ _ (e.2.2.2 (g.imp_right (fun l => by omega)))⟩

theorem start (x y : W j) : F j 0 x y :=
  ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ _ e => by omega⟩

theorem left (x y : Tree) (t : Nat) : F j t (.inl x) (.inl y) ↔ T t x y :=
  ⟨fun e => e.2.2.2 (.inl rfl),fun e => ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl,fun _ => e⟩⟩

theorem only_left {x : Tree} {y : W j} (u : 1≤t) (e : F j t (.inl x) y) :
    ∃ z : Tree, y=Sum.inl z ∧ T t x z := by
  cases y with
  | inl y => exact ⟨_,rfl,(left ..).mp e⟩
  | inr y => exact False.elim (Option.noConfusion ((e.1 u).mp rfl))

theorem only_right {i k : Fin j} {x : Tree} {y : W j} (u : 1≤t) (e : F j t (.inr (i,k,x)) y) :
    ∃ a b : Fin j, ∃ z : Tree, y=.inr (a,b,z) ∧ (2≤t → i=a) ∧
      (3≤t → k=b) ∧ (4≤t → T t x z) := by
  cases y with
  | inl y => exact False.elim (Option.noConfusion ((e.1 u).mpr rfl))
  | inr y => exact ⟨y.1,y.2.1,y.2.2,rfl,fun z => Option.some.inj (e.2.1 z),
      fun z => Option.some.inj (e.2.2.1 z),fun z => e.2.2.2 (.inr z)⟩

theorem one (i k b d : Fin j) (x y : Tree) : F j 1 (.inr (i,k,x)) (.inr (b,d,y)) := by
  simp [F,zone,nextZone]

theorem two (i k d : Fin j) (x y : Tree) : F j 2 (.inr (i,k,x)) (.inr (i,d,y)) := by
  simp [F,zone,nextZone]

theorem three (i k : Fin j) (x y : Tree) : F j 3 (.inr (i,k,x)) (.inr (i,k,y)) := by
  simp [F,zone,nextZone]

theorem more (i k : Fin j) (x y : Tree) (e : T t x y) :
    F j t (.inr (i,k,x)) (.inr (i,k,y)) :=
  ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl,fun _ => e⟩

/-- Replace only the first three coordinates, retaining the entire later tail. -/
def plug (a x : Tree) : Tree :=
  ⟨fun i => if i<3 then a.val i else x.val i,by
    obtain ⟨n,e⟩ := x.property
    exact ⟨n+3,fun i l => by simp [show ¬i<3 by omega,e i (by omega)]⟩⟩

theorem front (a x : Tree) : T 3 a (plug a x) := fun _ u => (if_pos u).symm
theorem tail (a x : Tree) (e : 3≤n) : (plug a x).val n=x.val n := if_neg (by omega)
theorem plug_eq {a x : Tree} (e : T 3 a x) : plug a x=x := by
  apply Subtype.eq;funext i
  exact if h : i<3 then (if_pos h).trans (e i h) else if_neg h

/-- At the defective node, each slot carries a nonempty family of source classes.
    These families may overlap or omit classes, depending on polarity. -/
structure Menu (j : Nat) where
  atSlot : Fin j → Fin j → Tree → Prop
  inhab : ∀ i k, ∃ a, atSlot i k a
  stable : ∀ i k a b, T 3 a b → atSlot i k a → atSlot i k b
  initial : ∀ i k a, atSlot i k a → T 1 root a

namespace Menu
variable (D : Menu j)
noncomputable def castIn (i k : Fin j) (x : Tree) : Tree :=
  if D.atSlot i k x then x else plug (D.inhab i k).choose x

noncomputable def read : W j → Tree
  | .inl x => x
  | .inr (i,k,x) => D.castIn i k x

theorem inside (i k : Fin j) (x : Tree) : D.atSlot i k (D.castIn i k x) := by
  unfold castIn;split
  · assumption
  exact D.stable i k _ _ (front _ _) (D.inhab i k).choose_spec

theorem onto (i k : Fin j) (x : Tree) (w : D.atSlot i k x) : D.castIn i k x=x := if_pos w

theorem later (i k : Fin j) (x y : Tree) (e : T t x y) (u : 3≤t) :
    T t (D.castIn i k x) (D.castIn i k y) := by
  have h := earlier Tmem e u
  unfold castIn
  by_cases b : D.atSlot i k x
  · rw [if_pos b,if_pos (D.stable i k _ _ h b)]
    exact e
  rw [if_neg b,if_neg (fun z => b (D.stable i k _ _ ((Tmem.eqv _).symm h) z))]
  intro n l
  by_cases a : n<3
  · exact ((front _ _ _ a).symm.trans (front _ _ _ a))
  rw [tail _ _ (by omega),tail _ _ (by omega)]
  exact e n l

theorem restore (i k : Fin j) (x z : Tree) (e : T t (D.castIn i k x) z) (u : 3≤t) :
    ∃ y, T t x y ∧ D.castIn i k y=z := by
  let y := plug x z
  have a : T 3 x y := front _ _ 
  refine ⟨y,?_,?_⟩
  · intro n l
    by_cases g : n<3
    · exact a n g
    have s : (D.castIn i k x).val n=x.val n := by
      unfold castIn;split
      · rfl
      exact tail _ _ (by omega)
    exact s.symm.trans ((e n l).trans (tail x z (by omega)).symm)
  have w := earlier Tmem e u
  unfold castIn at *
  by_cases b : D.atSlot i k x
  · rw [if_pos b] at w
    rw [if_pos (D.stable i k _ _ a b)]
    exact plug_eq w
  rw [if_neg b] at w
  rw [if_neg (fun l => b (D.stable i k _ _ ((Tmem.eqv _).symm a) l))]
  apply Subtype.eq;funext n
  by_cases g : n<3
  · exact (front _ _ _ g).symm.trans ((front _ _ _ g).trans (w n g))
  exact (tail _ _ (by omega)).trans (tail _ _ (by omega))

variable (v : Val Tree) (P N : List BForm)
structure Covers : Prop where
  ask : ∀ f ∈ N, ¬dst T v (box f) 1 root →
    ∃ i k a, D.atSlot i k a ∧ ¬dst T v f 1 a
  same : ∀ i k d a b, D.atSlot i k a → D.atSlot i d b → ∀ f ∈ P,
    dst T v (box f) 2 a → dst T v (box f) 2 b
  ask2 : ∀ i k a, D.atSlot i k a → ∀ f ∈ N, ¬dst T v (box f) 2 a →
    ∃ d b, D.atSlot i d b ∧ ¬dst T v f 2 b
  same3 : ∀ i k a b, D.atSlot i k a → D.atSlot i k b → ∀ f ∈ P,
    dst T v (box f) 3 a → dst T v (box f) 3 b

variable {P N v} {f : BForm}
theorem down (c : Covers D v P N) (a : f ∈ P) (x y : W j) (e : F j t x y)
    (b : dst T v (box f) t (D.read x)) : dst T v f t (D.read y) := by
  by_cases g : t=0
  · subst t;exact b _ (fun _ l => by omega)
  cases x with
  | inl x =>
    obtain ⟨z,rfl,d⟩ := only_left (by omega) e
    exact b z d
  | inr x =>
    rcases x with ⟨i,r,x⟩
    obtain ⟨k,d,u,rfl,w,w2,z⟩ := only_right (by omega) e
    by_cases q : t=1
    · subst t
      exact b _ ((Tmem.eqv _).trans ((Tmem.eqv _).symm (D.initial _ _ _ (D.inside i r x)))
        (D.initial _ _ _ (D.inside k d u)))
    have eq := w (by omega)
    subst k
    by_cases l : t=2
    · subst t
      exact c.same i r d _ _ (D.inside i r x) (D.inside i d u) _ a b _ ((Tmem.eqv _).refl _)
    have eq2 := w2 (by omega)
    subst d
    by_cases l' : t=3
    · subst t
      exact c.same3 i r _ _ (D.inside i r x) (D.inside i r u) _ a b _ ((Tmem.eqv _).refl _)
    exact b _ (D.later _ _ _ _ (z (by omega)) (by omega))

theorem up (c : Covers D v P N) (a : f ∈ N) (x : W j)
    (b : ¬dst T v (box f) t (D.read x)) :
    ∃ y, F j t x y ∧ ¬dst T v f t (D.read y) := by
  by_cases g : t=0
  · subst t
    exact byContradiction fun l => b fun z _ => byContradiction fun r =>
      l ⟨.inl z,start _ _,r⟩
  cases x with
  | inl x =>
    exact byContradiction fun l => b fun z e => byContradiction fun r => l ⟨.inl z,(left ..).mpr e,r⟩
  | inr x =>
    rcases x with ⟨i,r,x⟩
    by_cases q : t=1
    · subst t
      obtain ⟨k,g,y,e,d⟩ := c.ask f a
        (fun z => b ((equal Tmem (D.initial _ _ _ (D.inside i r x)) _ v).mp z))
      exact ⟨.inr (k,g,y),one _ _ _ _ _ _,by simp only [read,D.onto _ _ _ e];exact d⟩
    by_cases u : t=2
    · subst t
      obtain ⟨k,y,e,d⟩ := c.ask2 _ _ _ (D.inside i r x) _ a b
      exact ⟨.inr (i,k,y),two _ _ _ _ _,by simp only [read,D.onto _ _ _ e];exact d⟩
    apply byContradiction
    intro l
    apply b
    intro z e
    obtain ⟨y,k,hr⟩ := D.restore i r x z e (by omega)
    exact byContradiction fun h => l ⟨.inr (i,r,y),more _ _ _ _ k,by simp only [read,hr];exact h⟩

theorem follow (c : Covers D v P N) (a : BForm) (x : W j) (t : Nat) :
    let u := Sample.atoms v D.read
    ((∀ f ∈ demand false a, f ∈ P) → (∀ f ∈ demand true a, f ∈ N) →
      dst T v a t (D.read x) → dst (F j) u a t x) ∧
    ((∀ f ∈ demand true a, f ∈ P) → (∀ f ∈ demand false a, f ∈ N) →
      dst (F j) u a t x → dst T v a t (D.read x)) := by
  dsimp only
  induction a generalizing t x with
  | atom _ => exact ⟨fun _ _ => id,fun _ _ => id⟩
  | neg a ih => exact ⟨fun p n b z => b ((ih x t).2 p n z),fun p n b z => b ((ih x t).1 p n z)⟩
  | next _ ih => exact ih x (t+1)
  | conj a b ih jh =>
    constructor <;> intro p n e
    · exact ⟨(ih x t).1 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) e.1,
        (jh x t).1 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) e.2⟩
    exact ⟨(ih x t).2 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) e.1,
        (jh x t).2 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) e.2⟩
  | untilF a b ih jh =>
    constructor <;> intro p n <;> rintro ⟨k,l,w,z⟩
    · exact ⟨k,l,(ih x k).1 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) w,
        fun i u q => (jh x i).1 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) (z i u q)⟩
    exact ⟨k,l,(ih x k).2 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) w,
        fun i u q => (jh x i).2 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) (z i u q)⟩
  | box a ih =>
    constructor
    · intro p n e y u
      exact (ih y t).1 (fun _ w => p _ (.tail _ w)) n (D.down c (p a (.head _)) x y u e)
    intro p n e
    apply byContradiction
    intro b
    obtain ⟨y,l,w⟩ := D.up c (n a (.head _)) x b
    exact w ((ih y t).2 p (fun _ z => n _ (.tail _ z)) (e y l))
end Menu
end Foundations.LogCheck
