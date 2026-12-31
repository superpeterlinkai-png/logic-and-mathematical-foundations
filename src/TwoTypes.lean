import TwoSpine
set_option autoImplicit false
namespace Foundations.Layers
open Recall Recall.BForm Encoding
variable {C Q I : Type}

structure Graph (C Q : Type) where
  color : Q → C
  lab : Q → BForm → Prop
  live : Nat → Q → Prop
  edge : Nat → Q → Q → Prop
  parent : ∀ n x y a b, edge n x a → edge n y b → color a=color b → color x=color y
  prev : ∀ n y, live (n+1) y → ∃ x, live n x ∧ edge n x y

namespace Graph
variable (G : Graph C Q)

def Here (P : Q → Prop) := ∀ n q, G.live n q → P q
def Step (P : Q → Q → Prop) := ∀ n q u, G.edge n q u → P q u

def Check : BForm → Prop
  | .atom _ => True
  | .neg a => Check a ∧ G.Here (fun q => G.lab q (neg a) ↔ ¬G.lab q a)
  | .conj a b => Check a ∧ Check b ∧ G.Here
      (fun q => G.lab q (conj a b) ↔ G.lab q a ∧ G.lab q b)
  | .next a => Check a ∧ G.Step (fun q u => G.lab q (next a) ↔ G.lab u a)
  | .box a => Check a ∧ ∀ n q, G.live n q →
      (G.lab q (box a) ↔ ∀ u, G.live n u → G.color q=G.color u → G.lab u a)
  | .untilF b a => Check b ∧ Check a ∧ G.Step
      (fun q u => G.lab q (untilF b a) ↔ G.lab q b ∨ (G.lab q a ∧ G.lab u (untilF b a)))

def Fair (p : Nat → Q) : BForm → Prop
  | .atom _ => True
  | .neg a | .box a | .next a => Fair p a
  | .conj a b => Fair p a ∧ Fair p b
  | .untilF b a => Fair p b ∧ Fair p a ∧
      ∀ n, ∃ j, n ≤ j ∧ (¬ G.lab (p j) (untilF b a) ∨ G.lab (p j) b)

def Good (f : BForm) (p : Nat → Q) (t : Nat) :=
  (∀ n, t ≤ n → G.live n (p n) ∧ G.edge n (p n) (p (n+1))) ∧ G.Fair p f

theorem tail {p q : Nat → Q} (t : Nat) (e : ∀ n, t ≤ n → p n=q n)
    (f : BForm) (u : G.Fair p f) : G.Fair q f := by
  induction f with
  | atom _ => trivial
  | neg _ ih | next _ ih | box _ ih => exact ih u
  | conj _ _ ih jh => exact ⟨ih u.1,jh u.2⟩
  | untilF _ _ ih jh =>
    refine ⟨ih u.1,jh u.2.1,fun n => ?_⟩
    obtain ⟨j,l,z⟩ := u.2.2 (n+t)
    rw [e j (by omega)] at z
    exact ⟨j,by omega,z⟩

abbrev Path (f : BForm) := {p : Nat → Q // G.Good f p 0}
variable {G} {f : BForm}

theorem prefix_path {n : Nat} {p : Nat → Q} (z : G.Good f p n) :
    ∃ q : G.Path f, q.val n=p n := by
  suffices ∃ q : G.Path f, ∀ t, n ≤ t → q.val t=p t by
    obtain ⟨q,u⟩ := this
    exact ⟨q,u _ (Nat.le_refl _)⟩
  induction n generalizing p with
  | zero => exact ⟨⟨p,z⟩,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨x,l,d⟩ := G.prev n _ (z.1 _ (Nat.le_refl _)).1
    let q := fun t => if t=n then x else p t
    have e (t : Nat) (a : n+1 ≤ t) : p t=q t := (if_neg (show t ≠ n by omega)).symm
    have u : G.Good f q n := by
      refine ⟨?_,G.tail _ e f z.2⟩
      intro t a
      rw [←e (t+1) (by omega)]
      by_cases b : t=n
      · subst t
        rw [show q n=x from if_pos rfl]
        exact ⟨l,d⟩
      · rw [←e t (by omega)]
        exact z.1 t (by omega)
    obtain ⟨r,k⟩ := ih u
    exact ⟨r,fun t a => (k t (by omega)).trans (e t a).symm⟩

def Cover (G : Graph C Q) (f : BForm) := ∀ n q, G.live n q →
  ∃ p, G.Good f p n ∧ p n=q

def rel (G : Graph C Q) (f : BForm) : Slice (G.Path f) :=
  fun n h g => G.color (h.val n)=G.color (g.val n)
def val (G : Graph C Q) (f : BForm) : Val (G.Path f) := fun i n h => G.lab (h.val n) (atom i)

theorem mem (G : Graph C Q) (f : BForm) : Memory (G.rel f) :=
  ⟨fun _ => ⟨fun _ => rfl,fun e => e.symm,fun a b => a.trans b⟩,fun t h g e => G.parent t _ _ _ _
    (h.property.1 _ (Nat.zero_le _)).2 (g.property.1 _ (Nat.zero_le _)).2 e⟩

theorem until_ok (U B A : Nat → Prop) (n : Nat)
    (step : ∀ i, U i ↔ B i ∨ (A i ∧ U (i+1)))
    (fair : ∀ i, ∃ j, i ≤ j ∧ (¬U j ∨ B j)) :
    U n ↔ ∃ k, n ≤ k ∧ B k ∧ ∀ j, n ≤ j → j<k → A j := by
  constructor
  · intro e
    obtain ⟨j,l,d⟩ := fair n
    clear fair
    generalize a : j-n = r
    induction r generalizing n with
    | zero =>
      have h : j=n := by omega
      subst j
      exact ⟨n,Nat.le_refl _,d.resolve_left (fun y => y e),fun _ x y => False.elim (by omega)⟩
    | succ k ih =>
      rcases (step n).mp e with y|y
      · exact ⟨n,Nat.le_refl _,y,fun _ x v => False.elim (by omega)⟩
      obtain ⟨w,p,b,h⟩ := ih (n+1) y.2 (by omega) (by omega)
      refine ⟨w,by omega,b,fun i u t => ?_⟩
      by_cases z : i=n
      · exact z.symm ▸ y.1
      · exact h i (by omega) t
  · rintro ⟨j,l,d,g⟩
    clear fair
    generalize a : j-n = r
    induction r generalizing n with
    | zero =>
      have h : j=n := by omega
      exact (step n).mpr (.inl (h ▸ d))
    | succ k ih =>
      exact (step n).mpr (.inr ⟨g n (by omega) (by omega),
        ih (n+1) (by omega) (fun i u t => g i (by omega) t) (by omega)⟩)

theorem truth (c : G.Cover f) (a : BForm) (l : G.Check a)
    (u : ∀ p : G.Path f, G.Fair p.val a) (n : Nat) (p : G.Path f) :
    G.lab (p.val n) a ↔ dst (G.rel f) (G.val f) a n p := by
  have live (p : G.Path f) (n : Nat) := (p.property.1 n (Nat.zero_le _)).1
  have step (p : G.Path f) (n : Nat) := (p.property.1 n (Nat.zero_le _)).2
  induction a generalizing n p with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact (l.2 n _ (live p n)).trans (not_congr (ih l.1 u n p))
  | next _ ih => exact (l.2 n _ _ (step p n)).trans (ih l.1 u _ p)
  | conj _ _ ih jh =>
    exact (l.2.2 n _ (live p n)).trans (and_congr (ih l.1 (fun w => (u w).1) n p)
      (jh l.2.1 (fun w => (u w).2) n p))
  | box _ ih =>
    refine (l.2 n _ (live p n)).trans ?_
    constructor
    · exact fun z w e => (ih l.1 u n w).mp (z _ (live w n) e)
    · intro z y h e
      obtain ⟨w,g,rfl⟩ := c n y h
      obtain ⟨q,d⟩ := prefix_path g
      rw [←d] at e ⊢
      exact (ih l.1 u n q).mpr (z q e)
  | untilF b a ih jh =>
    have w := until_ok (fun i => G.lab (p.val i) (untilF b a)) (fun i => G.lab (p.val i) b)
      (fun i => G.lab (p.val i) a) n (fun i => l.2.2 _ _ _ (step p i)) (u p).2.2
    dsimp only at w
    rw [w,dst]
    simp only [ih l.1 (fun p => (u p).1),jh l.2.1 (fun p => (u p).2.1)]

theorem realize [DecidableEq I] [Tableau.Enum I] (i : I) (c : G.Cover f) (l : G.Check f)
    {x : Q} (h : G.live 0 x) (e : G.lab x f) : Tableau.Sat (embed I f) := by
  obtain ⟨p,d,rfl⟩ := c _ _ h
  let z : G.Path f := ⟨p,d⟩
  rw [Tableau.initial_iff i]
  exact ⟨G.Path f,⟨_,extend I (G.mem f),G.val f⟩,z,(embed_iff ..).mpr
    ((truth c f l (fun p => p.property.2) 0 z).mp e)⟩

end Graph
end Foundations.Layers
