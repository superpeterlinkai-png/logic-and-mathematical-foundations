import HigherResidual
/-!
# Transfer on a distinguished collection of exits

Each marked exit carries all inner requests. An additional collection of
exits need only carry the lists R and S. A counterexample from the stem
enters that collection only for the selected argument f.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h x : H} {G : H → Prop} {w : Val Tree}
  {π : H → Tree} {P N B R S A : List BForm} {n t : Nat} {a f : BForm}

structure Selective (s : Slice H) (h : H) (w : Val Tree) (π : H → Tree)
    (G : H → Prop) (P B N R S : List BForm) (f : BForm) : Prop where
  start : π h=root
  main : ¬G h
  pos : ∀ t x, s 0 h x → ∀ y, s t x y → ∀ g, (g∈P ∨ x=h) → (G x → g∈R) →
    (dst T w (box g) t (π x) ↔ dst T w (box g) t (π y))
  neg : ∀ t x, s 0 h x → ∀ g, (g∈N ∨ x=h ∧ g∈B) → (G x → g∈S) →
    ¬dst T w (box g) t (π x) →
    ∃ y, s t x y ∧ ¬dst T w g t (π y) ∧ (G y → G x ∨ g=f)

def Ready (A P B N R S : List BForm) (k : Bool) (D : Prop) (b : Bool) (a : BForm) :=
  Want k A P (!b) a ∧ Want k B N b a ∧ (D → Covers R S b a)

theorem decompose {k b : Bool} {D : Prop} {g : BForm} (u : Ready A P B N R S k D b (conj a g)) :
    Ready A P B N R S k D b a ∧ Ready A P B N R S k D b g := by
  obtain ⟨r,l⟩ := parts k b a g u.2.1
  obtain ⟨i,j⟩ := parts k (!b) a g u.1
  exact ⟨⟨i,r,fun z => ⟨(u.2.2 z).1.left,(u.2.2 z).2.left⟩⟩,
    ⟨j,l,fun z => ⟨(u.2.2 z).1.right,(u.2.2 z).2.right⟩⟩⟩

theorem selective_follow (m : Memory s) (z : Selective s h w π G P B N R S f)
    (q : Covers R S false f) (p : ∀ g, (g∈P ∨ g∈A) → Covers R S true g)
    (a : BForm) (n : Nat) (x : H) (u : s 0 h x) (k : Bool) (d : k=true → x=h) :
    (Ready A P B N R S k (G x) true a → dst T w a n (π x) → dst s (Sample.atoms w π) a n x) ∧
    (Ready A P B N R S k (G x) false a → dst s (Sample.atoms w π) a n x → dst T w a n (π x)) := by
  induction a generalizing n x k with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih =>
    exact ⟨fun l e b => e ((ih n x u k d).2 l b),fun l e b => e ((ih n x u k d).1 l b)⟩
  | next _ ih => exact ih _ x u k d
  | conj a g ih jh =>
    constructor
    · intro l e
      obtain ⟨l,r⟩ := decompose l
      exact ⟨(ih n x u k d).1 l e.1,(jh n x u k d).1 r e.2⟩
    · intro l e
      obtain ⟨l,r⟩ := decompose l
      exact ⟨(ih n x u k d).2 l e.1,(jh n x u k d).2 r e.2⟩
  | untilF a g ih jh =>
    constructor
    · rintro e ⟨t,l,b,c⟩
      obtain ⟨i,j⟩ := decompose (a:=a) (g:=g) e
      exact ⟨t,l,(ih t x u k d).1 i b,fun n l v => (jh n x u k d).1 j (c n l v)⟩
    · rintro e ⟨t,l,b,c⟩
      obtain ⟨i,j⟩ := decompose (a:=a) (g:=g) e
      exact ⟨t,l,(ih t x u k d).2 i b,fun n l v => (jh n x u k d).2 j (c n l v)⟩
  | box g ih =>
    constructor
    · intro l e y r
      obtain ⟨b,c⟩ := hit k g l.1
      have ok : (g∈P ∨ x=h) ∧ (g∈P ∨ g∈A) := by
        cases k with
        | true => exact ⟨.inr (d rfl),.inr b⟩
        | false => exact ⟨.inl b,.inl b⟩
      have y' := z.pos n x u y r g ok.1 (fun h' => (l.2.2 h').1.head)
      exact (ih n y (FibSplit.root m u r) false (by simp)).1
        ⟨c,rest k g l.2.1,fun _ => p g ok.2⟩ ((y'.mp e) _ ((Tmem.eqv _).refl _))
    · intro l e
      obtain ⟨j,b⟩ := hit k g l.2.1
      have a : g∈N ∨ x=h ∧ g∈B := by
        cases k with
        | true => exact .inr ⟨d rfl,j⟩
        | false => exact .inl j
      apply Classical.byContradiction
      intro o
      obtain ⟨y,r,w',c⟩ := z.neg n x u g a (fun h' => (l.2.2 h').2.head) o
      apply w'
      refine (ih n y (FibSplit.root m u r) false (by simp)).2 ⟨rest k g l.1,b,?_⟩ (e y r)
      intro h'
      rcases c h' with b'|rfl
      · exact ⟨(l.2.2 b').1,(l.2.2 b').2.tail⟩
      exact q

theorem partition (a : BForm) (b : Bool) :
    All (· ∈ demand b a) (outer b a) ∧ All (· ∈ demand b a) (inner b a) := by
  induction a generalizing b with
  | atom _ => exact ⟨(fun _ d => by cases d),fun _ d => by cases d⟩
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | box g _ =>
    cases b with
    | true => exact ⟨(fun _ d => by cases d),fun _ d => d⟩
    | false =>
      refine ⟨?_,fun _ d => List.Mem.tail _ d⟩
      intro x d
      rcases List.mem_cons.mp d with rfl|e
      · exact List.Mem.head _
      cases e
  | conj a g ih jh | untilF a g ih jh =>
    obtain ⟨p,q⟩ := ih b
    obtain ⟨r,u⟩ := jh b
    simp only [outer,inner,demand]
    constructor
    · intro f e
      exact (disjoin e).elim (fun l => List.mem_append_of_mem_left _ (p _ l))
        (fun l => List.mem_append_of_mem_right _ (r _ l))
    · intro f e
      exact (disjoin e).elim (fun l => List.mem_append_of_mem_left _ (q _ l))
        (fun l => List.mem_append_of_mem_right _ (u _ l))

theorem selective_transfer (m : Memory s)
    (z : Selective s h w π G (inner false a) (demand true a) (inner true a) R S f)
    (q : Covers R S false f) (p : ∀ g ∈ demand false a, Covers R S true g)
    (e : dst T w a 0 root) : ∃ v, dst s v a 0 h := by
  have p' (g : BForm) (u : g∈inner false a ∨ g∈outer false a) : Covers R S true g :=
    p g (u.elim ((partition _ _).2 g) ((partition _ _).1 g))
  refine ⟨_,(selective_follow m z q p' a 0 h ((m.eqv _).refl _) true (fun _ => rfl)).1
    ⟨⟨fun _ b => b,fun _ b => b⟩,⟨(partition _ _).1,fun _ b => b⟩,fun d => False.elim (z.main d)⟩ ?_⟩
  rw [z.start];exact e

end Foundations.Higher
