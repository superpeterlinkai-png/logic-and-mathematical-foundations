import HigherLift
/-!
# Polarity-sensitive transfer

Only the positive scopes must agree. A negative occurrence needs a
counterexample to its argument. The outermost occurrences are evaluated
on the distinguished history and have separate requirements.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h x : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N A B : List BForm} {n t : Nat} {a f : BForm}

def Same (w : Val Tree) (P : List BForm) (t : Nat) (x y : Tree) :=
  ∀ f ∈ P, dst T w (box f) t x ↔ dst T w (box f) t y

def Reply (s : Slice H) (w : Val Tree) (π : H → Tree) (N : List BForm) (t : Nat) (x : H) :=
  ∀ f ∈ N, ¬dst T w (box f) t (π x) → ∃ y, s t x y ∧ ¬dst T w f t (π y)

structure Local (s : Slice H) (h : H) (w : Val Tree) (π : H → Tree)
    (P N : List BForm) (n : Nat) : Prop where
  pos : ∀ t, n≤t → ∀ x, s 0 h x → ∀ y, s t x y → Same w P t (π x) (π y)
  neg : ∀ t, n≤t → ∀ x, s 0 h x → Reply s w π N t x

structure Route (s : Slice H) (h : H) (w : Val Tree) (π : H → Tree)
    (A B P N : List BForm) extends Local s h w π P N 0 : Prop where
  start : π h=root
  first : ∀ t y, s t h y → Same w A t (π h) (π y)
  ask : ∀ t, Reply s w π B t h

def Want (k : Bool) (A P : List BForm) (b : Bool) (a : BForm) :=
  if k then All (· ∈ A) (outer b a) ∧ All (· ∈ P) (inner b a)
  else All (· ∈ P) (demand b a)

theorem parts (k b : Bool) (f g : BForm) :
    Want k A P b (conj f g) → Want k A P b f ∧ Want k A P b g := by
  cases k with
  | true => exact fun u => ⟨⟨u.1.left,u.2.left⟩,⟨u.1.right,u.2.right⟩⟩
  | false => exact fun u => ⟨u.left,u.right⟩

theorem hit (k : Bool) (f : BForm) :
    Want k A P false (box f) → f ∈ (if k then A else P) ∧ All (· ∈ P) (demand false f) := by
  cases k with
  | true => exact fun u => ⟨u.1.head,u.2⟩
  | false => exact fun u => ⟨u.head,u.tail⟩

theorem rest (k : Bool) (f : BForm) :
    Want k A P true (box f) → All (· ∈ P) (demand true f) := by
  cases k with
  | true => exact fun u => u.2
  | false => exact fun u => u

theorem follow (m : Memory s) (z : Route s h w π A B P N)
    (a : BForm) (n : Nat) (x : H) (u : s 0 h x) (k : Bool) (d : k=true → x=h) :
    (Want k A P false a → Want k B N true a →
      dst T w a n (π x) → dst s (Sample.atoms w π) a n x) ∧
    (Want k A P true a → Want k B N false a →
      dst s (Sample.atoms w π) a n x → dst T w a n (π x)) := by
  induction a generalizing n x k with
  | atom _ => exact ⟨fun _ _ => id,fun _ _ => id⟩
  | neg _ ih =>
    exact ⟨fun p q e b => e ((ih n x u k d).2 p q b),fun p q e b => e ((ih n x u k d).1 p q b)⟩
  | next _ ih => exact ih _ x u k d
  | conj f g ih jh =>
    constructor
    · intro p q e
      obtain ⟨p₁,p₂⟩ := parts k false f g p
      obtain ⟨q₁,q₂⟩ := parts k true f g q
      exact ⟨(ih n x u k d).1 p₁ q₁ e.1,(jh n x u k d).1 p₂ q₂ e.2⟩
    · intro p q e
      obtain ⟨p₁,p₂⟩ := parts k true f g p
      obtain ⟨q₁,q₂⟩ := parts k false f g q
      exact ⟨(ih n x u k d).2 p₁ q₁ e.1,(jh n x u k d).2 p₂ q₂ e.2⟩
  | untilF f g ih jh =>
    constructor
    · rintro p q ⟨i,l,e,r⟩
      obtain ⟨p₁,p₂⟩ := parts k false f g p
      obtain ⟨q₁,q₂⟩ := parts k true f g q
      exact ⟨i,l,(ih i x u k d).1 p₁ q₁ e,fun j b c => (jh j x u k d).1 p₂ q₂ (r j b c)⟩
    · rintro p q ⟨i,l,e,r⟩
      obtain ⟨p₁,p₂⟩ := parts k true f g p
      obtain ⟨q₁,q₂⟩ := parts k false f g q
      exact ⟨i,l,(ih i x u k d).2 p₁ q₁ e,fun j b c => (jh j x u k d).2 p₂ q₂ (r j b c)⟩
  | box f ih =>
    constructor
    · intro p q e y r
      obtain ⟨a,b⟩ := hit k f p
      have j : Same w (if k then A else P) n (π x) (π y) := by
        cases k with
        | true => rw [d rfl] at r ⊢;exact z.first n y r
        | false => exact z.pos n (Nat.zero_le _) x u y r
      exact (ih n y (FibSplit.root m u r) false (by simp)).1 b (rest k f q)
        (((j f a).mp e) _ ((Tmem.eqv _).refl _))
    · intro p q e
      obtain ⟨a,b⟩ := hit k f q
      have j : Reply s w π (if k then B else N) n x := by
        cases k with
        | true => rw [d rfl];exact z.ask n
        | false => exact z.neg n (Nat.zero_le _) x u
      apply Classical.byContradiction
      intro c
      obtain ⟨y,r,g⟩ := j f a c
      exact g ((ih n y (FibSplit.root m u r) false (by simp)).2 (rest k f p) b (e y r))

theorem transfer (m : Memory s) (z : Route s h w π (outer false a) (outer true a)
    (inner false a) (inner true a)) (e : dst T w a 0 root) :
    ∃ v, dst s v a 0 h := by
  refine ⟨_,(follow m z a 0 h ((m.eqv _).refl _) true (fun _ => rfl)).1
    ⟨fun _ b => b,fun _ b => b⟩ ⟨fun _ b => b,fun _ b => b⟩ ?_⟩
  rw [z.start]
  exact e

end Foundations.Higher
