import ThreeSingle
import ThreeProbeBase

/-!
# Three occurrences of box: polarity and transfer

With two negative occurrences, the case not already covered by negative
inner boxes has exactly one positive occurrence, strictly inside a box.
We may transfer its truth by color. A negative occurrence only needs a
counterexample to its argument, with no source-class constraint.
-/
set_option autoImplicit false
namespace Foundations.ThreePolarity
open Recall Recall.BForm BinaryTree Polarity ThreeSingle
variable {H D : Type} {s : Slice H} {r : Slice D} {v : Val H} {o : D}
  {π : D → H} {q f₁ f₂ g a : BForm}

def Reply (s : Slice H) (v : Val H) (r : Slice D) (π : D → H) (x : D) (a : BForm) :=
  ∀ t, ¬dst s v (box a) t (π x) → ∃ y, r t x y ∧ ¬dst s v a t (π y)

structure Routes (s : Slice H) (v : Val H) (r : Slice D) (o : D) (π : D → H)
    (q f₁ f₂ g : BForm) : Prop where
  pos : ∀ t x y, r t x y → (dst s v (box q) t (π x) ↔ dst s v (box q) t (π y))
  first : Reply s v r π o f₁
  second : Reply s v r π o f₂
  inner : ∀ x, Reply s v r π x g

/-- The first flag says whether evaluation is still on the designated
    history before the first box. The second is the sign in the full formula. -/
def Tagged (q f₁ f₂ g : BForm) : Bool → Bool → BForm → Prop
  | _,_,atom _ => True
  | k,b,neg f => Tagged q f₁ f₂ g k (!b) f
  | k,b,next f => Tagged q f₁ f₂ g k b f
  | k,b,conj f j | k,b,untilF f j => Tagged q f₁ f₂ g k b f ∧ Tagged q f₁ f₂ g k b j
  | k,b,box f =>
    (if b then k = false ∧ f = q else if k then f = f₁ ∨ f = f₂ else f = g) ∧
    Tagged q f₁ f₂ g false b f

def Shape (q f₁ f₂ g : BForm) := Tagged q f₁ f₂ g true

theorem ask (z : Routes s v r o π q f₁ f₂ g) (x : D) (k : Bool) (d : k = true → x=o)
    (f : BForm) (b : Tagged q f₁ f₂ g k false (box f)) : Reply s v r π x f := by
  cases k with
  | false =>
    have e : f = g := b.1
    rw [e]
    exact z.inner x
  | true =>
    rw [d rfl]
    rcases (show f = f₁ ∨ f = f₂ from b.1) with rfl|rfl
    · exact z.first
    · exact z.second

theorem follow (m : Memory s) (z : Routes s v r o π q f₁ f₂ g)
    (a : BForm) (n : Nat) (x : D) (k : Bool) (d : k = true → x = o) :
    (Tagged q f₁ f₂ g k true a → dst s v a n (π x) → dst r (Sample.atoms v π) a n x) ∧
    (Tagged q f₁ f₂ g k false a → dst r (Sample.atoms v π) a n x → dst s v a n (π x)) := by
  induction a generalizing n x k with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih =>
    exact ⟨fun p e u => e ((ih n x k d).2 p u),fun p e u => e ((ih n x k d).1 p u)⟩
  | next _ ih => exact ih _ x k d
  | conj _ _ ih jh =>
    exact ⟨fun p e => ⟨(ih n x k d).1 p.1 e.1,(jh n x k d).1 p.2 e.2⟩,
      fun p e => ⟨(ih n x k d).2 p.1 e.1,(jh n x k d).2 p.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun p ⟨t,l,e,a⟩ => ⟨t,l,(ih t x k d).1 p.1 e,
        fun j b u => (jh j x k d).1 p.2 (a j b u)⟩,
      fun p ⟨t,l,e,a⟩ => ⟨t,l,(ih t x k d).2 p.1 e,
        fun j b u => (jh j x k d).2 p.2 (a j b u)⟩⟩
  | box f ih =>
    constructor
    · intro p e y u
      have b : f = q := p.1.2
      subst f
      exact (ih n y false (by simp)).1 p.2 (((z.pos n x y u).mp e) _ ((m.eqv _).refl _))
    · intro p e
      apply Classical.byContradiction
      intro b
      obtain ⟨y,u,c⟩ := ask z x k d f p n b
      exact c ((ih n y false (by simp)).2 p.2 (e y u))

theorem transfer (m : Memory s) (z : Routes s v r o π q f₁ f₂ g)
    (b : Shape q f₁ f₂ g true a) (e : dst s v a 0 (π o)) :
    dst r (Sample.atoms v π) a 0 o :=
  (follow m z a 0 o true (fun _ => rfl)).1 b e

/-- Signed occurrences at the outer level and strictly below it. -/
def outer : Bool → BForm → List BForm
  | _,atom _ => []
  | b,neg f => outer (!b) f
  | b,next f => outer b f
  | b,box f => if b then [] else [f]
  | b,conj f j | b,untilF f j => outer b f ++ outer b j

def inner : Bool → BForm → List BForm
  | _,atom _ => []
  | b,neg f => inner (!b) f
  | b,next f => inner b f
  | b,box f => demand b f
  | b,conj f j | b,untilF f j => inner b f ++ inner b j

theorem total (a : BForm) (b : Bool) :
    negCount b a + negCount (!b) a = (scopes a).length := by
  induction a generalizing b with
  | atom _ => rfl
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | box f ih =>
    have p := ih b
    cases b <;> simp [negCount,scopes] at p ⊢ <;> omega
  | conj f j ih jh | untilF f j ih jh =>
    have p := ih b
    have d := jh b
    simp only [negCount,scopes,List.length_append]
    omega

theorem count (a : BForm) (b : Bool) :
    negCount b a = (outer b a).length + (inner b a).length := by
  induction a generalizing b with
  | atom _ => rfl
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | box f _ => cases b <;> simp [negCount,outer,inner,ThreeSingle.length] <;> omega
  | conj f j ih jh | untilF f j ih jh =>
    have p := ih b
    have d := jh b
    simp only [negCount,outer,inner,List.length_append]
    omega

theorem has_outer (a : BForm) (b : Bool) :
    (scopes a).length = 0 ∨ 0 < (outer b a).length + (outer (!b) a).length := by
  induction a generalizing b with
  | atom _ => exact .inl rfl
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | box f _ => cases b <;> simp [outer]
  | conj f j ih jh | untilF f j ih jh =>
    have p := ih b
    have d := jh b
    simp only [outer,scopes,List.length_append]
    omega

theorem mono_zero (a : BForm) (b : Bool) (p : negCount b a = 0) : mono b a := by
  induction a generalizing b with
  | atom _ => trivial
  | neg _ ih => exact ih _ p
  | next _ ih => exact ih _ p
  | box f ih =>
    cases b with
    | false => exact False.elim (Nat.succ_ne_zero _ p)
    | true => exact ⟨rfl,ih _ p⟩
  | conj _ _ ih jh | untilF _ _ ih jh =>
    rw [negCount] at p
    exact ⟨ih b (by omega),jh b (by omega)⟩

theorem negative_inner (a : BForm) (b : Bool) (p : (inner (!b) a).length = 0) :
    inside false b a := by
  induction a generalizing b with
  | atom _ => trivial
  | neg _ ih => exact ih _ p
  | next _ ih => exact ih _ p
  | box f _ =>
    rw [inner,ThreeSingle.length] at p
    cases b <;> exact mono_zero _ _ p
  | conj _ _ ih jh | untilF _ _ ih jh =>
    rw [inner,List.length_append] at p
    exact ⟨ih b (by omega),jh b (by omega)⟩

def All (p : BForm → Prop) (l : List BForm) := ∀ f ∈ l, p f

variable {p : BForm → Prop} {l j : List BForm}

theorem All.left (d : All p (l ++ j)) : All p l :=
  fun _ b => d _ (List.mem_append_of_mem_left _ b)

theorem All.right (d : All p (l ++ j)) : All p j :=
  fun _ b => d _ (List.mem_append_of_mem_right _ b)

theorem All.head (d : All p (a :: l)) : p a := d a (.head _)

theorem All.tail (d : All p (a :: l)) : All p l :=
  fun _ b => d _ (.tail _ b)

theorem tag_inner (a : BForm) (b : Bool)
    (u : All (· = q) (demand (!b) a)) (w : All (· = g) (demand b a)) :
    Tagged q f₁ f₂ g false b a := by
  induction a generalizing b with
  | atom _ => trivial
  | neg _ ih => exact ih _ u w
  | next _ ih => exact ih _ u w
  | conj _ _ ih jh | untilF _ _ ih jh =>
    rw [demand] at u w
    exact ⟨ih _ u.left w.left,jh _ u.right w.right⟩
  | box f ih =>
    cases b with
    | true =>
      change All _ (f :: demand false f) at u
      exact ⟨⟨rfl,u.head⟩,ih true u.tail w⟩
    | false =>
      change All _ (f :: demand false f) at w
      exact ⟨w.head,ih false u w.tail⟩

theorem tag_outer (a : BForm) (b : Bool)
    (d : All (fun _ => False) (outer (!b) a))
    (e : All (fun f => f = f₁ ∨ f = f₂) (outer b a))
    (u : All (· = q) (inner (!b) a)) (w : All (· = g) (inner b a)) :
    Shape q f₁ f₂ g b a := by
  induction a generalizing b with
  | atom _ => trivial
  | neg _ ih => exact ih _ d e u w
  | next _ ih => exact ih _ d e u w
  | conj _ _ ih jh | untilF _ _ ih jh =>
    rw [outer] at d e
    rw [inner] at u w
    exact ⟨ih _ d.left e.left u.left w.left,jh _ d.right e.right u.right w.right⟩
  | box f _ =>
    cases b with
    | true => exact False.elim (d f (.head _))
    | false => exact ⟨e f (.head _),tag_inner f false u w⟩

theorem at_most_one (l : List BForm) (d : l.length ≤ 1) : ∃ q, All (· = q) l := by
  cases l with
  | nil => exact ⟨atom 0,fun _ b => by cases b⟩
  | cons f l =>
    rw [List.length_cons] at d
    rw [List.length_eq_zero.mp (show l.length=0 by omega)]
    exact ⟨f,fun _ b => by simpa using b⟩

theorem at_most_two (l : List BForm) (d : l.length ≤ 2) :
    ∃ f₁ f₂, All (fun f => f = f₁ ∨ f = f₂) l := by
  cases l with
  | nil => exact ⟨atom 0,atom 0,fun _ b => by cases b⟩
  | cons f l =>
    obtain ⟨q,z⟩ := at_most_one l (Nat.le_of_succ_le_succ d)
    exact ⟨f,q,fun a b => (List.mem_cons.mp b).imp_right (z a)⟩

theorem classify (a : BForm) (b : (scopes a).length ≤ 3) :
    FibExt.Admissible a ∨ negCount true a ≤ 1 ∨ ∃ q f₁ f₂ g, Shape q f₁ f₂ g true a := by
  by_cases u : (inner false a).length = 0
  · exact .inl (.inl (negative_inner a true u))
  by_cases w : negCount true a ≤ 1
  · exact .inr (.inl w)
  have d := count a true
  have e := count a false
  have t := total a true
  have l := has_outer a true
  simp only [Bool.not_true] at t l
  have z : (outer false a) = [] := List.length_eq_zero.mp (by omega)
  obtain ⟨f₁,f₂,y⟩ := at_most_two (outer true a) (by omega)
  obtain ⟨q,c⟩ := at_most_one (inner false a) (by omega)
  obtain ⟨g,r⟩ := at_most_one (inner true a) (by omega)
  have j : All (fun _ => False) (outer false a) := by
    rw [z]
    exact fun _ k => by cases k
  exact .inr (.inr ⟨q,f₁,f₂,g,tag_outer a true j y c r⟩)

open FoundationsCheck

theorem comprehensive (m : Memory r) (u : ∃ v, dst r v ThreeSingle.probe 0 o) :
    FibExt.Comprehensive r o := by
  have d : negCount true FibExt.formula ≤ 1 := Nat.le_refl _
  have a : FibExt.Sat FibExt.formula :=
    ⟨_,_,_,_,FibExt.repeated_mem,FibExt.repeated_model⟩
  obtain ⟨b,c⟩ := (FibExt.correspondence m).mp (ThreeSingle.transfer m u d a)
  exact FibExt.comprehensive m b c

/-- It suffices to supply routes for the single fixed source tree. -/
theorem sufficient (m : Memory r) (u : ∃ v, dst r v ThreeSingle.probe 0 o)
    (b : ∀ (v : Val Tree) (q f₁ f₂ g : BForm), ∃ π, π o = root ∧ Routes T v r o π q f₁ f₂ g) :
    ThreeProbe.Universal r o := by
  intro a k e
  rcases classify a k with d|d|⟨q,f₁,f₂,g,d⟩
  · exact comprehensive m u a d e
  · exact ThreeSingle.transfer m u d e
  · obtain ⟨v,f⟩ := FoundationsCheck.universal a e
    obtain ⟨π,c,z⟩ := b v q f₁ f₂ g
    exact ⟨_,transfer Tmem z d (by rw [c];exact f)⟩

end Foundations.ThreePolarity
