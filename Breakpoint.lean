import Tableau
set_option autoImplicit false
namespace Foundations.Breakpoint
open Tableau

/-- Time-varying sets of states. An exit at t is a certified continuation
    in a different component, beginning just after t. -/
structure Layers (Q : Type) where
  live : Nat → Q → Prop
  green : Nat → Q → Prop
  exit : Nat → Q → Prop
  edge : Nat → Q → Q → Prop

variable {Q : Type}

abbrev SetAt (Q : Type) := Nat → Q → Prop
abbrev Policy (Q : Type) := Nat → Q → Q
def Empty (u : Q → Prop) := ∀ q, ¬u q

theorem least (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,e⟩ := h
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases d : ∃ k, k<n ∧ p k
    · obtain ⟨k,l,hk⟩ := d
      exact ih k l hk
    · exact ⟨n,e,fun k hk => Nat.le_of_not_gt (fun l => d ⟨k,l,hk⟩)⟩

theorem select (p : Nat → Q → Prop) (r : Nat → Q → Q → Prop)
    (a : ∀ t q, p t q → ∃ w, r t q w) :
    ∃ f : Policy Q, ∀ t q, p t q → r t q (f t q) := by
  have d (t : Nat) (q : Q) : ∃ w, p t q → r t q w := by
    by_cases e : p t q
    · obtain ⟨w,g⟩ := a _ _ e
      exact ⟨w,fun _ => g⟩
    · exact ⟨q,fun u => False.elim (e u)⟩
  exact ⟨fun t q => Classical.choose (d t q),fun t q => Classical.choose_spec (d t q)⟩

theorem finite_max [Enum Q] (f : Q → Nat) : ∃ n, ∀ q, f q ≤ n := by
  have h (xs : List Q) : ∃ n, ∀ q, q ∈ xs → f q ≤ n := by
    induction xs with
    | nil => exact ⟨0,fun _ e => False.elim (List.not_mem_nil _ e)⟩
    | cons q xs ih =>
      obtain ⟨n,b⟩ := ih
      refine ⟨n+f q,?_⟩
      intro z e
      rcases List.mem_cons.mp e with rfl|e
      · omega
      · exact Nat.le_trans (b z e) (Nat.le_add_right _ _)
  obtain ⟨n,b⟩ := h Enum.vals
  exact ⟨n,fun q => b q (Enum.all _)⟩

namespace Layers
variable (D : Layers Q)

def Hop (t : Nat) (q p : Q) := D.edge t q p ∧ D.live (t+1) p

def Total := ∀ t q, D.live t q → D.exit t q ∨ ∃ p, D.Hop t q p

def Covered := ∀ t p, D.live (t+1) p → ∃ q, D.live t q ∧ D.edge t q p

def Segment (x : Nat → Q) (t j : Nat) :=
  ∀ i, t ≤ i → i < j → D.Hop i (x i) (x (i+1))

def Escapes (x : Nat → Q) (t : Nat) :=
  ∃ j, t ≤ j ∧ D.Segment x t j ∧ D.exit j (x j)

def Forever (x : Nat → Q) (t : Nat) :=
  (∀ i, t ≤ i → D.Hop i (x i) (x (i+1))) ∧
    ∀ k, ∃ j, k ≤ j ∧ D.green j (x j)

def Fair (t : Nat) (q : Q) :=
  ∃ x : Nat → Q, x t = q ∧ (D.Escapes x t ∨ D.Forever x t)

def AllFair := ∀ t q, D.live t q → D.Fair t q

def Active (t : Nat) (u : Q → Prop) (q : Q) := u q ∨ (Empty u ∧ D.live t q)

def Pending (t : Nat) (u : Q → Prop) (q : Q) :=
  D.Active t u q ∧ ¬D.green t q ∧ ¬D.exit t q

/-- A local, one-sided test suffices. Extra pending states are permitted,
    but no required successor can be missing. -/
structure Round (O : SetAt Q) : Prop where
  start : Empty (O 0)
  sub : ∀ t q, O t q → D.live t q
  step : ∀ t q, D.Pending t (O t) q → ∃ p, D.Hop t q p ∧ O (t+1) p
  clear : ∀ n, ∃ t, n ≤ t ∧ Empty (O t)

/-- A normalized run has no extra states. If an exit is possible we take
    it immediately, and merge equal chosen successors in the next layer. -/
structure Exact (O : SetAt Q) (f : Policy Q) : Prop where
  round : D.Round O
  legal : ∀ t q, D.Pending t (O t) q → D.Hop t q (f t q)
  image : ∀ t p, O (t+1) p ↔ ∃ q, D.Pending t (O t) q ∧ f t q=p

def Hit (t : Nat) (q : Q) (j : Nat) :=
  t ≤ j ∧ ∃ x : Nat → Q, x t=q ∧ D.Segment x t j ∧
    (D.green j (x j) ∨ D.exit j (x j))

theorem hit (a : D.AllFair) (t : Nat) (q : Q) (h : D.live t q) : ∃ j, D.Hit t q j := by
  obtain ⟨x,e,g|g⟩ := a t q h
  · obtain ⟨j,l,b,k⟩ := g
    exact ⟨j,l,x,e,b,.inr k⟩
  · obtain ⟨j,l,k⟩ := g.2 t
    exact ⟨j,l,x,e,fun i r _ => g.1 i r,.inl k⟩

/-- Deadlines are absolute times, so the same target remains an upper
    bound as a witness is followed from one layer to the next. -/
theorem deadlines (a : D.AllFair) :
    ∃ d : Nat → Q → Nat, (∀ t q, D.live t q → t ≤ d t q) ∧
      ∀ t q, D.live t q → ¬D.green t q → ¬D.exit t q →
        ∃ p, D.Hop t q p ∧ d (t+1) p ≤ d t q := by
  have aux (t : Nat) (q : Q) : ∃ n, D.live t q →
      D.Hit t q n ∧ ∀ k, D.Hit t q k → n ≤ k := by
    by_cases l : D.live t q
    · obtain ⟨n,e⟩ := least _ (D.hit a t q l)
      exact ⟨n,fun _ => e⟩
    · exact ⟨0,fun e => False.elim (l e)⟩
  let d := fun t q => Classical.choose (aux t q)
  have spec (t q) (l : D.live t q) :
      D.Hit t q (d t q) ∧ ∀ k, D.Hit t q k → d t q ≤ k :=
    Classical.choose_spec (aux t q) l
  refine ⟨d,fun t q l => (spec t q l).1.1,?_⟩
  intro t q l g e
  obtain ⟨b,x,eq,h,r⟩ := (spec t q l).1
  have lt : t < d t q := by
    apply Nat.lt_of_le_of_ne b
    intro z
    rw [← z,eq] at r
    exact r.elim g e
  have v := h t (Nat.le_refl _) lt
  refine ⟨x (t+1),eq ▸ v,(spec (t+1) _ v.2).2 _ ?_⟩
  exact ⟨lt,x,rfl,fun i u => h i (by omega),r⟩

def debts (f : Policy Q) : SetAt Q
  | 0 => fun _ => False
  | t+1 => fun p => ∃ q, D.Pending t (debts f t) q ∧ f t q=p

theorem exact_of_fair [Enum Q] (a : D.AllFair) :
    ∃ O f, D.Exact O f := by
  obtain ⟨d,lb,next⟩ := D.deadlines a
  obtain ⟨f,legal⟩ := select
    (fun t q => D.live t q ∧ ¬D.green t q ∧ ¬D.exit t q)
    (fun t q p => D.Hop t q p ∧ d (t+1) p ≤ d t q)
    (fun t q h => next t q h.1 h.2.1 h.2.2)
  let O := D.debts f
  have im (t p) : O (t+1) p ↔ ∃ q, D.Pending t (O t) q ∧ f t q=p := Iff.rfl
  have sub (t : Nat) (q : Q) (u : O t q) : D.live t q := by
    induction t generalizing q with
    | zero => exact False.elim u
    | succ t ih =>
      obtain ⟨p,⟨h,b,c⟩,rfl⟩ := (im t q).mp u
      exact (legal t p ⟨h.elim (ih p) And.right,b,c⟩).1.2
  have action (t q) (p : D.Pending t (O t) q) :=
    legal t q ⟨p.1.elim (sub t q) And.right,p.2⟩
  have clear (n : Nat) : ∃ t, n ≤ t ∧ Empty (O t) := by
    obtain ⟨m,k⟩ := finite_max (d n)
    apply Classical.byContradiction
    intro bad
    have bound (t : Nat) (l : n ≤ t) (q : Q) (e : O t q) : d t q ≤ m := by
      induction l generalizing q with
      | refl => exact k q
      | @step t l ih =>
        obtain ⟨p,g,rfl⟩ := (im t q).mp e
        have b := g.1.resolve_right (fun z => bad ⟨t,l,z.1⟩)
        exact Nat.le_trans (action t p g).2 (ih p b)
    refine bad ⟨m+n+1,by omega,?_⟩
    intro q e
    have u := bound (m+n+1) (by omega) q e
    have v := lb _ _ (sub _ _ e)
    omega
  exact ⟨O,f,⟨⟨fun _ => id,sub,fun t q p =>
    ⟨f t q,(action t q p).1,(im ..).mpr ⟨q,p,rfl⟩⟩,clear⟩,fun t q p => (action t q p).1,im⟩⟩

/-- Iterate the selected successor policy from an arbitrary starting
    time. Values before the starting time are irrelevant to the suffix. -/
def follow (f : Policy Q) (t : Nat) (q : Q) : Nat → Q
  | 0 => q
  | n+1 => if n<t then q else f n (follow f t q n)

theorem begin_follow (f : Policy Q) (t : Nat) (q : Q) : follow f t q t = q := by
  cases t with
  | zero => rfl
  | succ t => rw [follow,if_pos (Nat.lt_succ_self _)]

theorem step_follow (f : Policy Q) (t : Nat) (q : Q) (n : Nat) (l : t ≤ n) :
    follow f t q (n+1) = f n (follow f t q n) := by
  rw [follow,if_neg (Nat.not_lt_of_ge l)]

theorem recurrent {O : SetAt Q} (a : D.Round O) (x : Nat → Q) (t : Nat)
    (live : ∀ i, t ≤ i → D.live i (x i))
    (advance : ∀ i, t ≤ i → D.Active i (O i) (x i) → ¬D.green i (x i) → O (i+1) (x (i+1)))
    (k : Nat) : ∃ j, k ≤ j ∧ D.green j (x j) := by
  obtain ⟨m,u,c⟩ := a.clear (k+t)
  obtain ⟨n,v,e⟩ := a.clear (m+1)
  apply Classical.byContradiction
  intro bad
  have pending (i : Nat) (l : m+1 ≤ i) : O i (x i) := by
    induction l with
    | refl =>
      exact advance m (by omega) (.inr ⟨c,live _ (by omega)⟩) (fun h => bad ⟨m,by omega,h⟩)
    | @step i b ih =>
      have h : m+1 ≤ i := b
      exact advance i (by omega) (.inl ih) (fun h => bad ⟨i,by omega,h⟩)
  exact e _ (pending n v)

theorem fair_of_round {O : SetAt Q} (a : D.Round O) (total : D.Total) : D.AllFair := by
  have good (i : Nat) (q : Q) (z : D.live i q ∧ ¬D.exit i q) :
      ∃ p, D.Hop i q p ∧ (D.Active i (O i) q → ¬D.green i q → O (i+1) p) := by
    by_cases b : D.Active i (O i) q ∧ ¬D.green i q
    · obtain ⟨p,h,d⟩ := a.step i q ⟨b.1,b.2,z.2⟩
      exact ⟨p,h,fun _ _ => d⟩
    · obtain ⟨p,h⟩ := (total i q z.1).resolve_left z.2
      exact ⟨p,h,fun u v => False.elim (b ⟨u,v⟩)⟩
  obtain ⟨f,next⟩ := select _ _ good
  intro t q h
  let x := follow f t q
  have init : x t=q := begin_follow ..
  have step (i : Nat) (l : t ≤ i) (z : D.live i (x i)) (e : ¬D.exit i (x i)) :
      D.Hop i (x i) (x (i+1)) ∧
      (D.Active i (O i) (x i) → ¬D.green i (x i) → O (i+1) (x (i+1))) := by
    rw [show x (i+1)=f i (x i) from step_follow f t q i l]
    exact next i (x i) ⟨z,e⟩
  have valid (j : Nat) (l : t ≤ j) (e : ∀ i, t ≤ i → i < j → ¬D.exit i (x i)) :
      D.live j (x j) := by
    induction l with
    | refl => rw [init];exact h
    | @step i b ih =>
      exact (step i b (ih (fun k u v => e k u (by omega))) (e i b (by omega))).1.2
  refine ⟨x,init,?_⟩
  by_cases leaves : ∃ i, t ≤ i ∧ D.exit i (x i)
  · obtain ⟨j,⟨l,exit⟩,min⟩ := least _ leaves
    refine .inl ⟨j,l,?_,exit⟩
    intro i u v
    have e (k : Nat) (w : t ≤ k) (z : k ≤ i) : ¬D.exit k (x k) :=
      fun y => Nat.not_lt_of_ge (min k ⟨w,y⟩) (by omega)
    exact (step i u (valid i u (fun k b d => e k b (Nat.le_of_lt d))) (e i u (by omega))).1
  · have stay (i : Nat) (l : t ≤ i) : ¬D.exit i (x i) := fun d => leaves ⟨i,l,d⟩
    have live (i : Nat) (l : t ≤ i) := valid i l (fun j b _ => stay j b)
    have advance (i : Nat) (l : t ≤ i) := step i l (live i l) (stay i l)
    exact .inr ⟨fun i b => (advance i b).1,D.recurrent a x t live (fun i b => (advance i b).2)⟩

theorem total_of_fair (a : D.AllFair) : D.Total := by
  intro t q h
  obtain ⟨x,rfl,e|e⟩ := a t q h
  · obtain ⟨j,b,g,y⟩ := e
    by_cases u : t=j
    · subst j
      exact .inl y
    exact .inr ⟨_,g t (Nat.le_refl _) (by omega)⟩
  · exact .inr ⟨_,e.1 t (Nat.le_refl _)⟩

theorem criterion [Enum Q] : D.AllFair ↔ D.Total ∧ ∃ O, D.Round O := by
  constructor
  · intro a
    obtain ⟨O,_,e⟩ := D.exact_of_fair a
    exact ⟨D.total_of_fair a,O,e.round⟩
  · rintro ⟨u,_,a⟩
    exact D.fair_of_round a u

theorem exact_criterion [Enum Q] (total : D.Total) :
    D.AllFair ↔ ∃ O f, D.Exact O f :=
  ⟨D.exact_of_fair,fun ⟨_,_,a⟩ => D.fair_of_round a.round total⟩

end Layers
end Foundations.Breakpoint
