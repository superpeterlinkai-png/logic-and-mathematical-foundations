import ExpPair
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

variable {s t : X → Bool}
theorem Bit.const (h : K n a b) (v : Bool) : Bit n a (fun _ => v) := h.lit [v]
theorem Bit.eq (h : Bit n a s) (e : ∀ x, s x=t x) : Bit n a t := (funext e : s=t) ▸ h
theorem Bit.pull (h : Bit n a s) (k : Y → X) :
    Bit (fun y => n (k y)) (fun y => a (k y)) (fun y => s (k y)) := K.pull h k
theorem Bit.not (h : Bit n a s) : Bit n a (fun x => !s x) :=
  K.eq (h.ite (K.lit h [false]) (K.lit h [true]))
    (fun x => by simp [apply_ite];cases s x <;> rfl)
theorem Bit.and (h : Bit n a s) (p : Bit n a t) : Bit n a (fun x => s x && t x) :=
  K.eq (h.ite p (K.lit h [false])) (fun x => by simp;cases s x <;> rfl)
theorem Bit.or (h : Bit n a s) (p : Bit n a t) : Bit n a (fun x => s x || t x) :=
  K.eq (h.ite (K.lit h [true]) p) (fun x => by simp;cases s x <;> rfl)
theorem Bit.iff (h : Bit n a s) (p : Bit n a t) :
    Bit n a (fun x => decide (s x=t x)) :=
  Bit.eq ((h.and p).or (h.not.and p.not)) (fun x => by cases s x <;> cases t x <;> decide)

theorem Small.pair {l r : X → Word} (u : Small n (fun x => (l x).length))
    (v : Small n (fun x => (r x).length)) : Small n (fun x => (pair (l x) (r x)).length) :=
  (((Small.const _ 2).mul u).add (.const _ 1) |>.add v).le (fun _ => Nat.le_of_eq (pair_length ..))

def cmp (s t : Word) : Word :=
  if s.isEmpty then [false,t.isEmpty] else if t.isEmpty then [false,false]
  else if s.head?.getD false=t.head?.getD false then true::pair (s.drop 1) (t.drop 1)
  else [false,false]

theorem cmp_ok (h : K n a b) (j : K n a c) :
    K n a (fun x => cmp (b x) (c x)) :=
  h.empty.ite (K.cons (Bit.const h false) j.empty)
    (j.empty.ite (h.lit [false,false])
    ((h.head.iff j.head).ite (K.cons (Bit.const h true) (h.tail.pair j.tail))
      (h.lit [false,false]))) |>.eq (by intro x;simp [cmp,List.isEmpty])

structure Slices (b c : X → Word) where
  x : X
  l : Word
  r : Word
  hl : l.length ≤ (b x).length
  hr : r.length ≤ (c x).length

theorem K.same (h : K n a b) (j : K n a c) :
    Bit n a (fun x => decide (b x=c x)) := by
  let ix := Slices.x (b:=b) (c:=c)
  let code := fun y : Slices b c => Bounded.pair y.l y.r
  have n₁ := (h.size.pull ix).le (v:=fun y => y.l.length) Slices.hl
  have n₂ := (j.size.pull ix).le (v:=fun y => y.r.length) Slices.hr
  have st : K (fun y => n (ix y)) code code :=
    K.source (Small.pair (l:=Slices.l) (r:=Slices.r) n₁ n₂)
  refine (h.pair j).thenK (iterate (i:=ix)
    (cmp_ok (K.fst (b:=Slices.l) (c:=Slices.r) st) (K.snd (b:=Slices.l) (c:=Slices.r) st)) ?_)
  intro x
  have go (l r : Word) (u : l.length ≤ (b x).length) (v : r.length ≤ (c x).length) :
      Reach ix code (fun y => cmp y.l y.r) x (Bounded.pair l r) [decide (l=r)] := by
    induction l generalizing r with
    | nil =>
      apply Route.last
      refine ⟨⟨x,[],r,u,v⟩,rfl,rfl,?_⟩
      change cmp [] r = _
      cases r <;> simp [cmp,List.isEmpty]
    | cons f l ih =>
      cases r with
      | nil =>
        apply Route.last
        refine ⟨⟨x,_,[],u,v⟩,rfl,rfl,?_⟩
        change cmp (f::l) [] = _
        simp [cmp,List.isEmpty]
      | cons g r =>
        by_cases e : f=g
        · subst g
          simp only [List.cons.injEq,true_and]
          refine Route.more ⟨⟨x,_,_,u,v⟩,rfl,rfl,?_⟩
            (ih r (Nat.le_trans (Nat.le_succ _) u) (Nat.le_trans (Nat.le_succ _) v))
          change cmp (f::l) (f::r) = _
          simp [cmp,List.isEmpty]
        · apply Route.last
          refine ⟨⟨x,_,_,u,v⟩,rfl,rfl,?_⟩
          change cmp (f::l) (g::r) = _
          simp [cmp,e,List.isEmpty]
  exact go _ _ (Nat.le_refl _) (Nat.le_refl _)

end Foundations.Machine.Bounded
