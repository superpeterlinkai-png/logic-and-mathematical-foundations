import TightStore
set_option autoImplicit false

/-!
# Releasing the last position

An old entry can keep its number on the left or move to a lower number
on either side. On the right the last position is either the local request
or a copy of position zero. A duplicate of zero, or a request for zero
itself, leaves a spare position on both sides.
-/

namespace Foundations.Tight
open ThreeStore (Divide divide)
variable {H : Type} {k : Nat} {a : Nat → H} {b : H}
  {c : H → Bool} {f : Bool → Nat → H}

def Below (f : Bool → Nat → H) (i : Nat) (x : H) :=
  ∃ d j, j<i ∧ f d j=x

structure Split (k : Nat) (a : Nat → H) (b : H) (c : H → Bool)
    (f : Bool → Nat → H) : Prop where
  zero : f false 0=a 0
  homogeneous : ∀ d i, i≤k → c (f d i)=c (f d 0)
  keep : ∀ j, j≤k → f false j=a j ∨ Below f j (a j)
  insert : ∃ d i, i≤k ∧ f d i=b
  source : ∀ d i, i≤k → f d i=b ∨ ∃ j, j≤k ∧ f d i=a j
  spare : (b=a 0 ∨ ∃ j, 0<j ∧ j≤k ∧ a j=a 0) → ∀ d, f d k=f d 0
  top : ∀ d, f d k=f d 0 ∨ f d k=b ∨ (d=false ∧ f d k=a k)
  release : c b=c (a 0) → Below f k (a k)

def fill (k : Nat) (f : Bool → Nat → H) (d : Bool) (i : Nat) :=
  f d (if i<k then i else 0)

theorem fill_at (d : Bool) {i : Nat} (p : i<k) : fill k f d i=f d i := by
  simp [fill,p]

theorem fill_top (d : Bool) : fill k f d k=fill k f d 0 := by
  simp [fill]

theorem fill_keep {u : Nat → H} {x : H} (e : Divide k u x c f)
    (i : Nat) (p : i<k) :
    fill k f false i=u i ∨ Below (fill k f) i (u i) := by
  rcases e.keep i p with h|⟨j,l,h⟩
  · exact .inl ((fill_at _ p).trans h)
  exact .inr ⟨true,j,l,(fill_at _ (Nat.lt_trans l p)).trans h⟩

theorem fill_insert {u : Nat → H} {x : H} (e : Divide k u x c f) :
    Below (fill k f) k x := by
  obtain ⟨d,i,l,h⟩ := e.insert
  exact ⟨d,i,l,(fill_at _ l).trans h⟩

theorem fill_source {u : Nat → H} {x : H} (e : Divide k u x c f)
    (p : 0<k) (d : Bool) (i : Nat) :
    fill k f d i=x ∨ ∃ j, j<k ∧ fill k f d i=u j := by
  exact e.source d _ (by split <;> assumption)

theorem fill_same {u : Nat → H} {x : H} (e : Divide k u x c f)
    (p : 0<k) (d : Bool) (i : Nat) :
    c (fill k f d i)=c (fill k f d 0) := by
  rw [fill_at _ p]
  exact e.homogeneous d _ (by split <;> assumption)

theorem no_new (p : 0<k) (same : b=a 0) (c : H → Bool) :
    ∃ f, Split k a b c f := by
  obtain ⟨f,e⟩ := divide k p a (a k) c
  have z : fill k f false 0=a 0 := (fill_at _ p).trans e.zero
  refine ⟨fill k f,z,fun d i _ => fill_same e p d i,?_,
    ⟨false,0,Nat.zero_le _,z.trans same.symm⟩,?_,fun _ => fill_top,
    fun d => .inl (fill_top d),fun _ => fill_insert e⟩
  · intro i l
    rcases Nat.eq_or_lt_of_le l with rfl|g
    · exact .inr (fill_insert e)
    exact fill_keep e _ g
  · intro d i _
    rcases fill_source e p d i with h|⟨j,l,h⟩
    · exact .inr ⟨k,Nat.le_refl _,h⟩
    exact .inr ⟨j,Nat.le_of_lt l,h⟩

theorem duplicate (p : 0<k) (h : ∃ j, 0<j ∧ j≤k ∧ a j=a 0)
    (b : H) (c : H → Bool) : ∃ f, Split k a b c f := by
  obtain ⟨j,q,l,r⟩ := h
  let u := fun i => if i=j then a k else a i
  obtain ⟨f,e⟩ := divide k p u b c
  have z : fill k f false 0=a 0 :=
    (fill_at _ p).trans (e.zero.trans (if_neg (Nat.ne_of_lt q)))
  have short : Below (fill k f) k (a k) := by
    rcases Nat.eq_or_lt_of_le l with rfl|g
    · exact ⟨false,0,p,z.trans r.symm⟩
    have ht : u j=a k := if_pos rfl
    rcases fill_keep e j g with h|⟨d,i,m,h⟩
    · exact ⟨false,j,g,h.trans ht⟩
    exact ⟨d,i,Nat.lt_trans m g,h.trans ht⟩
  obtain ⟨d,i,t,w⟩ := fill_insert e
  refine ⟨fill k f,z,fun d i _ => fill_same e p d i,?_,
    ⟨d,i,Nat.le_of_lt t,w⟩,?_,fun _ => fill_top,fun d => .inl (fill_top d),fun _ => short⟩
  · intro i u'
    rcases Nat.eq_or_lt_of_le u' with rfl|g
    · exact .inr short
    by_cases y : i=j
    · subst i;exact .inr ⟨false,0,q,z.trans r.symm⟩
    have ht : u i=a i := if_neg y
    rw [←ht]
    exact fill_keep e _ g
  · intro d i _
    rcases fill_source e p d i with h|⟨m,g,h⟩
    · exact .inl h
    by_cases y : m=j
    · exact .inr ⟨k,Nat.le_refl _,h.trans (if_pos y)⟩
    exact .inr ⟨m,Nat.le_of_lt g,h.trans (if_neg y)⟩

def Fresh (k : Nat) (a : Nat → H) (b : H) :=
  ¬(b=a 0 ∨ ∃ j, 0<j ∧ j≤k ∧ a j=a 0)

theorem different (p : 0<k) (h : Fresh k a b) (w : c b≠c (a 0)) :
    ∃ f, Split k a b c f := by
  let f : Bool → Nat → H
    | false,i => if c (a i)=c (a 0) then a i else a 0
    | true,i => if i<k ∧ c (a (i+1))≠c (a 0) then a (i+1) else b
  have same (d : Bool) (i : Nat) :
      c (f d i) = if d then c b else c (a 0) := by
    cases d
    · simp only [f];split <;> simp_all
    · simp only [f];split
      · next _ =>
          cases v : c (a 0) <;> cases r : c (a (i+1)) <;> cases t : c b <;> simp_all
      rfl
  have z : f false 0=a 0 := if_pos rfl
  have t : f true k=b := if_neg (fun g => Nat.lt_irrefl _ g.1)
  refine ⟨f,z,fun d i _ => (same d i).trans (same d 0).symm,?_,⟨true,k,Nat.le_refl _,t⟩,
    ?_,fun x => False.elim (h x),?_,fun x => False.elim (w x)⟩
  · intro j l
    by_cases u : c (a j)=c (a 0)
    · exact .inl (if_pos u)
    cases j with
    | zero => exact False.elim (u rfl)
    | succ j => exact .inr ⟨true,j,Nat.lt_succ_self j,if_pos ⟨l,u⟩⟩
  · rintro (_|_) i l
    · simp only [f];split
      · exact .inr ⟨i,l,rfl⟩
      exact .inr ⟨0,Nat.le_of_lt p,rfl⟩
    · simp only [f];split
      · next g => exact .inr ⟨i+1,g.1,rfl⟩
      exact .inl rfl
  · rintro (_|_)
    · by_cases y : c (a k)=c (a 0)
      · exact .inr (.inr ⟨rfl,if_pos y⟩)
      exact .inl ((if_neg y).trans z.symm)
    exact .inr (.inl t)

theorem mixed (p : 0<k) (h : Fresh k a b) (w : c b=c (a 0))
    (u : ∃ j, j≤k ∧ c (a j)≠c (a 0)) : ∃ f, Split k a b c f := by
  obtain ⟨j,l,g⟩ := u
  let extra := if c (a k)=c (a 0) then a k else a 0
  let defaultR := if c (a 1)≠c (a 0) then a 1 else a j
  let f : Bool → Nat → H
    | false,i => if i<k then (if c (a i)=c (a 0) then a i else extra) else b
    | true,i => if i<k ∧ c (a (i+1))≠c (a 0) then a (i+1) else defaultR
  have same (d : Bool) (i : Nat) :
      c (f d i) = if d then c (a j) else c (a 0) := by
    cases d
    · simp only [f,extra];split
      · split
        · assumption
        split <;> simp_all
      exact w
    · simp only [f];split
      · cases v : c (a 0) <;> cases r : c (a (i+1)) <;> cases t : c (a j) <;> simp_all
      simp only [defaultR];split
      · cases v : c (a 0) <;> cases r : c (a 1) <;> cases t : c (a j) <;> simp_all
      rfl
  have z : f false 0=a 0 := (if_pos p).trans (if_pos rfl)
  have t : f false k=b := if_neg (Nat.lt_irrefl _)
  have move (i : Nat) (e : i≤k) (d : c (a i)≠c (a 0)) : Below f i (a i) := by
    cases i with
    | zero => exact False.elim (d rfl)
    | succ i => exact ⟨true,i,Nat.lt_succ_self i,if_pos ⟨e,d⟩⟩
  have short : Below f k (a k) := by
    by_cases r : c (a k)=c (a 0)
    · have m : j<k := Nat.lt_of_le_of_ne l (fun a => g (a.symm ▸ r))
      exact ⟨false,j,m,(if_pos m).trans ((if_neg g).trans (if_pos r))⟩
    exact move _ (Nat.le_refl _) r
  refine ⟨f,z,fun d i _ => (same d i).trans (same d 0).symm,?_,⟨false,k,Nat.le_refl _,t⟩,
    ?_,fun x => False.elim (h x),?_,fun _ => short⟩
  · intro i r
    rcases Nat.eq_or_lt_of_le r with rfl|m
    · exact .inr short
    by_cases x : c (a i)=c (a 0)
    · exact .inl ((if_pos m).trans (if_pos x))
    exact .inr (move _ (Nat.le_of_lt m) x)
  · rintro (_|_) i r
    · simp only [f,extra];split
      · split
        · exact .inr ⟨i,r,rfl⟩
        split
        · exact .inr ⟨k,Nat.le_refl _,rfl⟩
        exact .inr ⟨0,Nat.zero_le _,rfl⟩
      exact .inl rfl
    · simp only [f];split
      · next e => exact .inr ⟨i+1,e.1,rfl⟩
      simp only [defaultR];split
      · exact .inr ⟨1,p,rfl⟩
      exact .inr ⟨j,l,rfl⟩
  · rintro (_|_)
    · exact .inr (.inl t)
    exact .inl (by simp [f,p,defaultR];split <;> simp_all)

theorem uniform (p : 0<k) (h : Fresh k a b) (w : c b=c (a 0))
    (u : ∀ j, j≤k → c (a j)=c (a 0)) : ∃ f, Split k a b c f := by
  let f : Bool → Nat → H
    | false,i => if i<k then a i else b
    | true,_ => a k
  have t : f false k=b := if_neg (Nat.lt_irrefl _)
  have short : Below f k (a k) := ⟨true,0,p,rfl⟩
  refine ⟨f,if_pos p,?_,?_,⟨false,k,Nat.le_refl _,t⟩,
    ?_,fun x => False.elim (h x),?_,fun _ => short⟩
  · rintro (_|_) i l
    · simp only [f,if_pos p];split
      · exact u i l
      exact w
    rfl
  · intro i l
    rcases Nat.eq_or_lt_of_le l with rfl|m
    · exact .inr short
    exact .inl (if_pos m)
  · rintro (_|_) i l
    · simp only [f];split
      · exact .inr ⟨i,l,rfl⟩
      exact .inl rfl
    exact .inr ⟨k,Nat.le_refl _,rfl⟩
  · rintro (_|_)
    · exact .inr (.inl t)
    exact .inl rfl

theorem split_exists (p : 0<k) (a : Nat → H) (b : H) (c : H → Bool) :
    ∃ f, Split k a b c f := by
  by_cases h : b=a 0 ∨ ∃ j, 0<j ∧ j≤k ∧ a j=a 0
  · exact h.elim (fun z => no_new p z c) (fun z => duplicate p z b c)
  by_cases w : c b=c (a 0)
  · by_cases u : ∃ j, j≤k ∧ c (a j)≠c (a 0)
    · exact mixed p h w u
    exact uniform p h w (fun j l => Classical.byContradiction (fun d => u ⟨j,l,d⟩))
  exact different p h w

end Foundations.Tight
