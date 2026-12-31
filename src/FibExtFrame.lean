import FibExtWidth
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree Polarity LinearSplit Blocks
variable {H : Type} {s : Slice H} {v : Val H} {h g w : H} {t i j : Nat}

/-- At every stem point all its histories are currently false, eventually
    permanently false, and from now on always see a next-time true value. -/
def formula : BForm :=
  let p := atom 0
  always (box (conj (neg p) (conj (sometimes (always (neg p)))
    (always (neg (box (neg (next p))))))))

theorem shape : (scopes formula).length=2 ∧ depth formula=2 ∧ BitSyntax.extent formula=1 :=
  ⟨rfl,rfl,rfl⟩

def Many (s : Slice H) (h : H) := ∀ g, s 0 h g → ∀ t (xs : List H),
  ∃ w, s t g w ∧ w ∉ xs

def Laws (s : Slice H) (v : Val H) (h : H) :=
    (∀ t g, s t h g → ¬v 0 t g) ∧
    (∀ g, s 0 h g → ∃ u, ∀ j, u≤j → ¬v 0 j g) ∧
    (∀ g, s 0 h g → ∀ t, ∃ w, s t g w ∧ v 0 (t+1) w)

theorem laws (m : Memory s) : dst s v formula 0 h ↔ Laws s v h := by
  constructor
  · intro e
    have b := (glob ..).mp e
    refine ⟨fun t g l => (b t (Nat.zero_le _) g l).1,fun g l => ?_,fun g l t => ?_⟩
    · obtain ⟨u,_,z⟩ := (eventually ..).mp (b 0 (Nat.zero_le _) g l).2.1
      exact ⟨u,(glob ..).mp z⟩
    · have z := (glob ..).mp (b 0 (Nat.zero_le _) g l).2.2 t (Nat.zero_le _)
      exact Classical.byContradiction (fun q => z (fun w d a => q ⟨w,d,a⟩))
  · rintro ⟨a,b,c⟩
    apply (glob ..).mpr
    intro t k g l
    have d := past m 0 t _ _ k l
    obtain ⟨u,z⟩ := b g d
    refine ⟨a t g l,(eventually ..).mpr ⟨t+u,Nat.le_add_right ..,
      (glob ..).mpr (fun i j => z i (by omega))⟩,(glob ..).mpr ?_⟩
    intro j _ q
    obtain ⟨w,y,p⟩ := c g d j
    exact q w y p

theorem strict (m : Memory s) (e : dst s v formula 0 h) : Strict s h := by
  intro n
  obtain ⟨a,_,c⟩ := (laws m).mp e
  obtain ⟨w,d,y⟩ := c h ((m.eqv _).refl _) n
  exact ⟨w,d,fun b => a _ _ b y⟩

theorem many (m : Memory s) (e : dst s v formula 0 h) : Many s h := by
  obtain ⟨_,a,c⟩ := (laws m).mp e
  intro g l n xs
  have endTime : ∃ t, ∀ y, y ∈ xs → s 0 h y → ∀ j, t≤j → ¬v 0 j y := by
    induction xs with
    | nil => exact ⟨0,fun _ b => False.elim (List.not_mem_nil _ b)⟩
    | cons y ys ih =>
      obtain ⟨i,b⟩ := ih
      by_cases z : s 0 h y
      · obtain ⟨u,p⟩ := a y z
        refine ⟨i+u,fun w yx x j k => ?_⟩
        rcases List.mem_cons.mp yx with rfl|r
        · exact p j (by omega)
        · exact b w r x j (by omega)
      refine ⟨i,fun w yx x => ?_⟩
      rcases List.mem_cons.mp yx with rfl|r
      · exact False.elim (z x)
      exact b w r x
  obtain ⟨t,p⟩ := endTime
  obtain ⟨w,d,y⟩ := c g l (t+n)
  exact ⟨w,past m _ _ _ _ (by omega) d,fun r =>
    p w r (FibSplit.root m l d) _ (by omega) y⟩

theorem many_iff (m : Memory s) (d : Distinct s) : Many s h ↔ Sharp.Splits s h := by
  constructor
  · intro e g l n
    obtain ⟨w,a,q⟩ := e g l n [g]
    apply Classical.byContradiction
    intro z
    have wEq : g=w := d _ _ (fun t => by
      by_cases u : t≤n
      · exact past m _ _ _ _ u a
      exact Classical.byContradiction fun b => z ⟨t,w,by omega,a,b⟩)
    exact q (List.mem_cons.mpr (.inl wEq.symm))
  · intro e g l n xs
    induction xs generalizing g n with
    | nil => exact ⟨g,(m.eqv _).refl _,List.not_mem_nil _⟩
    | cons y ys ih =>
      by_cases a : s n g y
      · obtain ⟨u,w,b,p,z⟩ := e y (FibSplit.root m l a) n
        have v := (m.eqv n).trans a p
        obtain ⟨x,q,r⟩ := ih w (FibSplit.root m l v) u
        refine ⟨x,(m.eqv n).trans v (past m _ _ _ _ b q),fun k => ?_⟩
        rcases List.mem_cons.mp k with rfl|k
        · exact z ((m.eqv _).symm q)
        exact r k
      obtain ⟨x,q,r⟩ := ih g l n
      exact ⟨x,q,fun k => (List.mem_cons.mp k).elim (fun b => a (b ▸ q)) r⟩

/-- The candidate set depends only on the current class and its record.
    In the stem, make a choice that leaves it at the next tick. Elsewhere
    avoid each earlier witness on the same ancestral line. -/
def Can (s : Slice H) (h : H) (t : Nat) (C : H → Prop) (xs : List H) (x : H) :=
  C x ∧ ¬s (t+1) h x ∧ (C h ∨ x ∉ xs)

noncomputable def select (s : Slice H) (h : H) (t : Nat) (C : H → Prop) (xs : List H) : H :=
  @dite H (∃ x, Can s h t C xs x) (Classical.propDecidable _)
    (fun d => Classical.choose d) (fun _ => h)

noncomputable def record (s : Slice H) (h : H) : Nat → H → List H
  | 0, _ => []
  | t+1, g => select s h t (s t g) (record s h t g) :: record s h t g

noncomputable def pick (s : Slice H) (h : H) (t : Nat) (g : H) :=
  select s h t (s t g) (record s h t g)

theorem choice_ok (m : Memory s) (u : Strict s h) (a : Many s h)
    (b : s 0 h g) (t : Nat) : Can s h t (s t g) (record s h t g) (pick s h t g) := by
  have y : ∃ x, Can s h t (s t g) (record s h t g) x := by
    by_cases l : s t h g
    · obtain ⟨w,k,f⟩ := u t
      exact ⟨w,(m.eqv _).trans ((m.eqv _).symm l) k,f,.inl ((m.eqv _).symm l)⟩
    obtain ⟨x,p,q⟩ := a g b t (record s h t g)
    exact ⟨x,p,fun e => l ((m.eqv _).trans (m.back t _ _ e) ((m.eqv _).symm p)),.inr q⟩
  unfold pick select
  rw [dif_pos y]
  exact Classical.choose_spec y

theorem same_pick (m : Memory s) (h : H) (e : s t g w) : pick s h t g=pick s h t w := by
  have C (n : Nat) (b : s n g w) : s n g=s n w :=
    funext fun _ => propext ⟨(m.eqv _).trans ((m.eqv _).symm b),(m.eqv _).trans b⟩
  have d : record s h t g=record s h t w := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have u := m.back t _ _ e
      rw [record,record,C t u,ih u]
  unfold pick
  rw [C _ e,d]

theorem recorded (s : Slice H) (h g : H) (e : i<j) : pick s h i g ∈ record s h j g := by
  induction e with
  | refl => exact .head _
  | step _ ih => exact .tail _ ih

def mark (s : Slice H) (h : H) : Val H
  | _,0,_ => False
  | _,t+1,g => pick s h t g=g

theorem once (m : Memory s) (u : Strict s h) (a : Many s h)
    (b : s 0 h g) (l : i<j) (e : pick s h i g=g) : pick s h j g≠g := by
  have y := choice_ok m u a b i
  rw [e] at y
  intro z
  have k := choice_ok m u a b j
  rw [z] at k
  rcases k.2.2 with c|c
  · exact y.2.1 (past m _ _ _ _ l ((m.eqv j).symm c))
  have p := recorded s h g l
  rw [e] at p
  exact c p

theorem assign (m : Memory s) (u : Strict s h) (a : Many s h) :
    dst s (mark s h) formula 0 h := by
  apply (laws m).mpr
  refine ⟨?_,?_,?_⟩
  · intro t g b
    cases t with
    | zero => exact id
    | succ t =>
      intro e
      exact (choice_ok m u a (past m 0 _ _ _ (Nat.zero_le _) b) t).2.1
        ((show pick s h t g=g from e).symm ▸ b)
  · intro g b
    by_cases y : ∃ i, pick s h i g=g
    · obtain ⟨i,p⟩ := y
      refine ⟨i+2,fun j l => ?_⟩
      cases j with
      | zero => omega
      | succ j => exact once m u a b (by omega : i<j) p
    refine ⟨0,fun j _ => ?_⟩
    cases j with
    | zero => exact id
    | succ j => exact fun z => y ⟨j,z⟩
  · intro g b t
    have l := (choice_ok m u a b t).1
    exact ⟨_,l,(same_pick m h l).symm⟩

theorem correspondence (m : Memory s) :
    (∃ v, dst s v formula 0 h) ↔ Strict s h ∧ Many s h :=
  ⟨fun ⟨_,e⟩ => ⟨strict m e,many m e⟩,fun ⟨u,a⟩ => ⟨_,assign m u a⟩⟩

theorem ext_frame (m : Memory s) (d : Distinct s) :
    (∃ v, dst s v formula 0 h) ↔ Strict s h ∧ Sharp.Splits s h :=
  (correspondence m).trans (and_congr Iff.rfl (many_iff m d))

end Foundations.FibExt
