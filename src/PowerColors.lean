import PowerLift
set_option autoImplicit false
namespace Foundations.Power
open Recall Recall.BForm BinaryTree FoundationsCheck TreeRank Classical Higher Higher.Lift Blocks
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H}
  {r : Slice Tree} {a b d : Tree} {n t i m : Nat}

structure Rich (s : Slice H) (h : H) (v : Val H) (m : Nat) where
  base : Supply s h v
  code : Nat → H → Nat
  agree : ∀ t x, s 0 h x → ∀ y, s (t+1) x y → code t x=code t y
  send : ∀ t x, s 0 h x → ∀ k, 0<k → k<m →
    ∃ y, s t x y ∧ v 0 (t+1) y ∧ code t y=k

def swap (a b : Nat) := if b=a then 0 else if b=0 then a else b

theorem unswap (a b : Nat) : swap a (swap a b)=b := by
  by_cases u : b=a
  · subst b;by_cases z : a=0 <;> simp [swap,z]
  by_cases z : b=0
  · subst b;simp [swap,u]
  simp [swap,u,z]

theorem slot {a b : Fin m} (z : a≠b) :
    0<swap a.val b.val ∧ swap a.val b.val<m := by
  have k : b.val≠a.val := fun w => z (Fin.ext w.symm)
  simp only [swap,if_neg k]
  split <;> omega

structure Branches (r : Slice Tree) (m : Nat) where
  color : Nat → Tree → Fin m
  refineAt : ∀ t a b, r t a b → (color t a=color t b ↔ r (t+1) a b)

namespace Branches
variable (B : Branches r m)
def Child (t : Nat) (a : Tree) (k : Nat) (b : Tree) :=
  r t a b ∧ (B.color t b).val = swap (B.color t a).val k

noncomputable def choose (t : Nat) (a : Tree) (k : Nat) :=
  if z : ∃ b, B.Child t a k b then (least _ z).choose else a

theorem owns (q : Memory r) (t : Nat) (a : Tree) (k : Nat) (u : Minimum r t a) :
    r t a (B.choose t a k) ∧ Minimum r (t+1) (B.choose t a k) := by
  unfold choose
  split
  · next z =>
    obtain ⟨⟨e,g⟩,l⟩ := (least _ z).choose_spec
    refine ⟨e,fun x h => l _ ⟨(q.eqv _).trans e (q.back _ _ _ h),?_⟩⟩
    rw [←(B.refineAt _ _ _ (q.back _ _ _ h)).mpr h,g]
  exact ⟨(q.eqv _).refl _,fun x h => u x (q.back _ _ _ h)⟩

theorem build (R : Rich s h v m) (q : Memory r) : Nonempty (Guide s h v r) := by
  refine ⟨fun t a x => B.choose t a (R.code t x),?_,fun t a _ => B.owns q t a _,?_⟩
  · intro t x u y e a;simp only [R.agree t x u _ e]
  intro t a b l g x e
  let k := swap (B.color t a).val (B.color t b).val
  obtain ⟨p,z⟩ := slot (a:=B.color t a) (b:=B.color t b)
    (fun eq => g.2 ((B.refineAt _ _ _ g.1).mp eq))
  obtain ⟨y,d,o,f⟩ := R.send t x e k p z
  refine ⟨y,d,o,?_⟩
  simp only [f]
  have want : ∃ w, B.Child t a k w := ⟨b,g.1,(unswap ..).symm⟩
  let v := (least _ want).choose
  have h : B.Child t a k v := (least _ want).choose_spec.1
  have hb : r (t+1) v b := (B.refineAt _ _ _ ((q.eqv _).trans ((q.eqv _).symm h.1) g.1)).mp
    (Fin.ext (h.2.trans (unswap ..)))
  rw [choose,dif_pos want]
  have ne : rank a ≠ rank v := by
    intro w
    exact g.2 (rank_inj _ _ w ▸ hb)
  exact ⟨hb,Nat.lt_of_le_of_ne (l v h.1) ne⟩
end Branches

theorem color_bound (w : Val Tree) (P : List BForm) (n : Nat) (l : 2^P.length≤m) :
    Nonempty (Branches (grouped w P n) m) := by
  let c := fun t => (LogCheck.pack l w (t+1)).choose
  refine ⟨c,?_⟩
  intro t a b e
  rw [show c t a=c t b ↔ Same w P (t+1) a b from (LogCheck.pack l w (t+1)).choose_spec _ _]
  refine ⟨fun h => ⟨e.1,fun i u => ?_⟩,fun h => h.2 _ (Nat.le_refl _)⟩
  by_cases b : i=t+1
  · subst i;exact h
  exact e.2 i (by omega)

theorem lift (u : Memory s) (R : Rich s h v m) (w : Val Tree) (P : List BForm)
    (l : 2^P.length≤m) (n : Nat) (x : Tree) :
    ∃ π, Lift s h (grouped w P n) n x π ∧ (x=root → π h=root) := by
  obtain ⟨B⟩ := color_bound w P n l
  obtain ⟨G⟩ := B.build R (grouped_mem w P n)
  exact G.exists_map u R.base (grouped_mem w P n) n x
end Foundations.Power
