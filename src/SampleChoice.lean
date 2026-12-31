import Sample
set_option autoImplicit false

namespace Foundations.LinearSplit
open Recall
variable {H : Type} {s : Slice H} {h : H}

/-- 每一步选一条当时还在主类、下一刻已经离开的历史。 -/
def Sequence (s : Slice H) (h : H) :=
  ∃ g : Nat → H, ∀ n, s n h (g n) ∧ ¬s (n+1) h (g n)

theorem leaves (n : Nat) : fan n none (some n) ∧ ¬fan (n+1) none (some n) :=
  ⟨fun _ a => ⟨fun _ => a,fun _ => trivial⟩,
    fun d => Nat.not_succ_le_self _ ((d (n+1) (Nat.le_refl _)).mp trivial)⟩

theorem Contains.sequence (z : Contains s h) : Sequence s h := by
  obtain ⟨g,rfl,p⟩ := z
  exact ⟨fun i => g (some i),fun i =>
    ⟨(p i _ _).mpr (leaves i).1,fun d => (leaves i).2 ((p _ _ _).mp d)⟩⟩

def holdsDec (t : Nat) : ∀ i, Decidable (HoldsTo t i)
  | none => isTrue trivial
  | some n => inferInstanceAs (Decidable (t≤n))

theorem gone {t : Nat} {i j : Option Nat} (d : fan t i j) (b : ¬HoldsTo t i) : i=j := by
  have c : ¬HoldsTo t j := fun u => b ((d _ (Nat.le_refl _)).mpr u)
  cases i with
  | none => exact False.elim (b trivial)
  | some x =>
    cases j with
    | none => exact False.elim (c trivial)
    | some y =>
      have u : x<t := Nat.lt_of_not_le b
      have v : y<t := Nat.lt_of_not_le c
      exact congrArg some (Nat.le_antisymm
        ((d x (Nat.le_of_lt u)).mp (Nat.le_refl _))
        ((d y (Nat.le_of_lt v)).mpr (Nat.le_refl _)))

/-- 已给定离开序列时，记忆足以确定其上所有同类关系。 -/
theorem Sequence.contains (m : Memory s) (z : Sequence s h) : Contains s h := by
  obtain ⟨f,e⟩ := z
  let g := fun i : Option Nat => i.elim h f
  have schedule (t : Nat) (i : Option Nat) : s t h (g i) ↔ HoldsTo t i := by
    cases i with
    | none => exact ⟨fun _ => trivial,fun _ => (m.eqv t).refl _⟩
    | some n => exact ⟨fun u => Nat.le_of_not_lt (fun b => (e n).2 (past m _ _ _ _ b u)),
        fun b => past m _ _ _ _ b (e n).1⟩
  refine ⟨g,rfl,fun t i j => ⟨fun d k l => ?_,fun d => ?_⟩⟩
  · have u := past m k _ _ _ l d
    exact (schedule k i).symm.trans (Iff.trans
      ⟨fun b => (m.eqv k).trans b u,fun b => (m.eqv k).trans b ((m.eqv k).symm u)⟩
      (schedule k j))
  · cases holdsDec t i with
    | isTrue b =>
      exact (m.eqv t).trans ((m.eqv t).symm ((schedule t i).mpr b))
        ((schedule t j).mpr ((d _ (Nat.le_refl _)).mp b))
    | isFalse b =>
      cases gone d b
      exact (m.eqv t).refl _

theorem sequence_iff (m : Memory s) : Sequence s h ↔ Contains s h :=
  ⟨Sequence.contains m,Contains.sequence⟩

/-- 宇宙固定为库中 Slice 所用的 Type 0。 -/
def CountableChoice :=
  ∀ A : Nat → Type, (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)

def FanPrinciple :=
  ∀ {H : Type} {s : Slice H} {h : H}, Memory s → Strict s h → Contains s h

theorem of_countable (c : CountableChoice) : FanPrinciple := by
  intro H s h m d
  let A := fun n => {g : H // s n h g ∧ ¬s (n+1) h g}
  have u (n : Nat) : Nonempty (A n) := by
    obtain ⟨g,e⟩ := d n
    exact ⟨⟨g,e⟩⟩
  obtain ⟨f⟩ := c A u
  exact Sequence.contains m ⟨fun n => (f n).val,fun n => (f n).property⟩

namespace Family
variable {A : Nat → Type}

def project : Option (Sigma A) → Option Nat
  | none => none
  | some u => some u.1

def model (A : Nat → Type) := Sample.pull fan (project (A:=A))

theorem frame (A : Nat → Type) : Memory (model A) := Sample.memory memory project

theorem each (z : ∀ n, Nonempty (A n)) : Strict (model A) none := by
  intro n
  obtain ⟨a⟩ := z n
  exact ⟨some ⟨n,a⟩,leaves n⟩

/-- 历史属于哪一个纤维由离开时刻唯一确定，与其上的值无关。 -/
theorem index {n i : Nat} (a : fan n none (some i)) (b : ¬fan (n+1) none (some i)) :
    i=n := by
  have u : n≤i := (a n (Nat.le_refl _)).mp trivial
  have v : ¬n<i := fun d => b (fun _ l => ⟨fun _ => Nat.le_trans l d,fun _ => trivial⟩)
  exact Nat.le_antisymm (Nat.le_of_not_lt v) u

def value (n : Nat) (x : Option (Sigma A))
    (d : model A n none x ∧ ¬model A (n+1) none x) : A n := by
  cases x with
  | none => exact False.elim (d.2 ((frame A).eqv _ |>.refl _))
  | some u =>
    have e : u.1=n := index d.1 d.2
    exact e ▸ u.2

end Family

theorem to_countable (p : FanPrinciple) : CountableChoice := by
  intro A u
  obtain ⟨g,d⟩ := (p (Family.frame A) (Family.each u)).sequence
  exact ⟨fun n => Family.value n (g n) (d n)⟩

theorem fan_iff_countable : FanPrinciple ↔ CountableChoice :=
  ⟨to_countable,of_countable⟩

end Foundations.LinearSplit
