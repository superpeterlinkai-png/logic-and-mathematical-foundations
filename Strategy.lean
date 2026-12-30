import TraceGame
set_option autoImplicit false
namespace Foundations.TraceGame
open Foundations.Recall

variable {k m : Nat}

/-- Observations up to and including the given round. -/
def Agree (y z : Stream k) (i : Nat) :=
  ∀ n, n ≤ i → ∀ j, y n j ↔ z n j

theorem read_prefix {y z : Stream k} {u w : Stream m} {last : Nat}
    (movesEq : Agree y z last) (repliesEq : Agree u w last)
    (f : Finite k m) (i : Nat) (b : i ≤ last) :
    read y u last f i ↔ read z w last f i := by
  induction f generalizing i with
  | play j => exact movesEq i b j
  | reply j => exact repliesEq i b j
  | neg _ ih => exact not_congr (ih i b)
  | conj _ _ ih jh => exact and_congr (ih i b) (jh i b)
  | next _ ih =>
    exact ⟨fun p => ⟨p.1,(ih _ p.1).mp p.2⟩,fun p => ⟨p.1,(ih _ p.1).mpr p.2⟩⟩
  | untilF _ _ ih jh =>
    constructor
    · rintro ⟨n,l,h,p,q⟩
      exact ⟨n,l,h,(jh n h).mp p,fun s a c =>
        (ih s (Nat.le_of_lt (Nat.lt_of_lt_of_le c h))).mp (q s a c)⟩
    · rintro ⟨n,l,h,p,q⟩
      exact ⟨n,l,h,(jh n h).mpr p,fun s a c =>
        (ih s (Nat.le_of_lt (Nat.lt_of_lt_of_le c h))).mpr (q s a c)⟩

def finish (k i : Nat) := start k i + k
def slot (i : Nat) (j : Fin k) := start k i + (j.val+1)

theorem next_start (k i : Nat) : start k (i+1) = finish k i + 1 := Nat.succ_mul i (k+1)

theorem start_le (k i n : Nat) : start k i ≤ start k n ↔ i ≤ n := by
  rw [← Nat.not_lt,← Nat.not_lt]
  exact not_congr (Nat.mul_lt_mul_right (Nat.succ_pos k))

theorem finish_le (k i n : Nat) : finish k i ≤ finish k n ↔ i ≤ n := by
  unfold finish
  rw [← start_le k i n]
  omega

theorem finish_before {i n : Nat} (k : Nat) (h : i < n) : finish k i < start k n := by
  have e := (start_le k (i+1) n).mpr h
  rw [next_start] at e
  exact e

theorem slot_range (i : Nat) (j : Fin k) :
    start k i < slot i j ∧ slot i j ≤ finish k i := by
  unfold slot finish
  omega

theorem slot_bound {n i : Nat} (j : Fin k) (h : n ≤ i) : slot n j ≤ finish k i :=
  Nat.le_trans (slot_range n j).2 ((finish_le k n i).mpr h)

theorem slot_index {i n : Nat} {j : Fin k} (h : slot i j ≤ finish k n) : i ≤ n := by
  have a := (slot_range i j).1
  by_cases p : i ≤ n
  · exact p
  · have b := finish_before k (Nat.lt_of_not_ge p)
    omega

/-- Serialize a play with no stop signs. The bit at every boundary is false. -/
def wire (y : Stream k) (t : Nat) := ∃ (i : Nat) (j : Fin k), t = slot i j ∧ y i j

theorem wire_boundary (y : Stream k) (i : Nat) : ¬wire y (start k i) := by
  rintro ⟨n,j,e,_⟩
  obtain ⟨l,u⟩ := slot_range n j
  by_cases b : n < i
  · have a := finish_before k b
    omega
  · have a := (start_le k i n).mpr (Nat.le_of_not_gt b)
    omega

theorem wire_slot (y : Stream k) (i : Nat) (j : Fin k) : wire y (slot i j) ↔ y i j := by
  constructor
  · rintro ⟨n,a,e,p⟩
    have ni : n ≤ i := slot_index (j := a) (e ▸ (slot_range i j).2)
    have il : i ≤ n := slot_index (j := j) (e.symm ▸ (slot_range n a).2)
    have eq := Nat.le_antisymm ni il
    subst n
    have ja : j = a := by unfold slot at e; exact Fin.ext (by omega)
    exact ja.symm ▸ p
  · exact fun p => ⟨i,j,rfl,p⟩

theorem wire_agree {y z : Stream k} {i t : Nat} (a : Agree y z i) (le : t ≤ finish k i) :
    wire y t = wire z t := by
  apply propext
  constructor
  · rintro ⟨n,j,e,p⟩
    exact ⟨n,j,e,(a n (slot_index (j := j) (e ▸ le)) j).mp p⟩
  · rintro ⟨n,j,e,p⟩
    exact ⟨n,j,e,(a n (slot_index (j := j) (e ▸ le)) j).mpr p⟩

namespace Tree
variable {H : Type} {r : Slice H} {v : Val H} {root : H} {f : Finite k m}
  (T : Tree f r v root)

abbrev Rooted (r : Slice H) (root : H) := {h : H // r 0 root h}

theorem branch_rooted (t : Nat) (b : Prop) (h : Rooted r root) :
    ∃ g : Rooted r root, r t h.val g.val ∧ (v 0 (t+1) g.val ↔ b) := by
  obtain ⟨g,e,p⟩ := T.branch h.val h.property t b
  exact ⟨⟨g,(T.mem.eqv 0).trans h.property (past T.mem 0 t _ _ (Nat.zero_le _) e)⟩,e,p⟩

/-- Fix each successor choice once, before the entire input stream is known. -/
noncomputable def follow (t : Nat) (b : Prop) (h : Rooted r root) : Rooted r root :=
  Classical.choose (T.branch_rooted t b h)

theorem follow_spec (t : Nat) (b : Prop) (h : Rooted r root) :
    r t h.val (T.follow t b h).val ∧ (v 0 (t+1) (T.follow t b h).val ↔ b) :=
  Classical.choose_spec (T.branch_rooted t b h)

noncomputable def run (y : Stream k) : Nat → Rooted r root
  | 0 => ⟨root,(T.mem.eqv 0).refl root⟩
  | t+1 => T.follow t (wire y (t+1)) (run y t)

theorem run_agree {y z : Stream k} {i : Nat} (a : Agree y z i) (t : Nat)
    (le : t ≤ finish k i) : T.run y t = T.run z t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,run,wire_agree a le,ih (Nat.le_of_succ_le le)]

theorem run_bit (y : Stream k) (t : Nat) : v 0 t (T.run y t).val ↔ wire y t := by
  cases t with
  | zero =>
    have n : ¬wire y 0 := by simpa only [start,Nat.zero_mul] using wire_boundary y 0
    exact ⟨fun h => False.elim (T.initial _ (T.run y 0).property h),
      fun p => False.elim (n p)⟩
  | succ t => exact (T.follow_spec t _ _).2

theorem run_past (y : Stream k) {s t : Nat} (e : s ≤ t) :
    r s (T.run y s).val (T.run y t).val := by
  induction e with
  | refl => exact (T.mem.eqv _).refl _
  | @step t h ih =>
    have edge : r t (T.run y t).val (T.run y (t+1)).val := (T.follow_spec t _ _).1
    exact (T.mem.eqv s).trans ih (past T.mem s t _ _ h edge)

noncomputable def strategy (y : Stream k) : Stream m :=
  fun i j => v (j.val+2) (finish k i) (T.run y (finish k i)).val

theorem causal (y z : Stream k) (i : Nat) (h : Agree y z i) (j : Fin m) :
    T.strategy y i j ↔ T.strategy z i j := by
  unfold strategy
  rw [T.run_agree h _ (Nat.le_refl _)]

/-- At a finite horizon we need just one stopped branch. Its earlier replies
    must coincide with those already chosen on the live prefixes. -/
theorem stopped (y : Stream k) (last : Nat) :
    ∃ g : Rooted r root, First k v g.val last ∧
      Agree (moves k v g.val) y last ∧ Agree (replies k m v g.val) (T.strategy y) last := by
  let t := finish k last
  obtain ⟨g,e,p⟩ := T.branch_rooted t True (T.run y t)
  have same (s : Nat) (b : s ≤ t) : r s (T.run y s).val g.val :=
    (T.mem.eqv s).trans (T.run_past y b) (past T.mem s t _ _ b e)
  have bits (s : Nat) (b : s ≤ t) : v 0 s g.val ↔ wire y s :=
    (T.constBit _ (T.run y s).property s _ (same s b)).symm.trans (T.run_bit y s)
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · rw [next_start]
    exact p.mpr True.intro
  · intro i bi a
    have l := (finish_le k i last).mpr bi
    have u : start k i ≤ t := Nat.le_trans (Nat.le_add_right _ _) l
    exact wire_boundary y i ((bits _ u).mp a)
  · intro i bi j
    exact (bits _ (slot_bound j bi)).trans (wire_slot y i j)
  · intro i bi j
    have h := same _ ((finish_le k i last).mpr bi)
    exact (T.constReply _ (T.run y (finish k i)).property _ _ h j).symm

theorem avoid : Avoid f := by
  refine ⟨T.strategy,T.causal,?_⟩
  intro y last p
  obtain ⟨g,first,a,b⟩ := T.stopped y last
  exact T.reject g.val g.property last first ((read_prefix a b f 0 (Nat.zero_le last)).mpr p)

end Tree


namespace BitHistory

abbrev Bits := Nat → Prop
def bit (h : Bits) (t : Nat) := 0 < t ∧ h t
def rel : Slice Bits := fun t h g => ∀ s, s ≤ t → (bit h s ↔ bit g s)

theorem memory : Memory rel := by
  refine ⟨fun t => ⟨fun _ _ _ => Iff.rfl,?_,?_⟩,?_⟩
  · exact fun p s l => (p s l).symm
  · exact fun p q s l => (p s l).trans (q s l)
  · exact fun _ _ _ p s l => p s (Nat.le_succ_of_le l)

theorem split (h : Bits) (t : Nat) (b : Prop) :
    ∃ g, rel t h g ∧ (bit g (t+1) ↔ b) := by
  let g : Bits := fun s => if s = t+1 then b else h s
  refine ⟨g,?_,?_⟩
  · intro s l
    unfold bit
    dsimp only [g]
    rw [if_neg (show s ≠ t+1 by omega)]
  · unfold bit
    dsimp only [g]
    rw [if_pos rfl]
    exact ⟨And.right,fun p => ⟨Nat.succ_pos _,p⟩⟩

def input (k : Nat) (h : Bits) : Stream k := fun i j => bit h (slot i j)

def value (σ : Stream k → Stream m) : Val Bits
  | 0, t, h => bit h t
  | 1, t, _ => ∃ i, t = start k i
  | p+2, t, h =>
      ∃ (j : Fin m) (i : Nat), p = j.val ∧ t = finish k i ∧ σ (input k h) i j

theorem reply_value (σ : Stream k → Stream m) (h : Bits) (i : Nat) (j : Fin m) :
    value σ (j.val+2) (finish k i) h ↔ σ (input k h) i j := by
  constructor
  · rintro ⟨a,n,e,b,p⟩
    have jn : j = a := Fin.ext e
    have ni : n = i := Nat.le_antisymm ((finish_le k n i).mp (Nat.le_of_eq b.symm))
      ((finish_le k i n).mp (Nat.le_of_eq b))
    subst a
    subst n
    exact p
  · exact fun p => ⟨j,i,rfl,rfl,p⟩

theorem same_input {h g : Bits} {i : Nat} (a : rel (finish k i) h g) :
    Agree (input k h) (input k g) i :=
  fun _ n j => a _ (slot_bound j n)

theorem same_reply (σ : Stream k → Stream m)
    (causal : ∀ y z i, Agree y z i → ∀ j, σ y i j ↔ σ z i j)
    {h g : Bits} {t : Nat} (e : rel t h g) (p : Nat) :
    value σ (p+2) t h ↔ value σ (p+2) t g := by
  constructor
  · rintro ⟨j,i,b,c,a⟩
    exact ⟨j,i,b,c,(causal _ _ i (same_input (c ▸ e)) j).mp a⟩
  · rintro ⟨j,i,b,c,a⟩
    exact ⟨j,i,b,c,(causal _ _ i (same_input (c ▸ e)) j).mpr a⟩

theorem all_replies (σ : Stream k → Stream m) (h : Bits) :
    replies k m (value σ) h = σ (input k h) :=
  funext fun i => funext fun j => propext (reply_value σ h i j)

theorem has_tree {f : Finite k m} (p : Avoid f) : HasTree f := by
  obtain ⟨σ,causal,no⟩ := p
  refine ⟨Bits,rel,value σ,fun _ => False,memory,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ q => Nat.lt_irrefl 0 q.1
  · exact fun _ _ _ => Iff.rfl
  · exact fun _ _ t _ e => e t (Nat.le_refl _)
  · exact fun _ _ _ _ e j => same_reply σ causal e j.val
  · exact fun h _ => split h
  · intro h _ last _
    rw [all_replies]
    exact no (input k h) last

end BitHistory

/-- Equivalence includes zero input bits, zero reply bits, and last = 0.
    The forward construction does not require a history for every infinite play. -/
theorem tree_iff {k m : Nat} (f : Finite k m) : HasTree f ↔ Avoid f := by
  constructor
  · rintro ⟨_,_,_,_,T⟩
    exact T.avoid
  · exact BitHistory.has_tree

end Foundations.TraceGame

