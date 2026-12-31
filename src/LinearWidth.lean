import LinearSplit
set_option autoImplicit false
namespace Foundations.LinearSplit
open Recall Recall.BForm Encoding BinaryTree Blocks TraceGame Polarity
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {a : BForm}

def Contains (s : Slice H) (h : H) :=
  ∃ g : Option Nat → H, g none=h ∧ ∀ t i j, s t (g i) (g j) ↔ fan t i j

/-- The same embedded histories witness every finite layer simultaneously. -/
theorem contains_iff (m : Memory s) : Contains s h ↔ Strict s h := by
  constructor
  · rintro ⟨g,rfl,e⟩ t
    obtain ⟨i,p,q⟩ := loses t
    exact ⟨g i,(e t _ _).mpr p,fun u => q ((e _ _ _).mp u)⟩
  · intro z
    let g : Option Nat → H := fun i => i.elim h (fun n => Classical.choose (z n))
    have schedule (t : Nat) (i : Option Nat) : s t h (g i) ↔ HoldsTo t i := by
      cases i with
      | none => exact ⟨fun _ => trivial,fun _ => (m.eqv t).refl _⟩
      | some n =>
        have e : s n h (g (some n)) ∧ ¬s (n+1) h (g (some n)) := Classical.choose_spec (z n)
        exact ⟨fun u => Nat.le_of_not_lt (fun b => e.2 (past m _ _ _ _ b u)),
          fun b => past m _ _ _ _ b e.1⟩
    refine ⟨g,rfl,fun t i j => ⟨fun d k l => ?_,fun d => ?_⟩⟩
    · have u := past m k _ _ _ l d
      rw [← schedule,← schedule]
      exact ⟨fun b => (m.eqv k).trans b u,fun b => (m.eqv k).trans b ((m.eqv k).symm u)⟩
    · by_cases b : HoldsTo t i
      · exact (m.eqv t).trans ((m.eqv t).symm ((schedule t i).mpr b))
          ((schedule t j).mpr ((d _ (Nat.le_refl _)).mp b))
      have c : ¬HoldsTo t j := fun e => b ((d _ (Nat.le_refl _)).mpr e)
      suffices i=j by rw [this];exact (m.eqv t).refl _
      cases i with
      | none => exact False.elim (b trivial)
      | some x =>
        cases j with
        | none => exact False.elim (c trivial)
        | some y =>
          change ¬t≤x at b
          change ¬t≤y at c
          have a : x≤y := (d x (by omega)).mp (Nat.le_refl _)
          have z : y≤x := (d y (by omega)).mpr (Nat.le_refl _)
          exact congrArg some (Nat.le_antisymm a z)

theorem frame (m : Memory s) : (∃ v, dst s v formula 0 h) ↔ Contains s h :=
  (correspondence ..).trans (contains_iff m).symm

/-- Count only the equivalence classes contained in the initial class. -/
def AtMost (s : Slice H) (h : H) (t k : Nat) :=
  ∃ code : H → Fin k, ∀ g w, s 0 h g → s 0 h w → (s t g w ↔ code g=code w)

theorem fan_width (t : Nat) : AtMost fan none t (t+1) := by
  let stop := fun g : Option Nat => g.getD t
  let code : Option Nat → Fin (t+1) := fun g => ⟨min (stop g) t,by omega⟩
  have a (k : Nat) (l : k≤t) (g : Option Nat) : HoldsTo k g ↔ k≤(code g).val := by
    cases g <;> simp [HoldsTo,code,stop,Option.getD,l] <;> omega
  refine ⟨code,fun g w _ _ => ⟨fun e => ?_,fun e k l => ?_⟩⟩
  · have c (g : Option Nat) : (code g).val≤t := Nat.le_of_lt_succ (code g).isLt
    have both (k : Nat) (l : k≤t) : k≤(code g).val ↔ k≤(code w).val :=
      (a k l g).symm.trans ((e k l).trans (a k l w))
    exact Fin.ext (Nat.le_antisymm ((both _ (c g)).mp (Nat.le_refl _))
      ((both _ (c w)).mpr (Nat.le_refl _)))
  · rw [a k l,a k l,e]

/-- The largest time up through t when the history is still with the root. -/
noncomputable def last (s : Slice H) (h g : H) : Nat → Nat
  | 0 => 0
  | t+1 => @ite Nat (s (t+1) h g) (Classical.propDecidable _) (t+1) (last s h g t)

theorem mark (m : Memory s) {g : H} (e : s 0 h g) (t : Nat) :
    last s h g t≤t ∧ ∀ k, k≤t → (s k h g ↔ k≤last s h g t) := by
  induction t with
  | zero =>
    refine ⟨Nat.le_refl _,fun k b => ⟨fun _ => b,fun _ => ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero b];exact e
  | succ t ih =>
    rw [last]
    by_cases y : s (t+1) h g
    · rw [if_pos y]
      exact ⟨Nat.le_refl _,fun k b => ⟨fun _ => b,fun _ => past m _ _ _ _ b y⟩⟩
    · rw [if_neg y]
      refine ⟨ih.1.step,fun k b => ?_⟩
      rcases Nat.eq_or_lt_of_le b with rfl|v
      · exact ⟨fun u => False.elim (y u),fun u => False.elim (by omega)⟩
      · exact ih.2 _ (Nat.le_of_lt_succ v)

theorem narrow (m : Memory s) (h : H) (t : Nat) :
    AtMost (spine s h false) h t (t+1) := by
  let code : H → Fin (t+1) := fun g => ⟨min (last s h g t) t, by omega⟩
  have cut (g : H) (d : spine s h false 0 h g) (k : Nat) (l : k≤t) :
      s k h g ↔ k≤(code g).val := by
    have u := mark m ((spine_root m h false 0 g).mp d) t
    change s k h g ↔ k≤min (last s h g t) t
    rw [Nat.min_eq_left u.1];exact u.2 k l
  refine ⟨code,fun g w x y => ⟨fun e => ?_,fun e k l => ?_⟩⟩
  · have c (g : H) : (code g).val≤t := Nat.le_of_lt_succ (code g).isLt
    have both (k : Nat) (l : k≤t) : k≤(code g).val ↔ k≤(code w).val :=
      (cut g x k l).symm.trans ((e k l).trans (cut w y k l))
    exact Fin.ext (Nat.le_antisymm ((both _ (c g)).mp (Nat.le_refl _))
      ((both _ (c w)).mpr (Nat.le_refl _)))
  · rw [cut g x k l,cut w y k l,e]

theorem negative_model (m : Memory s) (e : dst s v a 0 h) (b : inside false true a) :
    ∃ r : Slice H, Memory r ∧ dst r v a 0 h ∧ (∀ t g, r t h g ↔ s t h g) ∧
      (∀ t, AtMost r h t (t+1)) :=
  ⟨_,spine_mem m h false,(spine_transfer m v h false a 0).1 b e,
    spine_root m h false,narrow m h⟩

end Foundations.LinearSplit
