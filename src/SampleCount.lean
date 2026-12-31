import SampleDigits
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Sample
open Recall Layers Encoding Polarity Bridge LinearSplit
variable {H I : Type} {s : Slice H} {f : BForm} {t : Nat}

theorem Bound.atMost (b : Bound f s) (h : H) (t : Nat) :
    AtMost s h t (1+t*2^nodes f) := by
  obtain ⟨code,e⟩ := b t
  exact ⟨fun x => number (code x),fun g w _ _ => (e g w).trans (number_inj ..).symm⟩

/-- 所有时刻共用同一组选定的历史。 -/
def Measured (f : BForm) := ∃ (s : Slice (Names f)) (v : Val (Names f)),
  Memory s ∧ (∀ g, s 0 none g) ∧ Stable s none ∧
    (∀ t, AtMost s none t (1+t*2^nodes f)) ∧ dst s v f 0 none

theorem Small.width (e : Small f) : Measured f := by
  obtain ⟨s,v,m,a,b,c,d⟩ := e
  exact ⟨s,v,m,a,b,c.atMost none,d⟩

theorem signed_width [DecidableEq I] [Tableau.Enum I] (i : I) (z : ∃ b, inside b true f) :
    Tableau.Sat (embed I f) ↔ Measured f := by
  refine ⟨fun e => ((signed_iff i z).mp e).width,?_⟩
  rintro ⟨s,v,m,_,d,_,e⟩
  exact Bridge.sufficient i (extract m d e)

theorem two_width [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : (BinaryTree.scopes f).length≤2) :
    Tableau.Sat (embed I f) ↔ Measured f := signed_width i (unique_sign z true)

end Foundations.Sample

namespace Foundations.LinearSplit
open Recall
variable {H : Type} {s : Slice H} {h : H} {t k : Nat}

/-- 删除首元素，把末编号移到空出的位置。 -/
theorem limit_of_injection {n k : Nat} (p : Fin n → Fin k)
    (e : ∀ i j, p i=p j → i=j) : n≤k := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => exact Fin.elim0 (p 0)
    | succ k =>
      have apart (i : Fin n) : (p i.succ).val≠(p 0).val :=
        fun u => Fin.succ_ne_zero i (e _ _ (Fin.ext u))
      have top (j : Fin (k+1)) (a : ¬j.val<k) : j.val=k :=
        Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt a)
      let q : Fin n → Fin k := fun i =>
        ⟨if (p i.succ).val<k then (p i.succ).val else (p 0).val,by
          by_cases b : (p i.succ).val<k
          · rw [if_pos b];exact b
          · rw [if_neg b]
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (p 0).isLt)
              (fun u => apart i ((top _ b).trans u.symm))⟩
      apply Nat.succ_le_succ
      apply ih q
      intro i j z
      apply Fin.succ_inj.mp
      apply e
      apply Fin.ext
      have d := congrArg Fin.val z
      dsimp only [q] at d
      by_cases a : (p i.succ).val<k
      · rw [if_pos a] at d
        by_cases b : (p j.succ).val<k
        · rw [if_pos b] at d;exact d
        · rw [if_neg b] at d;exact False.elim (apart i d)
      · rw [if_neg a] at d
        by_cases b : (p j.succ).val<k
        · rw [if_pos b] at d;exact False.elim (apart j d.symm)
        · exact (top _ a).trans (top _ b).symm

theorem Separated.limit (p : Separated s h t) (q : AtMost s h t k) : t+1≤k := by
  obtain ⟨g,d,z⟩ := p
  obtain ⟨u,e⟩ := q
  exact limit_of_injection (fun i => u (g i))
    (fun i j b => (z i j).mp ((e _ _ (d i) (d j)).mpr b))

/-- 固定一层时，只需有限次取出离开者。无需先选取整个无限序列。 -/
theorem finite_steps (z : Strict s h) (t : Nat) :
    ∃ g : Fin t → H, ∀ i, s i.val h (g i) ∧ ¬s (i.val+1) h (g i) := by
  induction t with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨g,d⟩ := ih
    obtain ⟨w,a,b⟩ := z t
    refine ⟨fun i => if u : i.val<t then g ⟨i.val,u⟩ else w,fun i => ?_⟩
    dsimp only
    by_cases u : i.val<t
    · rw [dif_pos u];exact d ⟨i.val,u⟩
    · rw [dif_neg u,Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt u)]
      exact ⟨a,b⟩

theorem finite_lower (m : Memory s) (z : Strict s h) (t : Nat) : Separated s h t := by
  obtain ⟨g,d⟩ := finite_steps z (t+1)
  have ne (i j : Fin (t+1)) (a : i.val<j.val) (e : s t (g i) (g j)) : False :=
    (d i).2 ((m.eqv _).trans (past m _ _ _ _ a (d j).1)
      (past m _ _ _ _ (Nat.le_trans a (Nat.le_of_lt_succ j.isLt)) ((m.eqv t).symm e)))
  refine ⟨g,fun i => past m _ _ _ _ (Nat.zero_le _) (d i).1,
    fun i j => ⟨fun e => ?_,fun u => u ▸ (m.eqv _).refl _⟩⟩
  exact Fin.ext (Nat.le_antisymm
    (Nat.le_of_not_lt (fun a => ne _ _ a ((m.eqv t).symm e)))
    (Nat.le_of_not_lt (fun a => ne _ _ a e)))

theorem strict_width (m : Memory s) (z : Strict s h) (q : AtMost s h t k) : t+1≤k :=
  (finite_lower m z t).limit q

def stamp (t : Nat) : Option Nat → Fin (t+1)
  | none => Fin.last t
  | some i => if a : i<t then ⟨i,Nat.lt_succ_of_lt a⟩ else Fin.last t

theorem stamp_read (i : Option Nat) (a : k≤t) : HoldsTo k i ↔ k≤(stamp t i).val := by
  cases i with
  | none => exact ⟨fun _ => a,fun _ => trivial⟩
  | some j =>
    simp only [stamp]
    by_cases p : j<t
    · rw [dif_pos p];exact Iff.rfl
    · rw [dif_neg p]
      exact ⟨fun _ => a,fun _ => Nat.le_trans a (Nat.le_of_not_lt p)⟩

theorem stamp_width (t : Nat) : AtMost fan none t (t+1) := by
  have b (i : Option Nat) := Nat.le_of_lt_succ (stamp t i).isLt
  refine ⟨stamp t,fun i j _ _ => ⟨fun e => ?_,fun e k a => ?_⟩⟩
  · have u (k : Nat) (a : k≤t) : k≤(stamp t i).val ↔ k≤(stamp t j).val :=
      (stamp_read i a).symm.trans ((e k a).trans (stamp_read j a))
    exact Fin.ext (Nat.le_antisymm ((u _ (b i)).mp (Nat.le_refl _))
      ((u _ (b j)).mpr (Nat.le_refl _)))
  · exact (stamp_read i a).trans ((show k≤(stamp t i).val ↔ k≤(stamp t j).val from
      ⟨fun u => e ▸ u,fun u => e.symm ▸ u⟩).trans (stamp_read j a).symm)

theorem fan_exact (t : Nat) :
    AtMost fan none t (t+1) ∧ ∀ k, AtMost fan none t k → t+1≤k :=
  ⟨stamp_width t,fun _ q => strict_width memory loses q⟩

theorem fan_distinct {i j : Option Nat} (d : ∀ t, fan t i j) : i=j := by
  have a (t : Nat) := d t t (Nat.le_refl _)
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact False.elim (Nat.not_succ_le_self _ ((a (k+1)).mp trivial))
  | some l =>
    cases j with
    | none => exact False.elim (Nat.not_succ_le_self _ ((a (l+1)).mpr trivial))
    | some k => exact congrArg some (Nat.le_antisymm ((a l).mp (Nat.le_refl _))
        ((a k).mpr (Nat.le_refl _)))

/-- 一份 Contains 见证同时给出真正的单射。 -/
theorem Contains.injective (m : Memory s) (z : Contains s h) :
    ∃ g : Option Nat → H, g none=h ∧ (∀ t i j, s t (g i) (g j) ↔ fan t i j) ∧
      ∀ i j, g i=g j → i=j := by
  obtain ⟨g,a,b⟩ := z
  exact ⟨g,a,b,fun i j e => fan_distinct (fun t => (b t i j).mp (e ▸ (m.eqv t).refl _))⟩

end Foundations.LinearSplit
