import HigherCompactRest
import PyramidColors
/-!
# Optimal size of a single recognition formula

One model bounds the negative occurrences, another the positive
occurrences strictly below a positive occurrence. Their lower bounds
are simultaneous for any single formula characterizing universality.
-/
set_option autoImplicit false
namespace Foundations.Higher.Compact
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity
variable {p j k b : Nat} {a : BForm}

def Recognizes (k : Nat) (a : BForm) :=
  ∀ {A : Type} (r : Slice A) (x : A), Memory r →
    (LogCheck.Universal k r x ↔ ∃ v, dst r v a 0 x)

theorem realizes (e : Recognizes k a) : FibExt.Sat a := by
  obtain ⟨v,d⟩ := (e T root Tmem).mp (fun f _ => FoundationsCheck.universal f)
  exact ⟨_,_,v,_,Tmem,d⟩

theorem negative (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1))
    (e : Recognizes (j+p+1) a) : j≤negCount true a := by
  have pos : 0<j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) r
  apply Nat.le_of_not_gt
  intro z
  let s := PyramidStore.U (j-1)
  let o := PyramidStore.base (j-1)
  have m : Memory s := PyramidStore.mem _
  have u : LogCheck.Universal (j+p+1) s o := (e s o m).mpr
    (ThreeSingle.enough m
      (PyramidStore.routes (demand true a) (by rw [ThreeSingle.length];omega))
      (fun _ g => g) (realizes e))
  have d := ((interval_criterion m l r q).mp u).2.2
  obtain ⟨c,w⟩ := PyramidStore.branches (j-1) 0 o
  have k := exits_bound m d 0 c w
  omega

theorem positive (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1))
    (e : Recognizes (j+p+1) a) : j≤2^(LogCheck.deep true a).length := by
  have y := Nat.pow_le_pow_of_le_right (by decide : 0<2) l
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨w,g⟩ := FoundationsCheck.universal a (realizes e)
  obtain ⟨D,c⟩ := LogCheck.few_positive
    (show 2^(LogCheck.deep true a).length≤j-1 by omega) (demand true a) w
  have m := LogCheck.mem (j-1)
  have u := (e _ (LogCheck.origin (j-1)) m).mpr
    ⟨_,(LogCheck.on_left c a 0 root).1 (fun _ z => z) (fun _ z => z) g⟩
  exact LogCheck.fails (by omega : 0<j-1) (((interval_criterion m l r q).mp u).2.1)

theorem shallow (a : BForm) (b : Bool) (l : Encoding.depth a≤1) :
    (LogCheck.deep b a).length=0 ∧ (Encoding.depth a=0 → negCount b a=0) := by
  induction a generalizing b with
  | atom _ => exact ⟨rfl,fun _ => rfl⟩
  | neg a ih => exact ih _ l
  | next a ih => exact ih _ l
  | conj a c ih jh | untilF a c ih jh =>
    simp only [Encoding.depth] at l
    obtain ⟨x,z⟩ := ih b (by omega)
    obtain ⟨y,w⟩ := jh b (by omega)
    simp only [LogCheck.deep,List.length_append,Encoding.depth,negCount,x,y]
    exact ⟨trivial,fun e => by rw [z (by omega),w (by omega)]⟩
  | box a ih =>
    simp only [Encoding.depth] at l
    have x := ih false (by omega)
    have y := x.2 (by omega)
    cases b <;> simp [LogCheck.deep,x.1,ThreeSingle.length,y,Encoding.depth]

theorem lower (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1))
    (e : Recognizes (j+p+1) a) :
    j+p+1+(if j=2^p then 0 else 1)≤(scopes a).length ∧ 2≤Encoding.depth a := by
  have n := negative l r q e
  have x := positive l r q e
  have d := total a true
  have y := LogCheck.saved a true
  simp only [Bool.not_true] at d y
  have h : p≤(LogCheck.deep true a).length := by
    apply Nat.le_of_not_gt
    intro b
    have z := Nat.pow_le_pow_of_le_right (by decide : 0<2) b
    rw [Nat.pow_succ] at z
    omega
  constructor
  · split
    · omega
    have b : p+1≤(LogCheck.deep true a).length := by
      by_cases z : p=(LogCheck.deep true a).length
      · rw [←z] at x;omega
      omega
    omega
  apply Nat.le_of_not_gt
  intro b
  have g := (shallow a true (by omega)).1
  omega

theorem optimal (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) (b : Nat) :
    (∃ a, (scopes a).length≤b ∧ Recognizes (j+p+1) a) ↔
      j+p+1+(if j=2^p then 0 else 1)≤b := by
  constructor
  · rintro ⟨_,c,e⟩
    exact Nat.le_trans (lower l r q e).1 c
  intro u
  exact ⟨test p j,Nat.le_trans (Nat.le_of_eq (test_cost r).1) u,fun _ x m => test_iff m x l r q⟩

theorem in_fragment (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    (∃ a, (scopes a).length≤j+p+1 ∧ Recognizes (j+p+1) a) ↔ j=2^p := by
  rw [optimal l r q]
  split <;> omega

end Foundations.Higher.Compact
