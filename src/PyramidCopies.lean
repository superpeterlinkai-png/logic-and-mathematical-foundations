import PyramidPulse
set_option autoImplicit false

/-!
# Realizing the pulse test

Take exactly n+1 copies of each history in a model of the exit test.
The new letter records the time of a pulse on each copy. The old
formula cannot distinguish the copies since it omits this letter.
-/
namespace Foundations.Pyramid
open Recall Recall.BForm Blocks FoundationsCheck
open Higher (may)
open ThreeProbe (Bound)
variable {H : Type} {s : Slice H} {v : Val H} {h x : H}
  {D n k b a : Nat} {E : BForm}

def copies (s : Slice H) (n : Nat) := Sample.pull s (@Prod.fst H (Fin (n+1)))

def mark (v : Val H) (a n : Nat) : Val (H × Fin (n+1)) :=
  fun j t x => if j=a then t=x.2.val else v j t x.1

theorem copy_memory (m : Memory s) (n : Nat) : Memory (copies s n) :=
  Sample.memory m Prod.fst

theorem copy_branches (z : Branches D s) (n : Nat) : Branches D (copies s n) := by
  intro t x
  obtain ⟨f,q⟩ := z t x.1
  exact ⟨fun y => f y.1,fun y w => q y.1 w.1⟩

theorem copy_bound (sep : ∀ x y, (∀ t, s t x y) → x=y) (l : n+1≤k)
    (x : H × Fin (n+1)) (t : Nat) : Bound (copies s n) x t k :=
  ⟨fun y => ⟨y.2.val,Nat.lt_of_lt_of_le y.2.isLt l⟩,fun y z _ _ e g =>
    Prod.ext (sep y.1 z.1 e) (Fin.ext (congrArg (@Fin.val k) g))⟩

theorem copy_truth (s : Slice H) (v : Val H) (E : BForm) (size : BitSyntax.extent E≤a)
    (t : Nat) (x : H × Fin (n+1)) :
    dst (copies s n) (mark v a n) E t x ↔ dst s v E t x.1 := by
  induction E generalizing t x with
  | atom i =>
    have l : i+1≤a := size
    simp only [dst,mark,if_neg (show i≠a by omega)]
  | neg _ ih => exact not_congr (ih size t x)
  | next _ ih => exact ih size (t+1) x
  | box _ ih =>
    exact ⟨fun z y e => (ih size t (y,x.2)).mp (z _ e),
      fun z y e => (ih size t y).mpr (z y.1 e)⟩
  | conj f g ih jh | untilF f g ih jh =>
    have q := Nat.max_le.mp (show max (BitSyntax.extent f) (BitSyntax.extent g)≤a from size)
    simp only [dst,ih q.1,jh q.2]

theorem alarm_model (m : Memory s) (l : b<a) (size : BitSyntax.extent E≤a)
    (run : ∀ t, dst s v E t h) (e : s n h x) (cut : v b (n+1) x)
    (early : ∀ t, t≤n → ¬v b t x) :
    dst (copies s n) (mark v a n) (alarm E b a n) 0 (x,0) := by
  have w : mark v a n b (n+1) (x,0) := by simp [mark,Nat.ne_of_lt l,cut]
  refine ⟨(clock_iff ..).mpr ?_,n+1,Nat.zero_le _,w,?_⟩
  · simp only [Nat.zero_add]
    refine ⟨w,fun i d => ?_⟩
    simpa only [mark,if_neg (Nat.ne_of_lt l)] using early i (Nat.le_of_lt_succ d)
  intro i _ d
  let y : H × Fin (n+1) := (h,⟨i,d⟩)
  refine (may ..).mpr ⟨y,(m.eqv _).symm (past m i n _ _ (Nat.le_of_lt_succ d) e),
    ?_,(glob ..).mpr ?_,(copy_truth _ _ E size i y).mpr (run i)⟩
  · show mark v a n a i y
    simp [mark,y]
  intro t u
  show ¬mark v a n a t y
  simp [mark,y,Nat.ne_of_gt u]

end Foundations.Pyramid
