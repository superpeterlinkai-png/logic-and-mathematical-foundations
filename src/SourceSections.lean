import SourceIndices
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.SourceMasks
open Agency Tableau Front Retain Sweep
open SourceCols (number numbered)
open Query (At)
attribute [local instance] columnEnum
variable {I : Type} {m : Nat} {f : Formula (Fin (m+1))} {d : Data I} {k j z : I}

/-- 动作判断只看最外一层 stit，理想性掩码在所有子式列均为零。 -/
def selected (action : Bool) (i : Fin (m+1)) (x : Col f) : Bool :=
  if action then decide (top x.val=some (.stit i)) else false

def responsible (action right : Bool) (i : Fin (m+1)) : Bool :=
  let a := holders (0 : Fin (m+1))
  if action then (if right then decide (i=a.r) else decide (i=a.l)) else false

theorem grand_list (f : Formula (Fin (m+1))) (b : Bool) :
    concat (fun x : Col f => if decide (top x.val=some .grand) then [b] else [])
      Enum.vals = Keys.vector (fun _ : Grand f => b) := by
  have e (xs : List (Col f)) :
      concat (fun x : Col f => if decide (top x.val=some .grand) then [b] else []) xs =
        (Enum.select (fun x : Col f => top x.val=some .grand) xs).map (fun _ => b) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [concat,Enum.select,ih]
      by_cases h : top x.val=some .grand <;> simp [h]
  exact e _

variable [DecidableEq I]

def formulaBits (action : Bool) (k z : I) : Retain.Test I :=
  if action then Front.bind (tagger false z)
    (flat (some k) (modalTest (some (some k)) none (some none)).prog)
  else flat k (literal _ [false])

theorem formula_run (action : Bool) {i : Fin (m+1)}
    (u : d k=Retain.columns f) (e : d z=number i) :
    Out (scale f) 7 (formulaBits action k z) d (Keys.vector (selected (f:=f) action i)) := by
  let w := Masks.tag (mode false i)
  have h := scaled f
  have l := col_range u
  have a := u.trans (columns_eq f)
  rw [Keys.vector,← singleton]
  cases action with
  | false =>
    apply Out.raise (r:=3) _ h (by decide)
    exact repeated k _ _ _ _ h a l.fits (fun x => bit _ false h)
  | true =>
    have z₀ : At (scale f) (add d w) none w := ⟨rfl,tag_fits f false i⟩
    have q : Out (scale f) 6
        (flat (some k) (modalTest (some (some k)) none (some none)).prog)
        (add d w) (concat (fun x : Col f => [selected true i x]) Enum.vals) := by
      apply repeated (r:=4) (d:=add d w) (key:=colKey) (some k) _ _ _ h a l.fits
      intro x
      have v := (l.up w).bind x
      exact (modal_result (a:=.stit i) (k:=some (some k))
        (d:=add (add d w) (colKey x)) u v (z₀.up _)).fast
    rw [formulaBits,if_pos rfl]
    exact Out.store (r:=2) (s:=6) (liftTag f d false z i e) q h

def position (j z : I) : Retain.Test I :=
  flat j (sameTest none (some z)).prog

theorem position_run (f : Formula (Fin (m+1))) {i : Fin (m+1)}
    (u : d j=numbered (m+1)) (e : d z=number i) :
    Out (scale f) 4 (position j z) d (Keys.vector (fun x => decide (x=i))) := by
  have h := scaled f
  have l := num_range f u
  have b : At (scale f) d z (number i) := ⟨e,number_fits f i⟩
  rw [Keys.vector,← singleton]
  apply repeated (r:=2) (key:=number) _ _ _ _ h u l.fits
  intro x
  exact (same_result (l.bind x) (b.up _)).fast

def holder (action right : Bool) (j z : I) : Retain.Test I :=
  if action then (if right then (lastTest j z).prog else zeroTest z)
  else literal I [false]

theorem holder_run (f : Formula (Fin (m+1))) (action right : Bool) {i : Fin (m+1)}
    (u : d j=numbered (m+1)) (e : d z=number i) :
    Out (scale f) 5 (holder action right j z) d [responsible action right i] := by
  have h : At (scale f) d z (number i) := ⟨e,number_fits f i⟩
  cases action with
  | false => exact (bit _ false (scaled f)).raise (scaled f) (by decide : 1≤5)
  | true =>
    cases right with
    | false => exact zero_result h
    | true => exact (last_result u h).fast

def grandBits (action right : Bool) (k j z : I) : Retain.Test I :=
  flat k (choose (Front.grand none) (holder action right (some j) (some z)) (literal _ []))

theorem grand_run (action right : Bool) {i : Fin (m+1)}
    (a : d k=Retain.columns f) (u : d j=numbered (m+1)) (e : d z=number i) :
    Out (scale f) 8 (grandBits action right k j z) d
      (Keys.vector (fun _ : Grand f => responsible action right i)) := by
  have h := scaled f
  have l := col_range a
  rw [← grand_list]
  apply repeated (r:=6) (key:=colKey) _ _ _ _ h (a.trans (columns_eq f)) l.fits
  intro x
  let w := add d (colKey x)
  have p : Fast (scale f) 5 (Front.grand none) w (decide (top x.val=some .grand)) := by
    have b : (w none).length ≤ scale f := (l.bind x).2
    have c := high h 1
    rw [Nat.pow_one,show 1+1=2 by decide] at c
    exact Eval.more (Front.grand_run w none _ rfl)
      (Nat.le_trans (by omega) (promote h (by decide : 2≤5)))
  exact branch p (holder_run f action right (j:=some j) (z:=some z) u e)
    ((empty _ h).raise h (by decide : 1≤5)) h

end Foundations.Machine.SourceMasks
