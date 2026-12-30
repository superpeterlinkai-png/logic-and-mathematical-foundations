import Lasso
set_option autoImplicit false
namespace Foundations.Lasso
open Tableau Breakpoint Recall
variable {A Q : Type} {w : Nat}

/-- 顺序读一个字段时的全部游标。data 的低位是当前位，pos 是表内位置。
    读到目标即冻结，后续迭代可以直接省去。 -/
structure Cursor (w : Nat) where
  data : Fin (2^w)
  pos : Fin (w+1)
  found : Bool

namespace Cursor

def start (n : Fin (2^w)) : Cursor w := ⟨n,⟨0,Nat.zero_lt_succ _⟩,false⟩

def shift (s : Cursor w) : Cursor w :=
  ⟨⟨s.data.val/2,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.data.isLt⟩,
    ⟨min w (s.pos.val+1),Nat.lt_succ_of_le (Nat.min_le_left ..)⟩,false⟩

def tick (p : A → Bool → Bool) (s : Cursor w) (x : A) : Cursor w :=
  if s.found then s else
    if p x (s.data.val.testBit 0) then {s with found:=true} else shift s

def scan (p : A → Bool → Bool) (s : Cursor w) (xs : List A) : Cursor w :=
  xs.foldl (tick p) s

theorem frozen (p : A → Bool → Bool) (xs : List A) (s : Cursor w) (h : s.found=true) :
    scan p s xs=s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change scan p (tick p s x) xs=_
    rw [tick,if_pos h];exact ih

def skip (xs : List A) (n : Fin (2^w)) :=
  (scan (fun _ _ => false) (start n) xs).data

theorem skip_eq (xs : List A) (n : Fin (2^w)) : (skip xs n).val=Code.skip xs n.val := by
  suffices ∀ s : Cursor w, s.found=false →
      (scan (fun _ _ => false) s xs).data.val=Code.skip xs s.data.val from this (start n) rfl
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro s h
    change (scan _ (tick _ s x) xs).data.val=_
    simp only [tick,h,Bool.false_eq_true,if_false,Code.skip]
    exact ih (shift s) rfl

def check [DecidableEq A] (a : A) (xs : List A) (n : Fin (2^w)) : Bool :=
  let s := scan (fun x _ => decide (a=x)) (start n) xs
  s.found && s.data.val.testBit 0

theorem check_eq [DecidableEq A] (a : A) (xs : List A) (n : Fin (2^w)) :
    check a xs n=Code.lookup a xs n.val := by
  let p := fun (x : A) (_ : Bool) => decide (a=x)
  suffices ∀ s : Cursor w, s.found=false →
      let r := scan p s xs
      (r.found && r.data.val.testBit 0) = Code.lookup a xs s.data.val from this (start n) rfl
  induction xs with
  | nil => intro s h; simp [scan,h,Code.lookup]
  | cons x xs ih =>
    intro s h
    change ((scan p (tick p s x) xs).found && (scan p (tick p s x) xs).data.val.testBit 0)=_
    rw [tick,if_neg (show ¬s.found=true by rw [h];decide),Code.lookup]
    by_cases e : a=x
    · rw [if_pos (show p x (s.data.val.testBit 0)=true from decide_eq_true e),if_pos e,frozen p xs {s with found:=true} rfl]
      rfl
    · rw [if_neg (show ¬p x (s.data.val.testBit 0)=true from fun g => e (of_decide_eq_true g)),if_neg e]
      exact ih (shift s) rfl

def choose (d : A) (xs : List A) (n : Fin (2^w)) : A :=
  let r := scan (fun _ b => b) (start n) xs
  if r.found then (xs.get? r.pos.val).getD d else d

theorem locate (d : A) (xs : List A) (s : Cursor w) (h : s.found=false)
    (le : s.pos.val + xs.length ≤ w) (g : Nat → A)
    (agree : ∀ i x, xs.get? i=some x → g (s.pos.val+i)=x) :
    let r := scan (fun _ b => b) s xs
    (if r.found then g r.pos.val else d) = Code.first d xs s.data.val := by
  induction xs generalizing s with
  | nil => simp [scan,h,Code.first]
  | cons x xs ih =>
    let p := fun (_ : A) (b : Bool) => b
    change (if (scan p (tick p s x) xs).found then
      g (scan p (tick p s x) xs).pos.val else d)=_
    rw [tick,if_neg (show ¬s.found=true by rw [h];decide),Code.first]
    have eq : p x (s.data.val.testBit 0) = s.data.val.testBit 0 := rfl
    rw [eq]
    split
    · rw [frozen p xs {s with found:=true} rfl]
      exact agree 0 x rfl
    · have u : (shift s).pos.val=s.pos.val+1 := by
        rw [List.length_cons] at le
        exact Nat.min_eq_right (by omega)
      apply ih (shift s) rfl
      · rw [u]
        rw [List.length_cons] at le
        omega
      · intro i y z
        rw [u,show s.pos.val+1+i=s.pos.val+(i+1) by omega]
        exact agree (i+1) y z

theorem choose_eq (d : A) (xs : List A) (n : Fin (2^w)) (h : xs.length ≤ w) :
    choose d xs n = Code.first d xs n.val := by
  apply locate d xs (start n) rfl _ (fun i => (xs.get? i).getD d)
  · intro i x z
    change (xs.get? (0+i)).getD d=x
    rw [Nat.zero_add,z];rfl
  · change 0+xs.length≤w
    omega

/-- 一个端点游标连同已命中位，按两格编号和一位控制记账。 -/
def store (s : Cursor w) : Fin (2^w) × Fin (2^(w+1)) × Bool :=
  (s.data,⟨s.pos.val,Nat.lt_of_lt_of_le s.pos.isLt (Tableau.Bound.two_pow _)⟩,s.found)

theorem store_inj (s t : Cursor w) : store s=store t ↔ s=t := by
  cases s;cases t
  simp only [store,Prod.mk.injEq,Fin.mk.injEq,Cursor.mk.injEq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,Fin.ext b,c⟩,fun ⟨a,b,c⟩ => ⟨a,congrArg Fin.val b,c⟩⟩

theorem frame_fit (w : Nat) : 2*(w+(w+1)+1)+2*(w+1)+6 ≤ frame w := by
  unfold frame;omega

end Cursor

namespace Tests
variable [Enum Q] [DecidableEq Q] [Inhabited Q] (t : Tests Q) (f : BForm)

/-- 以固定宽度的移位和计数操作实现三个字段的读取。 -/
def getState (i : Fin (2^width Q f)) : State (t.schedule f) :=
  let q := (types Q f).vals
  let m := (t.marks f).vals
  let r := Cursor.skip q i
  ⟨fun x => Cursor.check x q i,fun x => Cursor.check x m r,
   Cursor.choose (default,Fin.last _) m (Cursor.skip m r)⟩

theorem getState_eq (i : Fin (2^width Q f)) :
    t.getState f i=Code.decode (t.schedule f) i.val := by
  simp only [getState,Cursor.check_eq,Cursor.choose_eq _ _ _ (t.marks f).fits,
    Cursor.skip_eq,Code.decode]
  rfl

def boundedKernel (B : Nat) : Kernel (width Q f) B :=
  let read := t.getState f
  { start := fun i => (t.initial f B (read i)).widen (by decide)
    edge := fun i j => (t.edge f B (read i) (read j)).widen (by decide)
    first := fun i => (t.green f B (read i)).widen (by decide)
    second := fun i => (t.clear f B (read i)).widen (by decide) }

def boundedRun (B : Nat) := (t.boundedKernel f B).run

theorem boundedRun_eq (B : Nat) : t.boundedRun f B=t.run f B := by
  have e : t.getState f=(fun i : Fin (2^width Q f) => Code.decode (t.schedule f) i.val) :=
    funext (t.getState_eq f)
  unfold boundedRun run boundedKernel kernel
  rw [e]

end Tests
end Foundations.Lasso
