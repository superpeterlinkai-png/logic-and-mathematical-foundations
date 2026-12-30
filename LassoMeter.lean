import LassoTests
set_option autoImplicit false
namespace Foundations.Lasso
open Tableau Breakpoint

/-- 局部扫描只保存一个游标。枚举的上界也必须落在本次搜索的宽度内。 -/
structure Pool (A : Type) (w : Nat) where
  vals : List A
  complete : ∀ x, x ∈ vals
  fits : vals.length ≤ w

/-- B 是一次外部测试的空间。d 是同时保留的局部工作帧数。 -/
structure Gate (B w d : Nat) where
  trace : Peak
  bound : trace.2 ≤ B + d*frame w

namespace Gate
variable {A : Type} {B w d a b : Nat}

def out (x : Gate B w d) := x.trace.1

def leaf (B w d : Nat) (v : Bool) : Gate B w d :=
  ⟨(v,B+d*frame w),Nat.le_refl _⟩

theorem leaf_eq (v : Bool) : (leaf B w d v).out=v := rfl

def widen (x : Gate B w a) (h : a ≤ b) : Gate B w b :=
  ⟨x.trace,Nat.le_trans x.bound (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) B)⟩

theorem widen_eq (x : Gate B w a) (h : a ≤ b) : (x.widen h).out=x.out := rfl

def neg (x : Gate B w a) : Gate B w a :=
  ⟨(!x.out,x.trace.2),x.bound⟩

theorem neg_iff (x : Gate B w d) : x.neg.out=true ↔ ¬x.out=true := by
  change (!x.out)=true ↔ _
  rw [Bool.not_eq_true',Bool.not_eq_true]

/-- 第二项按需求值，前一项的空间可回收。 -/
def both (x : Gate B w a) (y : Unit → Gate B w b) : Gate B w (max a b+1) :=
  let z : Peak := if x.out then (y ()).trace else (false,0)
  ⟨hold w (z.1,max x.trace.2 z.2),by
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply Nat.max_le.mpr
    refine ⟨(x.widen (Nat.le_max_left a b)).bound,?_⟩
    dsimp only [z]
    split
    · exact ((y ()).widen (Nat.le_max_right a b)).bound
    · exact Nat.zero_le _⟩

theorem both_iff (x : Gate B w a) (y : Unit → Gate B w b) :
    (both x y).out=true ↔ x.out=true ∧ (y ()).out=true := by
  change (if x.out then (y ()).trace else (false,0)).1=true ↔ _
  cases x.out <;> simp [out]

def either (x : Gate B w a) (y : Unit → Gate B w b) : Gate B w (max a b+1) :=
  (both x.neg (fun _ => (y ()).neg)).neg

theorem either_iff (x : Gate B w a) (y : Unit → Gate B w b) :
    (either x y).out=true ↔ x.out=true ∨ (y ()).out=true := by
  rw [either,neg_iff,both_iff,neg_iff,neg_iff]
  cases x.out <;> cases (y ()).out <;> decide

def implies (x : Gate B w a) (y : Unit → Gate B w b) : Gate B w (max a b+1) :=
  (both x (fun _ => (y ()).neg)).neg

theorem implies_iff (x : Gate B w a) (y : Unit → Gate B w b) :
    (implies x y).out=true ↔ (x.out=true → (y ()).out=true) := by
  rw [implies,neg_iff,both_iff,neg_iff]
  cases x.out <;> cases (y ()).out <;> decide

/-- 复用 Breakpoint.probe 的尾递归扫描和最大值计量。 -/
def someAt (s : Pool A w) (p : A → Gate B w d) : Gate B w (d+1) :=
  ⟨hold w (testAll (fun i => (p (s.vals.get i)).trace)),by
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add_right (test_bound (fun i => (p (s.vals.get i)).bound)) _⟩

theorem someAt_iff (s : Pool A w) (p : A → Gate B w d) :
    (someAt s p).out=true ↔ ∃ i, (p i).out=true := by
  simp only [someAt,out,hold,test_eq,scan_iff]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨s.vals.get i,h⟩
  · rintro ⟨x,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (s.complete x)
    exact ⟨i,h⟩

def allAt (s : Pool A w) (p : A → Gate B w d) : Gate B w (d+1) :=
  (someAt s (fun i => (p i).neg)).neg

theorem allAt_iff (s : Pool A w) (p : A → Gate B w d) :
    (allAt s p).out=true ↔ ∀ i, (p i).out=true := by
  simp only [allAt,neg_iff,someAt_iff,not_exists,Classical.not_not]

end Gate
end Foundations.Lasso
