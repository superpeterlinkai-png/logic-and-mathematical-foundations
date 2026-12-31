import BreakpointSearch
set_option autoImplicit false
namespace Foundations.Breakpoint
variable {n w : Nat}

/-- The second component measures peak simultaneous storage, not the sum
    of all work over a scan. The tail call recycles the cursor. -/
abbrev Peak := Bool × Nat

def probe (p : Fin n → Peak) : Nat → Nat → Peak
  | 0,a => (false,a)
  | k+1,a =>
    if h : k<n then
      let s := p ⟨k,h⟩
      if s.1 then (true,max a s.2) else probe p k (max a s.2)
    else (false,a)

theorem probe_eq (p : Fin n → Peak) (k a : Nat) :
    (probe p k a).1 = below (fun i => (p i).1) k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [probe,below]
    split
    · dsimp only
      split
      · rfl
      · exact ih _
    · rfl

theorem probe_bound (p : Fin n → Peak) {b : Nat} (h : ∀ i, (p i).2 ≤ b)
    (k a : Nat) (u : a≤b) : (probe p k a).2 ≤ b := by
  induction k generalizing a with
  | zero => exact u
  | succ k ih =>
    rw [probe]
    split
    · dsimp only
      split
      · exact Nat.max_le.mpr ⟨u,h _⟩
      · exact ih _ (Nat.max_le.mpr ⟨u,h _⟩)
    · exact u

def testAll (p : Fin n → Peak) := probe p n 0

theorem test_eq (p : Fin n → Peak) :
    (testAll p).1=scan (fun i => (p i).1) := probe_eq _ _ _

theorem test_bound {p : Fin n → Peak} {b : Nat} (h : ∀ i, (p i).2 ≤ b) :
    (testAll p).2 ≤ b := probe_bound _ h _ _ (Nat.zero_le _)

/-- A frame allows six counters of width w+1 and eight control bits.
    B is a separate allowance for the local graph tests. -/
def frame (w : Nat) := 6*(w+1)+8
def hold (w : Nat) (p : Peak) : Peak := (p.1,p.2+frame w)

namespace Search
variable (D : Search (Fin (2^w))) [DecidableRel D.edge] (B : Nat)

def measured : Nat → Fin (2^w) → Fin (2^w) → Peak
  | 0,x,y => hold w (decide (x=y ∨ D.edge x y),B)
  | j+1,x,y => hold w (testAll (fun z =>
    let a := measured j x z
    if a.1 then
      let b := measured j z y
      (b.1,max a.2 b.2)
    else (false,a.2)))

theorem measured_eq (j : Nat) (x y : Fin (2^w)) :
    (D.measured B j x y).1=D.reach j x y := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih =>
    simp only [measured,hold,test_eq,reach,ih]
    apply congrArg scan
    funext z
    split <;> simp only [ih]

theorem measured_bound (j : Nat) (x y : Fin (2^w)) :
    (D.measured B j x y).2 ≤ B+(j+1)*frame w := by
  induction j generalizing x y with
  | zero => simp [measured,hold]
  | succ j ih =>
    rw [measured,Nat.succ_mul (j+1),← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply test_bound
    intro z
    dsimp only
    split
    · exact Nat.max_le.mpr ⟨ih _ _,ih _ _⟩
    · exact ih _ _

variable [DecidablePred D.start] [DecidablePred D.first] [DecidablePred D.second]

def peakCheck : Peak :=
  hold w (testAll (fun s => testAll (fun a => testAll (fun b => testAll (fun c =>
    let u := D.measured B w s a
    let v := D.measured B w a b
    let z := D.measured B w c a
    (decide (D.start s) && (decide (D.first a) && (decide (D.second b) &&
      (u.1 && (v.1 && (decide (D.edge b c) && z.1))))),
      max B (max u.2 (max v.2 z.2))))))))

theorem peak_ok :
    ((D.peakCheck B).1=true ↔ D.Accept) ∧
    (D.peakCheck B).2 ≤ B+(w+2)*frame w := by
  constructor
  · simp only [peakCheck,hold,test_eq,measured_eq]
    exact D.correct
  · rw [peakCheck,Nat.succ_mul (w+1),← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply test_bound
    intro s
    apply test_bound
    intro a
    apply test_bound
    intro b
    apply test_bound
    intro c
    exact Nat.max_le.mpr ⟨Nat.le_add_right _ _,Nat.max_le.mpr
      ⟨D.measured_bound B w s a,Nat.max_le.mpr
        ⟨D.measured_bound B w a b,D.measured_bound B w c a⟩⟩⟩

end Search
end Foundations.Breakpoint
