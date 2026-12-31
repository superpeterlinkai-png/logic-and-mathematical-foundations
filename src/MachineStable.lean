import MachineSweep
set_option autoImplicit false

namespace Foundations.Machine.Sweep
open Tableau SearchCost
variable {A J I : Type} {F : Nat} (u : Data I) (key : A → Word)

def rounds (p : Cmd (Reg I)) := Cmd.seq seed (cycle p)

def charge (L F : Nat) := 17*L + F + 10

def updateList (xs : List A) (f : List A → A → Meter.Bit) (v : List A) :=
  Meter.keep (f v) xs

def trajectory (xs : List A) (f : List A → A → Meter.Bit) (v : Meter.Run (List A)) :=
  Meter.repeatN v (updateList xs f)

def stages (xs : List A) (f : List A → A → Meter.Bit) := trajectory xs f (xs,1)

theorem trajectory_next (xs : List A) (f : List A → A → Meter.Bit)
    (v : Meter.Run (List A)) (j : Nat) :
    trajectory xs f v (j+1) =
      ((updateList xs f (trajectory xs f v j).1).1,
        (trajectory xs f v j).2 + (updateList xs f (trajectory xs f v j).1).2 + 1) := rfl

theorem trajectory_length (xs : List A) (f : List A → A → Meter.Bit)
    (v : Meter.Run (List A)) (h : (pack key v.1).length ≤ (pack key xs).length) (j : Nat) :
    (pack key (trajectory xs f v j).1).length ≤ (pack key xs).length := by
  cases j with
  | zero => exact h
  | succ j => exact packed_keep (f := f (trajectory xs f v j).1) key xs

theorem stage_length (xs : List A) (f : List A → A → Meter.Bit) (j : Nat) :
    (pack key (stages xs f j).1).length ≤ (pack key xs).length :=
  trajectory_length key xs f (xs,1) (Nat.le_refl _) j

theorem timed (xs : List A) (v : List A) (n : Nat) :
    Exec tick (loaded u key xs v (n+1)) (loaded u key xs v n) 1 := by
  apply Fetch.act_eq;intro i;cases i <;> rfl

variable {p : Cmd (Reg I)} {xs : List A} {f : List A → A → Meter.Bit}

/-- This condition only concerns the item test. The caller supplies no
    termination or correctness information about the outer fixed-point loop. -/
def Implements (p : Cmd (Reg I)) (xs : List A) (f : List A → A → Meter.Bit) (F : Nat) :=
  ∀ v, (pack key v).length ≤ (pack key xs).length →
    Tests u key p (pack key v) (f v) F

theorem segment (hp : Implements u key p xs f F) (v : Meter.Run (List A))
    (small : (pack key v.1).length ≤ (pack key xs).length) (n j : Nat) :
    ∃ t, Exec (cycle p) (loaded u key xs (trajectory xs f v j).1 n)
      (loaded u key xs (trajectory xs f v (j+n)).1 0) t ∧
      t + charge (pack key xs).length F * (trajectory xs f v j).2 ≤
        charge (pack key xs).length F * (trajectory xs f v (j+n)).2 + 1 := by
  induction n generalizing j with
  | zero => exact ⟨1,.done rfl,by rw [Nat.add_comm 1];exact Nat.le_refl _⟩
  | succ n ih =>
    have size := trajectory_length key xs f v small j
    obtain ⟨m,h,b⟩ := sieve_run u (marks n) _ key (hp _ size) xs
    obtain ⟨t,e,z⟩ := ih (j+1)
    rw [show j+n.succ=j+1+n by omega]
    refine ⟨_,.more rfl (.seq (timed u key xs _ n) h) e,?_⟩
    rw [trajectory_next xs f v j] at z
    let k := charge (pack key xs).length F
    let a := (Meter.keep (f (trajectory xs f v j).1) xs).2
    have h₁ : F*a ≤ k*a := Nat.mul_le_mul_right a
      (Nat.le_trans (Nat.le_add_left F (17*(pack key xs).length)) (Nat.le_add_right _ 10))
    simp only [updateList,Nat.mul_add,Nat.mul_one] at z
    dsimp only [k,a] at h₁
    have h₂ : 17*(pack key xs).length + 10 ≤ charge (pack key xs).length F := by
      unfold charge;omega
    omega

theorem run_rounds (hp : Implements u key p xs f F) :
    Within (rounds p) (loaded u key xs [] 0)
      (loaded u key xs (stages xs f xs.length).1 0)
      (charge (pack key xs).length F * (stages xs f xs.length).2) := by
  obtain ⟨m,h,b⟩ := seeded u key xs
  obtain ⟨t,e,z⟩ := segment u key hp (xs,1) (Nat.le_refl _) xs.length 0
  rw [Nat.zero_add] at e z
  rw [show (trajectory xs f (xs,1) 0).2 = 1 from rfl,Nat.mul_one] at z
  have v : 6*(pack key xs).length + 5 ≤ charge (pack key xs).length F := by
    unfold charge;omega
  unfold stages
  exact ⟨_,.seq h e,by omega⟩

def retain (g : Graph A J) (v : List A) (x : A) :=
  Meter.allB (fun y => Meter.either (Meter.inv (g.same x y))
    (Meter.both (g.mem v y) (g.works v y))) g.xs

theorem stages_eq (g : Graph A J) (n : Nat) :
    stages g.xs (retain g) n = g.survivors n := rfl

variable [Enum I] [DecidableEq I]

theorem survivors (g : Graph A J) (hp : Implements u key p g.xs (retain g) F) :
    let k := charge (pack key g.xs).length F * (g.survivors g.xs.length).2
    iter (rounds p).machine.step (2*k)
      (Stacks.lift ((rounds p).entry,loaded u key g.xs [] 0)) =
      Stacks.lift ((rounds p).exit,loaded u key g.xs (g.survivors g.xs.length).1 0) :=
  (rounds p).bounded (run_rounds u key hp)

theorem packed_size {n : Nat} (xs : List A) (h : ∀ x, (key x).length ≤ n) :
    (pack key xs).length ≤ xs.length * (2*n+1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [pack,List.length_append,Fetch.width,List.length_cons,Nat.succ_mul xs.length]
    have b := h x;omega

theorem budget (g : Graph A J) {N j : Nat} (b : g.Budget N)
    (e : charge (pack key g.xs).length F ≤ N^j) :
    2*(charge (pack key g.xs).length F * (g.survivors g.xs.length).2) ≤ N^(j+58+1) := by
  apply LocalCost.feed b.large
  rw [Nat.pow_add]
  exact Nat.mul_le_mul e (Graph.survivors_bound b).2

end Foundations.Machine.Sweep
