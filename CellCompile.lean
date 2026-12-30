import CellTrace
import RetainOutput

set_option autoImplicit false

namespace Foundations.Machine.Single
open Tableau Alternation
variable {I Q : Type} [Enum I] [DecidableEq I] [Enum Q]
variable (P : Stacks I Q) (q₀ : Q) (src out : I)
local notation "M" => compile P q₀ src out

theorem return_space (q : Q) (d : Data I) (r : Changes I) (j N : Nat) (le : j ≤ N) :
    Along (M).step (fun c => c.head ≤ N) (inward q d r j) (j+1) := by
  induction j with
  | zero =>
    rw [along_succ,along_zero,final_step]
    exact ⟨le,le⟩
  | succ j ih =>
    rw [along_succ,inward_step]
    exact ⟨le,ih (by omega)⟩

/-- At column j the right sweep can advance at most n more columns.
    It still inspects the first empty column, at index N when j+n=N. -/
theorem round_space (q : Q) (d : Data I) (r : Changes I) (j n N : Nat)
    (bound : Fits d (j+n)) (le : j+n ≤ N) :
    ∃ t ≤ 2*n+j+1, iter (M).step t (forwardStep q d r j) = encode q (update r d) ∧
      Along (M).step (fun c => c.head ≤ N) (forwardStep q d r j) t := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at bound
    rw [forward_eq,if_pos ((empty_iff ..).mpr bound)]
    exact ⟨_,by omega,return_run P q₀ src out q d r j,return_space P q₀ src out q d r j N le⟩
  | succ n ih =>
    rw [forward_eq]
    by_cases e : col d j = noneAt
    · rw [if_pos e]
      exact ⟨_,by omega,return_run P q₀ src out q d r j,
        return_space P q₀ src out q d r j N (by omega)⟩
    · rw [if_neg e]
      obtain ⟨t,a,h,g⟩ := ih (j+1) (bound.larger (by omega)) (by omega)
      refine ⟨t+1,by omega,?_⟩
      rw [iter,along_succ,right_step P q₀ src out q d r (j+1) (Nat.succ_pos _)]
      exact ⟨h,show j+1 ≤ N by omega,g⟩

theorem one_space (x : Q × Data I) (N : Nat) (bound : Fits x.2 N) :
    ∃ t ≤ 2*N+2, iter (M).step t (snapshot x) = snapshot (P.step x) ∧
      Along (M).step (fun c => c.head ≤ N) (snapshot x) t := by
  obtain ⟨q,d⟩ := x
  cases e : P.halt q with
  | true =>
    have w : P.step (q,d) = (q,d) := by simp [Stacks.step,e]
    rw [w]
    exact ⟨0,Nat.zero_le _,rfl,along_zero.mpr (Nat.zero_le _)⟩
  | false =>
    let z := P.delta q (col d 0)
    have fits : Fits d (0+N) := by rw [Nat.zero_add]; exact bound
    obtain ⟨t,a,h,g⟩ := round_space P q₀ src out z.1 d z.2 0 N N fits (by omega)
    refine ⟨t+1,by omega,?_⟩
    change iter (M).step (t+1) (encode q d) = _ ∧
      Along (M).step (fun c => c.head ≤ N) (encode q d) (t+1)
    rw [iter,along_succ,initial_step P q₀ src out q d e,h]
    refine ⟨?_,Nat.zero_le _,g⟩
    simp [Stacks.step,e,z,first_col,snapshot]

/-- No time bound is required to infer the tape bound from a finite trace.
    The head estimate is independent of the number of stack steps k. -/
theorem steps_space (x : Q × Data I) (k N : Nat)
    (bound : ∀ j, j ≤ k → Fits (iter P.step j x).2 N) :
    ∃ t ≤ (2*N+2)*k, iter (M).step t (snapshot x) = snapshot (iter P.step k x) ∧
      Along (M).step (fun c => c.head ≤ N) (snapshot x) t := by
  induction k generalizing x with
  | zero => exact ⟨0,Nat.zero_le _,rfl,along_zero.mpr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨t,a,h,g⟩ := one_space P q₀ src out x N (bound 0 (Nat.zero_le _))
    obtain ⟨s,b,w,v⟩ := ih (P.step x) (fun j l => bound (j+1) (Nat.succ_le_succ l))
    refine ⟨t+s,?_,?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [iter_add,along_add,h,w]
      exact ⟨rfl,g,v⟩

theorem halt_head (q : Q) (d : Data I) (h : P.halt q = true) :
    ((M).step (encode q d)).head = 0 := by
  change shift 0 (if P.halt q then
      ((q,Phase.done,fun _ => Op.keep,col d 0),(false,col d 0),Direction.stay)
      else let z := P.delta q (col d 0)
           send z.1 z.2 (fun i => pending (z.2 i)) true (col d 0)).2.2 = 0
  rw [if_pos h]
  rfl

/-- The final read is made at the origin. The first answer is certified
    on the frozen machine, and the position bound holds at all times on
    the original machine, including any post-answer return steps. -/
theorem simulation_space (x : Word) (k N : Nat) (q : Q) (d : Data I) (b : Bool)
    (run : iter P.step k (q₀,input src x) = (q,d))
    (bound : ∀ j, j ≤ k → Fits (iter P.step j (q₀,input src x)).2 N)
    (h : P.halt q = true) (a : (d out).head? = some b) :
    (∀ i, ((M).run x i).head ≤ N) ∧
      ∃ t ≤ (2*N+2)*k+1, First (M) x t b ∧ (freeze (M) x t).head = 0 := by
  obtain ⟨s,l,w,g⟩ := steps_space P q₀ src out (q₀,input src x) k N bound
  rw [run] at w
  have end_run : (M).run x s = encode q d := by rw [run_eq]; exact w
  have final : (M).answer ((M).run x (s+1)).state = some b := by
    rw [Program.run,end_run]
    exact halt P q₀ src out q d b h a
  have origin : ((M).run x (s+1)).head = 0 := by
    rw [Program.run,end_run]
    exact halt_head P q₀ src out q d h
  have first : First (M) x (s+1) b := first_at _ (by rw [end_run];rfl) final
  constructor
  · intro i
    by_cases e : i ≤ s
    · rw [run_eq]
      exact g i e
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ i by omega)
      rw [((M).returning x (s+1) j b final).2,origin]
      omega
  · refine ⟨_,Nat.succ_le_succ l,first,?_⟩
    rw [before_answer _ first.2 (Nat.le_refl _),origin]

theorem program_space (p : Cmd I) {x : Word} {d : Data I} {N : Nat} {b : Bool}
    (run : Space p (input src x) d N) (a : (d out).head? = some b) :
    let T := compile p.stack p.entry src out
    (∀ i, (T.run x i).head ≤ N) ∧ ∃ t, First T x t b ∧ (freeze T x t).head = 0 := by
  obtain ⟨k,h,w⟩ := run.stack_run
  obtain ⟨u,t,_,v⟩ := simulation_space p.stack p.entry src out x k N p.exit d b h w rfl a
  exact ⟨u,t,v⟩

end Foundations.Machine.Single
