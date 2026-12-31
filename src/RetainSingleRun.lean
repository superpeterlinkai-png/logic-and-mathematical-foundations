import RetainSingleSweep
set_option autoImplicit false
namespace Foundations.Machine.Single
open Tableau Alternation
variable {I Q : Type} [Enum I] [DecidableEq I] [Enum Q]
variable (P : Stacks I Q) (q₀ : Q) (src out : I)
local notation "M" => compile P q₀ src out

theorem return_run (q : Q) (d : Data I) (r : Changes I) (j : Nat) :
    iter (M).step (j+1) (inward q d r j) = encode q (update r d) := by
  induction j with
  | zero => rw [iter,final_step];rfl
  | succ j ih => rw [iter,inward_step];exact ih

theorem round_trip (q : Q) (d : Data I) (r : Changes I) (j n : Nat) (bound : Fits d (j+n)) :
    ∃ t ≤ 2*n+j+1, iter (M).step t (forwardStep q d r j) = encode q (update r d) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at bound
    rw [forward_eq,if_pos ((empty_iff ..).mpr bound)]
    exact ⟨_,by omega,return_run P q₀ src out q d r j⟩
  | succ n ih =>
    rw [forward_eq]
    by_cases e : col d j = noneAt
    · rw [if_pos e];exact ⟨_,by omega,return_run P q₀ src out q d r j⟩
    · rw [if_neg e]
      have fits : Fits d (j+1+n) := bound.larger (by omega)
      obtain ⟨t,h,g⟩ := ih (j+1) fits
      refine ⟨t+1,by omega,?_⟩
      rw [iter,right_step P q₀ src out q d r (j+1) (Nat.succ_pos _)]
      exact g

def snapshot (x : Q × Data I) := encode x.1 x.2

theorem one_step (x : Q × Data I) (n : Nat) (bound : Fits x.2 n) :
    ∃ t ≤ 2*n+2, iter (M).step t (snapshot x) = snapshot (P.step x) := by
  obtain ⟨q,d⟩ := x
  cases e : P.halt q with
  | true =>
    have w : P.step (q,d) = (q,d) := by simp [Stacks.step,e]
    rw [w];exact ⟨0,Nat.zero_le _,rfl⟩
  | false =>
    let z := P.delta q (col d 0)
    have fits : Fits d (0+n) := by rw [Nat.zero_add];exact bound
    obtain ⟨t,h,g⟩ := round_trip P q₀ src out z.1 d z.2 0 n fits
    refine ⟨t+1,by omega,?_⟩
    change iter (M).step (t+1) (encode q d) = _
    rw [iter,initial_step P q₀ src out q d e,g]
    simp [Stacks.step,e,z,first_col,snapshot]

theorem grows (x : Q × Data I) (n : Nat) (bound : Fits x.2 n) :
    Fits (P.step x).2 (n+1) := by
  unfold Stacks.step
  split
  · exact bound.larger (Nat.le_succ _)
  · exact bound.edited _

theorem steps (x : Q × Data I) (n k : Nat) (bound : Fits x.2 n) :
    ∃ t ≤ (2*(n+k)+2)*k, iter (M).step t (snapshot x) = snapshot (iter P.step k x) := by
  induction k generalizing n x with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ k ih =>
    obtain ⟨t,a,h⟩ := one_step P q₀ src out x n bound
    obtain ⟨s,b,g⟩ := ih (P.step x) (n+1) (grows P x n bound)
    refine ⟨t+s,?_,?_⟩
    · rw [Nat.mul_succ,show n+k.succ=n+1+k by omega];omega
    · rw [iter_add,h,g,iter]

def input (src : I) (xs : Word) : Data I := fun i => if i=src then xs else []

theorem initial (xs : Word) : (M).initial xs = encode q₀ (input src xs) := by
  have h : (fun j => ((xs.get? j).map (M).letter).getD (M).blank) =
      (fun j => (false,col (input src xs) j)) := by
    funext j
    have eq : col (input src xs) j = fun i => if i=src then xs.get? j else none := by
      funext i;by_cases e : i=src <;> simp [input,col,e]
    rw [eq]
    cases xs.get? j with
    | none =>
      have a : (fun i => if i=src then (none : Option Bool) else none) = noneAt := by
        funext i;simp [noneAt]
      rw [a];rfl
    | some => rfl
  rw [Program.initial,h];rfl

theorem halt (q : Q) (d : Data I) (b : Bool) (h : P.halt q = true)
    (a : (d out).head? = some b) :
    (M).answer ((M).step (encode q d)).state = some b := by
  change (M).answer
    (if P.halt q then ((q,Phase.done,fun _ => Op.keep,col d 0),(false,col d 0),Direction.stay)
      else let z := P.delta q (col d 0)
           send z.1 z.2 (fun i => pending (z.2 i)) true (col d 0)).1 = some b
  rw [if_pos h]
  change some ((col d 0 out).getD false) = _
  rw [first_col,view,a];rfl

theorem run_eq (xs : Word) (k : Nat) :
    (M).run xs k = iter (M).step k (encode q₀ (input src xs)) := by
  induction k with
  | zero => exact initial P q₀ src out xs
  | succ k ih => rw [Program.run,ih,iter_add];rfl

theorem simulation (xs : Word) (k : Nat) (q : Q) (d : Data I) (b : Bool)
    (run : iter P.step k (q₀,input src xs) = (q,d))
    (h : P.halt q = true) (a : (d out).head? = some b) :
    ∃ t ≤ (2*(xs.length+k)+2)*k+1, (M).answer ((M).run xs t).state = some b := by
  have e : Fits (input src xs) xs.length := by
    intro i;unfold input;split <;> simp
  obtain ⟨t,z,c⟩ := steps P q₀ src out (q₀,input src xs) xs.length k e
  rw [run] at c
  refine ⟨t+1,Nat.succ_le_succ z,?_⟩
  rw [run_eq,iter_add]
  change iter (M).step t (encode q₀ (input src xs)) = encode q d at c
  rw [c];exact halt P q₀ src out q d b h a

end Foundations.Machine.Single
