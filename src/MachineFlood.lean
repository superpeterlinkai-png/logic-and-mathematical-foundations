import MachineStable
set_option autoImplicit false

namespace Foundations.Machine.Sweep
open SearchCost Tableau
variable {A J I : Type} (u : Data I) (key : A → Word)

def reach (g : Graph A J) (v w : List A) (x : A) :=
  Meter.either (g.mem w x)
    (Meter.someB (fun y => Meter.both (g.within v x y) (g.mem w y)) g.xs)

def flood (init step : Cmd (Reg I)) := Cmd.seq seed (.seq (sieve init) (cycle step))

def initial (g : Graph A J) (j : J) := Meter.keep (g.goal j) g.xs

theorem flood_eq (g : Graph A J) (v : List A) (j : J) :
    trajectory g.xs (reach g v) (initial g j) g.xs.length = g.flood v j := rfl

variable {init step : Cmd (Reg I)} {F : Nat} (g : Graph A J) (v : List A) (j : J)

/-- The first scan tests all points for discharge, including points outside v.
    Every subsequent scan uses the induced edge condition in reach. -/
theorem flood_run (a : Tests u key init (pack key g.xs) (g.goal j) F)
    (b : Implements u key step g.xs (reach g v) F) :
    Within (flood init step) (loaded u key g.xs [] 0)
      (loaded u key g.xs (g.flood v j).1 0)
      (charge (pack key g.xs).length F * (g.flood v j).2 + 23*(pack key g.xs).length+13) := by
  obtain ⟨i,hi,bi⟩ := seeded u key g.xs
  obtain ⟨k,hk,bk⟩ := sieve_run u (marks g.xs.length) _ key a g.xs
  have s := packed_keep key (f:=g.goal j) g.xs
  obtain ⟨t,h,z⟩ := segment u key b (initial g j) s g.xs.length 0
  rw [Nat.zero_add,flood_eq] at h z
  rw [show (trajectory g.xs (reach g v) (initial g j) 0).2 = (initial g j).2 from rfl] at z
  unfold initial at z
  have q : F ≤ charge (pack key g.xs).length F := by unfold charge;omega
  have le := Nat.mul_le_mul_right (Meter.keep (g.goal j) g.xs).2 q
  exact ⟨_,.seq hi (.seq hk h),by omega⟩

variable [Enum I] [DecidableEq I]

theorem flood_tm (a : Tests u key init (pack key g.xs) (g.goal j) F)
    (b : Implements u key step g.xs (reach g v) F) :
    let L := (pack key g.xs).length
    let P := flood init step
    iter P.machine.step (2*(charge L F * (g.flood v j).2 + 23*L+13))
      (Stacks.lift (P.entry,loaded u key g.xs [] 0)) =
      Stacks.lift (P.exit,loaded u key g.xs (g.flood v j).1 0) :=
  (flood init step).bounded (flood_run u key g v j a b)

theorem flood_time {N r : Nat} (le : v.length ≤ N) (bg : g.Budget N)
    (e : charge (pack key g.xs).length F ≤ N^r) :
    let L := (pack key g.xs).length
    2*(charge L F * (g.flood v j).2 + 23*L+13) ≤ N^(r+40) := by
  have m := (Graph.flood_bound bg v le j).2
  let L := (pack key g.xs).length
  have s : 23*L+13 ≤ N^(r+1) := by
    have h := Nat.mul_le_mul e bg.large
    rw [Nat.pow_succ]
    unfold charge at h
    dsimp only [L]
    omega
  have w : charge L F * (g.flood v j).2 ≤ N^(r+37) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul e m
  rw [show r+40 = r+38+1+1 by omega]
  apply LocalCost.feed bg.large
  rw [Nat.add_assoc]
  exact LocalCost.combine bg.large
    (LocalCost.boost (r+38) bg.large w (by omega))
    (LocalCost.boost (r+38) bg.large s (by omega))

end Foundations.Machine.Sweep
