import BreakpointLasso
import BitSyntax
set_option autoImplicit false
namespace Foundations.Breakpoint
open Tableau
variable {S : Type} {n w : Nat}

/-- Test one index at a time. The recursive call after a failed test is
    in tail position. In particular this does not build a list of all codes. -/
def below (p : Fin n → Bool) : Nat → Bool
  | 0 => false
  | i+1 => if h : i<n then if p ⟨i,h⟩ then true else below p i else false

theorem below_iff (p : Fin n → Bool) (k : Nat) (h : k ≤ n) :
    below p k = true ↔ ∃ i, i.val < k ∧ p i = true := by
  induction k with
  | zero => simp [below,Nat.not_lt_zero]
  | succ k ih =>
    rw [below,dif_pos (show k<n from h)]
    split
    · rename_i z
      exact iff_of_true rfl ⟨⟨k,h⟩,Nat.lt_succ_self k,z⟩
    · rename_i z
      rw [ih (by omega)]
      constructor
      · exact fun ⟨i,b,c⟩ => ⟨i,by omega,c⟩
      · rintro ⟨i,b,c⟩
        have e : i.val≠k := fun d => z (by rw [← (show i=⟨k,h⟩ from Fin.ext d)];exact c)
        exact ⟨i,by omega,c⟩

def scan (p : Fin n → Bool) := below p n

theorem scan_iff (p : Fin n → Bool) : scan p = true ↔ ∃ i, p i = true := by
  rw [scan,below_iff p n (Nat.le_refl _)]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,i.isLt,e⟩⟩

namespace Search
variable (G : Search S)

def Within (n : Nat) (x y : S) := ∃ k, k≤n ∧ G.Walk x y k

theorem unit (x y : S) : G.Within 1 x y ↔ x=y ∨ G.edge x y := by
  constructor
  · rintro ⟨n,b,p,rfl,rfl,a⟩
    have h : n=0 ∨ n=1 := by omega
    rcases h with rfl|rfl
    · exact .inl rfl
    exact .inr (a 0 (Nat.lt_succ_self _))
  · rintro (rfl|e)
    · exact ⟨0,by decide,fun _ => x,rfl,rfl,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
    · refine ⟨1,Nat.le_refl _,fun i => if i=0 then x else y,rfl,rfl,?_⟩
      intro i h
      rw [show i=0 by omega]
      exact e

theorem split (x y : S) (n : Nat) :
    G.Within (n+n) x y ↔ ∃ z, G.Within n x z ∧ G.Within n z y := by
  constructor
  · rintro ⟨k,b,p,rfl,rfl,h⟩
    let m := min k n
    have u : m ≤ k := Nat.min_le_left ..
    have v : m ≤ n := Nat.min_le_right ..
    have a : k-m ≤ n := by dsimp only [m];omega
    refine ⟨p m,⟨m,v,p,rfl,rfl,fun i e => h i (Nat.lt_of_lt_of_le e u)⟩,
      k-m,a,fun i => p (m+i),rfl,congrArg p (Nat.add_sub_of_le u),?_⟩
    exact fun i l => h (m+i) (by omega)
  · rintro ⟨z,⟨i,u,p,p0,p1,a⟩,j,v,q,q0,q1,b⟩
    have e := p1.trans q0.symm
    refine ⟨i+j,Nat.add_le_add u v,_,(before e 0 (Nat.zero_le _)).trans p0,?_,G.joined a b e⟩
    rw [after _ _ _ _ (by omega),Nat.add_sub_cancel_left,q1]

variable (D : Search (Fin (2^w))) [DecidableRel D.edge]

def reach : Nat → Fin (2^w) → Fin (2^w) → Bool
  | 0,x,y => decide (x=y ∨ D.edge x y)
  | j+1,x,y => scan (fun z => if reach j x z then reach j z y else false)

theorem reach_iff (j : Nat) (x y : Fin (2^w)) :
    D.reach j x y=true ↔ D.Within (2^j) x y := by
  induction j generalizing x y with
  | zero => rw [reach,decide_eq_true_eq,Nat.pow_zero,D.unit]
  | succ j ih =>
    rw [reach,scan_iff,Nat.pow_succ,Nat.mul_two,D.split]
    apply exists_congr
    intro z
    rw [← ih,← ih]
    cases D.reach j x z <;> simp

theorem short_iff (x y : Fin (2^w)) : D.reach w x y=true ↔ D.Short x y := by
  have c : (Enum.vals (A:=Fin (2^w))).length=2^w := BitSyntax.count
  rw [reach_iff,Short,c]
  exact Iff.rfl

variable [DecidablePred D.start] [DecidablePred D.first] [DecidablePred D.second]

def check : Bool :=
  scan (fun s => scan (fun a => scan (fun b => scan (fun c =>
    decide (D.start s) && (decide (D.first a) && (decide (D.second b) &&
      (D.reach w s a && (D.reach w a b && (decide (D.edge b c) && D.reach w c a)))))))))

theorem correct : D.check=true ↔ D.Accept := by
  rw [criterion]
  simp only [Lasso,check,scan_iff,Bool.and_eq_true,decide_eq_true_eq,short_iff]

end Search
end Foundations.Breakpoint
