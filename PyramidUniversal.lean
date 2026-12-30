import PyramidRich
import HigherMany
set_option autoImplicit false
namespace Foundations.PyramidStore
open Recall ThreeSingle ThreePolarity
variable {d p : Nat}

theorem exits (d : Nat) : Higher.Exits (U d) (base d) d := by
  intro t
  let go (i : Fin d) := write (base d) t (i.val+1) (by omega)
  refine ⟨go,fun i => ⟨earlier _ _ _ _,fun b => ?_⟩,?_⟩
  · have g : 0=((go i).bits t).val := congrArg Fin.val (b t (Nat.lt_succ_self _))
    rw [show ((go i).bits t).val=i.val+1 from at_write ..] at g
    omega
  intro i j e
  have g := congrArg Fin.val (e t (Nat.lt_succ_self _))
  simp only [go,at_write] at g
  exact Fin.ext (Nat.succ.inj g)

theorem universal (l : 2≤p) (r : 2^p=d+1) : LogCheck.Universal (2^p+p) (U d) (base d) := by
  have m := Nat.pow_le_pow_of_le_right (by decide : 0<2) l
  have c : 2≤d := by omega
  intro a u e
  by_cases b : negCount true a≤d
  · exact enough (mem d) (routes (demand true a) (by rw [ThreeSingle.length];exact b)) (fun _ z => z) e
  by_cases v : (inner false a).length<p
  · have z := Nat.pow_le_pow_of_le_right (by decide : 0<2) v
    rw [Nat.pow_succ] at z
    obtain ⟨resource⟩ := rich c
    exact Higher.many (mem d) resource (exits d) (by omega) e
  have i := total a true
  have j := count a true
  have k := count a false
  have f := has_outer a true
  simp only [Bool.not_true] at i f
  have s : outer false a=[] := List.length_eq_zero.mp (by omega)
  obtain ⟨w,z⟩ := FoundationsCheck.universal a e
  obtain ⟨π,q⟩ := colored (width:=d) (P:=inner false a) (B:=outer true a) (N:=inner true a) w
    (by rw [show (inner false a).length=p by omega,r];exact Nat.le_refl _) (by omega) (by omega)
  rw [←s] at q
  exact Higher.transfer (mem d) q z

end Foundations.PyramidStore
