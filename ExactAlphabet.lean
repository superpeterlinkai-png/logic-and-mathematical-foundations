import HistorySpectrum
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall ThreeProbe BinaryTree FoundationsCheck
variable {p k : Nat}

def Exact (k : Nat) (a : BForm) :=
  (scopes a).length=k ∧ BitSyntax.extent a≤band k+1

def Detects (F : BForm → Prop) :=
  ∃ plan, ∀ {A : Type} (r : Slice A) (o : A), Memory r →
    (Handles F r o ↔ Accepts plan (Realizes r o) [])

theorem index_at (a : 0<p) : band (edge p)=p := by
  have l : 3≤edge p := mono (p:=1) a
  obtain ⟨_,b,c⟩ := band_spec l
  rcases Nat.lt_trichotomy (band (edge p)) p with u|u|u
  · exact False.elim (Nat.not_le_of_lt c (mono u))
  · exact u
  have d := Nat.pow_le_pow_of_le_right (by decide : 0<2) (Nat.le_of_lt u)
  change 2^(band (edge p))+band (edge p)≤2^p+p at b
  omega

theorem narrow (a : 2≤p) (F : BForm → Prop)
    (sm : ∀ n, F (Pyramid.demand p n))
    (big : ∀ f, F f → (scopes f).length≤edge p) : ¬Detects F := by
  rintro ⟨plan,h⟩
  let w := 2^p-1
  have b : 2^p=w+1 := Eq.symm (Nat.sub_add_cancel (Nat.pow_pos (by decide)))
  have z := PyramidStore.universal a b
  obtain ⟨L,t⟩ := finite_run ((h _ _ (PyramidStore.mem w)).mp
    (fun f e => z f (big f e)))
  obtain ⟨K,r,o,n,m,d,⟨c,l,e⟩,g⟩ := PyramidCover.profile_gap w L.join
  have u := (h r o m).mpr (t (Realizes r o) (fun _ y => subvector g (fun _ s => stack_mem y s)))
  obtain ⟨v,i⟩ := u _ (sm n) (Pyramid.demand_sat a n)
  have q : Pyramid.Branches (2^p) r := by rw [b];exact d
  exact Nat.not_le_of_lt l (Pyramid.necessary a m q e i)

theorem exact_iff (k : Nat) : Detects (Exact k) ↔ ¬Gap k := by
  constructor
  · rintro d ⟨p,a,rfl⟩
    by_cases b : p=1
    · subst p
      obtain ⟨plan,q⟩ := d
      exact ThreeProbe.no_adaptive_fragment (Exact 3)
        (fun n => ⟨(demand_shape n).1,by rw [(demand_shape n).2.2];decide⟩)
        (fun _ e => Nat.le_of_eq e.1) plan (fun r o m _ => q r o m)
    have l : 2≤p := by omega
    refine narrow l (Exact (edge p)) (fun n => ?_) (fun _ e => Nat.le_of_eq e.1) d
    exact ⟨(Pyramid.demand_shape l n).1,by rw [index_at a,(Pyramid.demand_shape l n).2.2.1];omega⟩
  intro g
  obtain ⟨_,u,f⟩ := valid ((read_band k).mpr g)
  refine ⟨once (suite k),fun r o m => ?_⟩
  rw [once_iff,covered_iff]
  refine ⟨fun t a l => t a ⟨(u a l).2.1,(u a l).2.2⟩ (u a l).1,?_⟩
  exact fun v a l => (f r o m).mpr v a (Nat.le_of_eq l.1)

end Foundations.Spectrum
