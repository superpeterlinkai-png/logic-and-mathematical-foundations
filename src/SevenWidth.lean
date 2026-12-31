import HigherInterval
import PyramidPulse
import PowerCone
import SevenLower
/-!
# How many boxes a fixed branching degree supports

The eventually zero paths on d symbols provide a separated frame.
The exit tests bound every frame of degree d, including those with
arbitrarily many names on each ray.
-/
set_option autoImplicit false
namespace Foundations.Branching
open Recall Recall.BForm ThreeSingle
open Spectrum (Ray R zero memory write before at_write after lookup)
open Pyramid (Branches)
variable {H : Type} {s : Slice H} {h : H} {k j d p : Nat}

theorem smaller (u : LogCheck.Universal j s h) (l : k≤j) : LogCheck.Universal k s h :=
  fun a q => u a (Nat.le_trans q l)

theorem bound (m : Memory s) (l : 0<d) (z : Branches d s) (u : LogCheck.Universal k s h) :
    k ≤ d+d.log2 := by
  have b := Nat.log2_self_le (n:=d) (Nat.ne_of_gt l)
  have a := Nat.lt_log2_self (n:=d)
  rw [Nat.pow_succ] at a
  apply Nat.le_of_not_gt
  intro q
  obtain ⟨c,w⟩ := z 0 h
  have e := Higher.universal_exits (p:=d.log2) (r:=d-2^d.log2) m (by omega)
    (smaller u (by omega))
  rw [Nat.add_sub_of_le b] at e
  exact Nat.not_succ_le_self d (Higher.exits_bound m e 0 c w)

theorem ray_degree (d : Nat) : Branches d (R d) := by
  intro t h
  refine ⟨fun x => ⟨x.val t,x.property.1 t⟩,fun x y e f u i l => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|q
  · exact congrArg Fin.val u
  exact (e i q).symm.trans (f i q)

theorem separated (d : Nat) : FibExt.Distinct (R d) :=
  fun _ _ e => Subtype.eq (funext fun i => e (i+1) i (Nat.lt_succ_self _))

theorem ray_exits (j : Nat) :
    Higher.Exits (R (j+1)) (zero (Nat.succ_pos j)) j := by
  intro t
  let h := zero (Nat.succ_pos j)
  let f := fun i : Fin j => write h t (i.val+1) (by omega)
  refine ⟨f,fun i => ⟨before _ _ _ _,fun a => ?_⟩,?_⟩
  · have b : 0=(f i).val t := a t (Nat.lt_succ_self _)
    simp [f,at_write] at b
  intro i q e
  have b := e t (Nat.lt_succ_self _)
  simp only [f,at_write] at b
  exact Fin.ext (Nat.succ.inj b)

theorem ray_routes (l : List BForm) (q : l.length≤j) :
    Routes (R (j+1)) (zero (Nat.succ_pos j)) l (lookup l) := by
  refine ⟨rfl,?_,?_⟩
  · exact fun _ _ _ _ e i b => congrArg (LogCheck.selectWith l) (e i b)
  intro x _ t f a
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp a
  let y := write x t (i.val+1) (by omega)
  refine ⟨y,before _ _ _ _,Subtype.eq ?_⟩
  funext n
  change LogCheck.selectWith l (y.val n)=(FoundationsCheck.reroute (lookup l x) t (l.get i)).val n
  rcases Nat.lt_trichotomy n t with u|u|u
  · rw [←before x t _ _ n u]
    exact (if_pos u).symm
  · subst n
    simp [y,at_write,LogCheck.selectWith,List.get?_eq_get i.isLt,FoundationsCheck.reroute]
  simp [y,after _ _ _ _ u,LogCheck.selectWith,FoundationsCheck.reroute,
    Nat.not_lt.mpr (Nat.le_of_lt u),Nat.ne_of_gt u]

theorem ray_negative (j : Nat) :
    NegativeBudget.Universal (R (j+1)) (zero (Nat.succ_pos j)) j :=
  fun a l => enough (memory _) (ray_routes (demand true a) (by rw [ThreeSingle.length];exact l))
    (fun _ e => e)

theorem ray_universal (b : 2≤j) (l : 2^p≤j) :
    LogCheck.Universal (j+p+1) (R (j+1)) (zero (Nat.succ_pos j)) := by
  obtain ⟨r⟩ := Spectrum.rich (m:=j+1) (by omega)
  let z : Power.Rich (R (j+1)) (zero (Nat.succ_pos j)) (Spectrum.flags _) (2^p) :=
    ⟨r.base,r.code,r.agree,fun t x w k a d => r.send t x w k a (Nat.lt_of_lt_of_le d l)⟩
  exact Higher.sufficient (memory _) z
    (fun f g => ray_negative j f (Nat.le_trans g (Nat.sub_le j 1))) (ray_exits j) l

theorem ray_two :
    LogCheck.Universal 2 (R 2) (zero (by decide : 0<2)) := by
  let v : Val (Ray 2) := fun _ t x => t≠0 ∧ x.val (t-1)=1
  apply (FibExt.universal_iff (memory _)).mpr
  refine ⟨v,(FibExt.laws (memory _)).mpr ⟨?_,?_,?_⟩⟩
  · rintro t x q ⟨w,g⟩
    have c : 0=x.val (t-1) := q _ (by omega)
    omega
  · intro x _
    obtain ⟨n,u⟩ := x.property.2
    exact ⟨n+1,fun i a b => Nat.zero_ne_one ((u _ (by omega)).symm.trans b.2)⟩
  intro x _ t
  exact ⟨write x t 1 (by decide),before _ _ _ _,Nat.succ_ne_zero _,at_write _ _ _ _⟩

theorem interval (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) (R (j+1)) (zero (Nat.succ_pos j)) ∧
    FibExt.Distinct (R (j+1)) ∧ Branches (j+1) (R (j+1)) ∧
    ∀ {A : Type} (s : Slice A) (h : A), Memory s → LogCheck.Universal (j+p+1) s h →
      ∀ t d, (∃ c : A → Fin d, ∀ x y, s t h x → s t h y → c x=c y → s (t+1) x y) → j+1≤d := by
  refine ⟨?_,separated _,ray_degree _,?_⟩
  · by_cases b : 2≤j
    · exact ray_universal b r
    have g : p=0 := by
      by_cases a : 1≤p
      · have w := Nat.pow_le_pow_of_le_right (by decide : 0<2) a
        omega
      omega
    subst p
    have e : j=1 := by omega
    subst j
    exact ray_two
  rintro A s h m u t d ⟨c,w⟩
  have e := Higher.universal_exits (p:=p) (r:=j-2^p) m
    (by rw [Nat.pow_succ] at q;omega) (by rwa [Nat.add_sub_of_le r])
  rw [Nat.add_sub_of_le r] at e
  exact Higher.exits_bound m e t c w

end Foundations.Branching
