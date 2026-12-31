import HigherTrack
import HigherWide
import LogFrontier
/-!
# A four-way frame universal through six occurrences

Three or fewer negative scopes are handled by three marked requests.
At most one strictly inner positive scope is handled by the binary
quotient. In the remaining case all positive scopes are strictly inner.
The two truth values at each date determine at most four colours.
-/
set_option autoImplicit false
namespace Foundations.QuadStore
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity Classical
variable {P N B : List BForm} {a f : BForm}

def lookup (l : List BForm) (x : Name) : Tree :=
  ⟨fun i => LogCheck.selectWith l (x.bits i).val,by
    obtain ⟨n,h⟩ := x.finite
    exact ⟨n,fun j p => by simp [h j p,LogCheck.selectWith]⟩⟩

theorem routes (l : List BForm) (p : l.length≤3) :
    ThreeSingle.Routes U base l (lookup l) := by
  refine ⟨rfl,?_,?_⟩
  · exact fun _ _ _ _ z i h => congrArg (fun k : Fin 4 => LogCheck.selectWith l k.val) (z i h)
  intro x _ t f a
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp a
  let b : Fin 4 := ⟨k.val+1,by omega⟩
  let y : Name := ⟨pad x.bits t b,0,⟨t+1,after _ _ _⟩,⟨0,positive ..⟩⟩
  refine ⟨y,before x.bits t b,Subtype.eq ?_⟩
  funext i
  change LogCheck.selectWith l (pad x.bits t b i).val=(reroute (lookup l x) t (l.get k)).val i
  rcases Nat.lt_trichotomy i t with u|u|u
  · rw [←before x.bits t b i u]
    exact (if_pos u).symm
  · subst i
    simp [bit,b,LogCheck.selectWith,List.get?_eq_get k.isLt,reroute]
  simp [after _ _ _ _ u,LogCheck.selectWith,reroute,Nat.not_lt.mpr (Nat.le_of_lt u),Nat.ne_of_gt u]

theorem three : NegativeBudget.Universal U base 3 := by
  intro a b u
  exact enough mem (routes (demand true a) (by rw [ThreeSingle.length];exact b)) (fun _ w => w) u

theorem four : Higher.Four U base := by
  refine (Higher.criterion mem _).mpr ⟨three _ (by decide) Higher.reserve_sat,?_⟩
  obtain ⟨_,u⟩ := three _ (by decide) Higher.exits_sat
  exact Higher.split u

def Fits (w : Val Tree) (c : Nat → Tree → Fin 4) (f : BForm) (t : Nat) (x y : Tree) :=
  (∀ i, i≤t → c i y=c i x) ∧
    ∀ z, (∀ i, i≤t → c i z=c i x) → ¬dst T w (box f) t z → ¬dst T w f t y

theorem find (w : Val Tree) (c : Nat → Tree → Fin 4)
    (prev : ∀ t x y, T t x y → c t x=c t y) (f : BForm) (t : Nat) (x : Tree) :
    ∃ y, Fits w c f t x y := by
  by_cases b : ∃ y, (∀ i, i≤t → c i y=c i x) ∧ ¬dst T w f t y
  · obtain ⟨y,u,r⟩ := b
    exact ⟨y,u,fun _ _ _ => r⟩
  refine ⟨x,fun _ _ => rfl,fun z d p => False.elim (p ?_)⟩
  intro y r
  exact Classical.byContradiction fun g =>
    b ⟨y,fun i l => (prev i z y (earlier Tmem r l)).symm.trans (d i l),g⟩

theorem index {l : List BForm} (b : f∈l) : ∃ i, i<l.length ∧ l.getD i (atom 0)=f := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
  exact ⟨i.val,i.isLt,by simp [List.getD,List.get?_eq_get i.isLt]⟩

theorem colored (w : Val Tree) (p : P.length≤2) (b : B.length≤4) (n : N.length≤3) :
    ∃ π, Higher.Route U base w π [] B P N := by
  have bound : 2^P.length ≤ 4 := Nat.pow_le_pow_of_le_right (by decide) p
  let c := fun t => (LogCheck.pack bound w t).choose
  have spec' (t x y) : c t x=c t y ↔ Higher.Same w P t x y :=
    (LogCheck.pack bound w t).choose_spec x y
  have prev (t x y) (e : T t x y) : c t x=c t y :=
    (spec' _ _ _).mpr (fun _ _ => equal Tmem e _ _)
  let ask := fun f t x => (find w c prev f t x).choose
  have good (f t x) : Fits w c f t x (ask f t x) := (find w c prev f t x).choose_spec
  let D : Task Tree := ⟨root,c,fun t x i => ask (N.getD i (atom 0)) t x,
      fun t i => ask (B.getD i (atom 0)) t root⟩
  have s : Sound D :=
    ⟨fun t x i => (good (N.getD i (atom 0)) t x).1,
      fun t i => (good (B.getD i (atom 0)) t root).1⟩
  refine ⟨read D,⟨?_,?_⟩,initial D,(fun _ _ _ _ l => by cases l),?_⟩
  · intro t _ x _ y e
    apply (spec' ..).mp
    change D.col t (read D x)=D.col t (read D y)
    rw [read_correct D s,read_correct D s,bank_eq D (show through t x.bits y.bits from e)]
  · intro t _ x _ f j l
    obtain ⟨i,k,r⟩ := index j
    obtain ⟨y,a,u⟩ := add D x t i (Nat.lt_of_lt_of_le k n)
    refine ⟨y,a,?_⟩
    rw [u]
    change ¬dst T w f t (ask (N.getD i (atom 0)) t (bank D x.bits t 0))
    rw [r]
    apply (good _ _ _).2 (read D x) _ l
    intro i h
    exact (read_correct D s x i).trans (history D s x.bits t 0 (positive ..) i h).symm
  intro t f j l
  obtain ⟨i,k,r⟩ := index j
  obtain ⟨y,a,u⟩ := take D t i (Nat.lt_of_lt_of_le k b)
  refine ⟨y,a,?_⟩
  rw [u]
  change ¬dst T w f t (ask (B.getD i (atom 0)) t root)
  rw [r]
  rw [initial] at l
  exact (good _ _ _).2 root (fun _ _ => rfl) l

theorem universal : LogCheck.Universal 6 U base := by
  intro a u e
  by_cases b : negCount true a≤3
  · exact three _ b e
  by_cases p : (inner false a).length≤1
  · exact Higher.wide mem four p e
  have i := total a true
  have j := count a true
  have k := count a false
  have l := has_outer a true
  simp only [Bool.not_true] at i l
  have r : outer false a=[] := List.length_eq_zero.mp (by omega)
  obtain ⟨w,z⟩ := FoundationsCheck.universal a e
  obtain ⟨π,q⟩ := colored (P:=inner false a) (B:=outer true a) (N:=inner true a) w
    (by omega) (by omega) (by omega)
  rw [←r] at q
  exact Higher.transfer mem q z

end Foundations.QuadStore
