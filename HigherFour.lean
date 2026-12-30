import HigherMerge
import FirstFailure
/-!
# Finite recognition returns at four occurrences

Both tests have exactly four occurrences, two positive and two negative,
and a single strictly inner positive occurrence. They may be tested with
separate valuations or combined into one formula on disjoint alphabets.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h : H} {v : Val H} {a : BForm}

def Four (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤4 → FibExt.Sat a → ∃ v, dst s v a 0 h

/-- These syntactic cases can extend far beyond the total bound four. -/
def Supported (a : BForm) :=
  (inner false a).length=0 ∨ negCount true a≤1 ∨
  ((outer false a=[] ∧ (inner false a).length≤1) ∨
    (negCount true a≤2 ∧ ((inner false a).length≤1 ∨ (inner true a).length≤1)))

theorem classify (b : (scopes a).length≤4) : Supported a := by
  have z := total a true
  have y := has_outer a true
  have g := count a true
  have j := count a false
  simp only [Bool.not_true] at z y
  unfold Supported
  by_cases q : (outer false a).length=0
  · rw [List.length_eq_zero.mp q];simp only [true_and];omega
  omega

theorem supported (m : Memory s) (e : dst s v reserve 0 h) (u : Split s h)
    (b : Supported a) (w : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  rcases b with b|b|⟨q,b⟩|⟨d,b⟩
  · exact comprehensive m ⟨v,weak e⟩ a (.inl (negative_inner a true b)) w
  · exact ThreeSingle.transfer m ⟨v,weak e⟩ b w
  · obtain ⟨v',p⟩ := FoundationsCheck.universal _ w
    obtain ⟨π,r⟩ := no_outer_positive m (supply m e) b v' (outer true a) (inner true a)
    rw [←q] at r
    exact transfer m r p
  · obtain ⟨v',p⟩ := FoundationsCheck.universal _ w
    have fill : Fill s h v' (inner false a) (inner true a) := by
      rcases b with c|c
      · exact one_positive m (supply m e) c v' _
      exact one_negative m (supply m e) c v' _
    have t : (outer true a ++ inner true a).length≤2 := by
      rw [List.length_append,←count];exact d
    obtain ⟨_,r⟩ := merge m u fill (outer false a) t
    exact transfer m r p

theorem criterion (m : Memory s) (h : H) :
    Four s h ↔ (∃ v, dst s v reserve 0 h) ∧ Split s h := by
  refine ⟨fun z => ⟨z _ (Nat.le_of_eq costs.1) reserve_sat,?_⟩,?_⟩
  · obtain ⟨_,e⟩ := z _ (Nat.le_of_eq costs.2.1) exits_sat
    exact split e
  rintro ⟨⟨_,e⟩,u⟩ a b w
  exact supported m e u (classify b) w

theorem extended (m : Memory s) (h : H) :
    Four s h ↔ ∀ a, Supported a → FibExt.Sat a → ∃ v, dst s v a 0 h := by
  refine ⟨fun z => ?_,fun z a b => z a (classify b)⟩
  obtain ⟨⟨_,e⟩,u⟩ := (criterion m h).mp z
  exact fun _ b => supported m e u b

def test := conj reserve exits

theorem test_cost : (scopes test).length=8 ∧ Encoding.depth test=2 ∧ BitSyntax.extent test=4 :=
  ⟨rfl,rfl,rfl⟩

theorem combine (m : Memory s) (h : H) : Four s h ↔ ∃ v, dst s v test 0 h := by
  constructor
  · intro z
    obtain ⟨v,e⟩ := z _ (Nat.le_of_eq costs.1) reserve_sat
    obtain ⟨w,u⟩ := z _ (Nat.le_of_eq costs.2.1) exits_sat
    let j : Val H := fun i => if i<2 then v i else w i
    refine ⟨j,e,(Blocks.glob ..).mpr ?_⟩
    have q := (Blocks.glob ..).mp u
    exact q
  rintro ⟨v,e⟩
  exact (criterion m h).mpr ⟨⟨v,e.1⟩,split e.2⟩

theorem pair (m : Memory s) (h : H) :
    Four s h ↔ Pass s h [reserve,exits] := by
  constructor
  · intro z f b
    rcases List.mem_cons.mp b with rfl|b
    · exact z _ (Nat.le_of_eq costs.1) reserve_sat
    rcases List.mem_cons.mp b with rfl|b
    · exact z _ (Nat.le_of_eq costs.2.1) exits_sat
    cases b
  intro q
  obtain ⟨_,e⟩ := q exits (.tail _ (.head _))
  exact (criterion m h).mpr ⟨q _ (.head _),split e⟩

theorem finite_four : ThreeProbe.FiniteRecognition 4 :=
  ⟨[reserve,exits],fun _ h m => pair m h⟩

theorem first_return : (∀ k, k≤4 → (ThreeProbe.FiniteRecognition k ↔ k≠3)) := by
  intro k u
  refine ⟨fun z e => ThreeProbe.threshold.2 (e ▸ z),?_⟩
  intro b
  by_cases l : k<3
  · exact ThreeProbe.first_failure.1 k l
  rw [show k=4 by omega]
  exact finite_four
end Foundations.Higher
