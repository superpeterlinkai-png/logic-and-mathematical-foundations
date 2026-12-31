import HigherTrio
/-!
# Five occurrences

The two-negative test applies throughout the initial component. The
three-exit test applies only along the distinguished history. Combining
their information does not require the two valuations to agree.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity
variable {H : Type} {s : Slice H} {h : H} {v : Val H} {a : BForm}

def Five (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤5 → FibExt.Sat a → ∃ v, dst s v a 0 h

theorem three_requests (m : Memory s) (e : dst s v (NegativeBudget.check 2) 0 h)
    (g : Triple s h) (p : (demand false a).length≤2) (u : (demand true a).length=3)
    (q : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  have two := (NegativeBudget.criterion m h 2).mpr ⟨v,e⟩
  obtain ⟨v',k⟩ := two reserve (Nat.le_refl _) reserve_sat
  have z := supply m k
  obtain ⟨w,o⟩ := FoundationsCheck.universal _ q
  obtain ⟨f,l,y⟩ := terminal a true (fun b => by rw [b] at u;cases u)
  obtain ⟨R,S,d,r,j⟩ := residual p l y
  have fill : Fill s h w R S := by
    rcases d with d|d
    · exact one_positive m z d w S
    exact one_negative m z d w R
  have pair : PairAt s h w (inner false a) (inner true a) := by
    by_cases b : (inner true a).length≤2
    · exact pair_at m e w _ b
    have c := has_outer a true
    have a' := count a true
    have b' := count a false
    have t := total a true
    rw [ThreeSingle.length] at p u
    simp only [Bool.not_true] at c t
    have i : (inner false a).length≤1 := by omega
    have full : Fill s h w (inner false a) (inner true a) := one_positive m z i w _
    intro t
    obtain ⟨x,y,_,v,p,_,d,_⟩ := g t
    exact ⟨x,y,v,p,d,available m full v,available m full p⟩
  obtain ⟨D⟩ := plan m g pair fill
  obtain ⟨_,_,b⟩ := assemble m D l (Nat.le_of_eq u) (partition _ _).2
  exact selective_transfer m b r j o

theorem five_of (m : Memory s) (e : dst s v (NegativeBudget.check 2) 0 h)
    (g : Triple s h) : Five s h := by
  have two := (NegativeBudget.criterion m h 2).mpr ⟨v,e⟩
  obtain ⟨v',k⟩ := two reserve (Nat.le_refl _) reserve_sat
  have d : Split s h := by
    intro t
    obtain ⟨x,y,_,u,b,_,f,_⟩ := g t
    exact ⟨x,y,u,b,f⟩
  intro a b q
  by_cases l : negCount true a≤2
  · exact two _ l q
  have t := total a true
  have i := count a false
  simp only [Bool.not_true] at t
  by_cases p : negCount true a=3
  · exact three_requests m e g (by rw [ThreeSingle.length];omega)
      (by rw [ThreeSingle.length];exact p) q
  apply supported m k d _ q
  unfold Supported
  by_cases f : (inner false a).length=0
  · exact .inl f
  exact .inr (.inr (.inl ⟨List.length_eq_zero.mp (by omega),by omega⟩))

theorem five_criterion (m : Memory s) (h : H) :
    Five s h ↔ NegativeBudget.Universal s h 2 ∧ Triple s h := by
  constructor
  · intro z
    obtain ⟨_,g⟩ := z third (Nat.le_of_eq third_cost.1) third_sat
    exact ⟨(NegativeBudget.criterion m h 2).mpr (z _ (Nat.le_refl _) (NegativeBudget.possible 2)),
      triple m g⟩
  rintro ⟨two,g⟩
  obtain ⟨_,b⟩ := (NegativeBudget.criterion m h 2).mp two
  exact five_of m b g

theorem five_pair (m : Memory s) (h : H) :
    Five s h ↔ Pass s h [NegativeBudget.check 2,third] := by
  constructor
  · intro z f b
    rcases List.mem_cons.mp b with rfl|b
    · exact z _ (Nat.le_refl _) (NegativeBudget.possible 2)
    rcases List.mem_cons.mp b with rfl|b
    · exact z _ (Nat.le_of_eq third_cost.1) third_sat
    cases b
  intro q
  obtain ⟨_,e⟩ := q _ (.head _)
  obtain ⟨_,d⟩ := q _ (.tail _ (.head _))
  exact five_of m e (triple m d)

theorem finite_five : ThreeProbe.FiniteRecognition 5 :=
  ⟨[NegativeBudget.check 2,third],fun _ h m => five_pair m h⟩

/-- Rename the atoms of the second conjunct before requiring a shared
    valuation. The two original tests remain in the five-occurrence fragment. -/
def move (k : Nat) : BForm → BForm
  | atom i => atom (i+k)
  | neg f => neg (move k f)
  | box f => box (move k f)
  | next f => next (move k f)
  | conj f g => conj (move k f) (move k g)
  | untilF f g => untilF (move k f) (move k g)

theorem move_truth (s : Slice H) (v : Val H) (k : Nat) (a : BForm) (n : Nat) (x : H) :
    dst s v (move k a) n x ↔ dst s (fun i => v (i+k)) a n x := by
  induction a generalizing n x with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih n x)
  | next _ ih => exact ih _ x
  | conj _ _ ih jh => exact and_congr (ih n x) (jh n x)
  | box _ ih =>
    exact ⟨fun p y e => (ih n y).mp (p y e),fun p y e => (ih n y).mpr (p y e)⟩
  | untilF _ _ ih jh => simp only [move,dst,ih,jh]

def testFive := conj (NegativeBudget.check 2) (move 3 third)

theorem five_cost : (scopes testFive).length=10 ∧ Encoding.depth testFive=2 ∧
    BitSyntax.extent testFive=5 := ⟨rfl,rfl,rfl⟩

theorem combine_five (m : Memory s) (h : H) : Five s h ↔ ∃ v, dst s v testFive 0 h := by
  constructor
  · intro z
    obtain ⟨v,e⟩ := z (NegativeBudget.check 2) (Nat.le_refl _) (NegativeBudget.possible 2)
    obtain ⟨w,p⟩ := z _ (Nat.le_of_eq third_cost.1) third_sat
    let j : Val H := fun i => if i<3 then v i else w (i-3)
    refine ⟨j,e,(move_truth ..).mpr ?_⟩
    have d : (fun i => j (i+3))=w := by funext i;simp [j,show ¬i+3<3 by omega]
    rw [d];exact p
  rintro ⟨v,e⟩
  exact five_of m e.1 (triple m ((move_truth ..).mp e.2))

theorem through_five (k : Nat) (u : k≤5) : ThreeProbe.FiniteRecognition k ↔ k≠3 := by
  by_cases b : k=5
  · subst k;exact ⟨fun _ => by decide,fun _ => finite_five⟩
  exact first_return _ (by omega)
end Foundations.Higher
