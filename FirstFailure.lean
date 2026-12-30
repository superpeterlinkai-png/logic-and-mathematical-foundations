import ThreeThreshold
set_option autoImplicit false

namespace Foundations.ThreeProbe
open Recall Recall.BForm Blocks BinaryTree ThreePolarity ThreeSingle Polarity
open FoundationsCheck Classical
variable {H : Type} {s : Slice H} {h : H}

/-- All-zero and all-positive box occurrences transfer by a constant map. -/
theorem positive_only (s : Slice H) (h : H) (a : BForm) (z : negCount true a=0)
    (e : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨A,r,v,o,m,u⟩ := e
  have w : FibExt.Down r s (fun _ => o) := fun n _ _ _ => (m.eqv n).refl o
  exact ⟨_,(FibExt.down w v a 0 h).1 (mono_zero a true z) u⟩

theorem finite_zero : FiniteRecognition 0 := by
  refine ⟨[],fun r x _ => ⟨(fun _ _ k => by cases k),fun _ a d e => ?_⟩⟩
  exact positive_only _ _ _ (by have b := total a true;omega) e

def fresh := conj (always (neg (atom 0)))
  (always (FibArity.possible (conj (atom 0) (next (always (neg (atom 0)))))))

theorem fresh_cost : (scopes fresh).length=1 ∧ BitSyntax.extent fresh=1 := ⟨rfl,rfl⟩

theorem fresh_sat : FibExt.Sat fresh := by
  let v : Val Tree := fun _ n x => x.val n=some (atom 0)
  refine ⟨Tree,T,v,root,Tmem,(glob ..).mpr ?_,(glob ..).mpr ?_⟩
  · intro n _; exact fun d => Option.noConfusion d
  · intro n _ d
    let y := reroute root n (atom 0)
    apply d y (fun _ b => (if_pos b).symm)
    refine ⟨?_,(glob ..).mpr ?_⟩
    · change y.val n=some (atom 0);simp [y,reroute]
    · intro j l
      change y.val j≠some (atom 0)
      simp [y,reroute,show ¬j<n by omega,show j≠n by omega]

def Fresh (s : Slice H) (h : H) :=
  ∃ p : Nat → H, (∀ i, s i h (p i) ∧ p i≠h) ∧ ∀ i j, p i=p j → i=j

theorem necessary {v : Val H} (e : dst s v fresh 0 h) : Fresh s h := by
  have b (i : Nat) : ∃ x, s i h x ∧ v 0 i x ∧ ∀ j, i<j → ¬v 0 j x := by
    have u := (glob ..).mp e.2 i (Nat.zero_le _)
    exact Classical.byContradiction fun w => u fun x g a =>
      w ⟨x,g,a.1,(glob ..).mp a.2⟩
  refine ⟨fun i => (b i).choose,fun i =>
    ⟨(b i).choose_spec.1,fun q => (glob ..).mp e.1 i (Nat.zero_le _) (q ▸ (b i).choose_spec.2.1)⟩,?_⟩
  intro i j w
  change (b i).choose=(b j).choose at w
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((b i).choose_spec.2.2 j l (w.symm ▸ (b j).choose_spec.2.1))
  · exact l
  · exact False.elim ((b j).choose_spec.2.2 i l (w ▸ (b i).choose_spec.2.1))

theorem emptyList {l : List BForm} {P : BForm → Prop} (b : l.length=0) : All P l := by
  rw [List.length_eq_zero.mp b]
  exact fun _ e => by cases e

theorem available (u : Fresh s h) (a : BForm) (b : (scopes a).length≤1)
    (w : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  by_cases j : negCount true a=0
  · exact positive_only s h a j w
  have z := total a true
  have g := has_outer a true
  rw [count,count] at z
  rw [count] at j
  obtain ⟨f,q⟩ := at_most_one (outer true a) (by omega)
  have shape : Shape truth f f truth true a :=
    tag_outer a true (emptyList (by omega)) (fun t k => Or.inl (q t k))
      (emptyList (by omega)) (emptyList (by omega))
  obtain ⟨p,d,i⟩ := u
  obtain ⟨v,e⟩ := FoundationsCheck.universal a w
  let y := fun n => (pick v Tmem n root (some f)).choose
  let π : H → Tree := fun x => if t : ∃ n, p n=x then y t.choose else root
  have top : π h=root := dif_neg (fun ⟨n,l⟩ => (d n).2 l)
  have rep : Reply T v s π h f := by
    intro n t
    have r : ∃ k, p k=p n := ⟨n,rfl⟩
    have c : π (p n)=y n := (dif_pos r).trans (congrArg y (i _ _ r.choose_spec))
    rw [top] at t
    refine ⟨p n,(d n).1,?_⟩
    rw [c]
    exact fun l => t ((pick v Tmem n root (some f)).choose_spec.2.2 f rfl l)
  have yes (n : Nat) (x : Tree) : dst T v (box truth) n x :=
    fun _ _ z => z.2 z.1
  have r : ThreePolarity.Routes T v s h π truth f f truth :=
    ⟨fun t _ _ _ => ⟨fun _ => yes t _,fun _ => yes t _⟩,rep,rep,
      fun _ t l => False.elim (l (yes t _))⟩
  exact ⟨_,ThreePolarity.transfer Tmem r shape (by rw [top];exact e)⟩

theorem finite_one : FiniteRecognition 1 := by
  refine ⟨[fresh],fun _ _ _ => ⟨?_,?_⟩⟩
  · intro d f p
    cases p with
    | head => exact d fresh (Nat.le_of_eq fresh_cost.1) fresh_sat
    | tail _ u => cases u
  · intro p
    obtain ⟨_,z⟩ := p _ (.head _)
    exact available (necessary z)

theorem first_failure :
    (∀ k, k<3 → FiniteRecognition k) ∧ ¬FiniteRecognition 3 := by
  refine ⟨?_,threshold.2⟩
  rintro (_|_|_|k) b
  · exact finite_zero
  · exact finite_one
  · exact finite_two
  · omega

end Foundations.ThreeProbe
