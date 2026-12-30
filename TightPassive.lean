import TightTransfer
import ThreeUniversal
set_option autoImplicit false
namespace Foundations.Tight.Exact
open Recall Recall.BForm ThreePolarity BinaryTree Classical
open ThreeStore (suits colour previous)
variable {H I : Type} {s : Slice H} {v : Val H}
  {a f q g : BForm} {h : H}

def Lit (s : Slice H) (v : Val H) (q : BForm) (D : Task I) (π : I → H) (x : I) :=
  ∀ i, dst s v (box q) i (π x) → D.col i x=true

structure Dispatch (s : Slice H) (v : Val H) (h : H) (q f g : BForm)
    (D : Task I) (π : I → H) : Prop where
  start : π D.start=h
  lit : ∀ i x, D.col i x=true → dst s v (box q) i (π x)
  first : ∀ n, ¬dst s v (box f) n h →
    ¬dst s v f n (π (D.first n)) ∧ Lit s v q D π (D.first n)
  request : ∀ n x z, (∀ i, i≤n → D.col i x=D.col i z) →
    ¬dst s v (box g) n (π z) →
      ¬dst s v g n (π (D.ask n x)) ∧ (outer true g≠[] → Lit s v q D π (D.ask n x))

theorem deliver (m : Memory s) (p : Plan a f q g)
    (D : Task I) (π : I → H) (d : Sound D) (u : Passive D ∨ Locked D)
    (r : Dispatch s v h q f g D π) (e : dst s v a 0 h) : ∃ w, dst U w a 0 base := by
  let ρ := fun x => π (read D x)
  have l (x : Name) (b : Lit s v q D π (read D x)) : Respects s v ρ q x := by
    intro i y k z
    apply r.lit
    have c := b i z
    rwa [read_correct D d,←bank_eq D (show through i x.bits y.bits from k),
      ←read_correct D d]
  have root : ρ base=h := by dsimp only [ρ];rw [initial,r.start]
  have t : Answer s v ρ q base f := by
    intro n w
    rw [root] at w
    obtain ⟨y,b,c⟩ := enter₁ D d u n
    obtain ⟨j,k⟩ := r.first n w
    refine ⟨y,b,?_,fun _ => l y ?_⟩
    · dsimp only [ρ];rw [c];exact j
    rw [c];exact k
  have k (x : Name) : Answer s v ρ q x g := by
    intro n w
    obtain ⟨y,b,c⟩ := add D d u x n
    have z (i : Nat) (a : i≤n) : D.col i (bank D x.bits n 0)=D.col i (read D x) :=
      (history D d x.bits n 0 (positive ..) i a).trans (read_correct D d x i).symm
    obtain ⟨j,k⟩ := r.request n _ _ z w
    refine ⟨y,b,?_,fun h => l y ?_⟩
    · dsimp only [ρ];rw [c];exact j
    rw [c];exact k h
  exact ⟨_,combine m p t k 0 (by rw [root];exact e)⟩

/-- In histories used only for box-free counterexamples we need to
    preserve earlier positive obligations, but need never initiate one. -/
structure Paint (s : Slice H) (v : Val H) (q : BForm) where
  point : H
  light : Nat → Bool
  valid : ∀ i, light i=true → dst s v (box q) i point

noncomputable def fresh (s : Slice H) (v : Val H) (q : BForm) (x : H) : Paint s v q :=
  ⟨x,fun i => colour s v q i x,fun _ b => of_decide_eq_true b⟩

def Fits (x : Paint s v q) (n : Nat) (y : H) :=
  ∀ i, i≤n → x.light i=true → dst s v (box q) i y

theorem dark (m : Memory s) (x : Paint s v q) (n : Nat) (g : BForm) :
    ∃ y : Paint s v q, (∀ i, i≤n → y.light i=x.light i) ∧
      (∀ i, n<i → y.light i=false) ∧
      ∀ z, Fits x n z → ¬dst s v (box g) n z → ¬dst s v g n y.point := by
  have z : ∃ y, Fits x n y ∧ ∀ w, Fits x n w → ¬dst s v (box g) n w → ¬dst s v g n y := by
    by_cases d : ∃ y, Fits x n y ∧ ¬dst s v g n y
    · obtain ⟨y,p,r⟩ := d
      exact ⟨y,p,fun _ _ _ => r⟩
    refine ⟨x.point,fun i _ => x.valid i,fun w h r => False.elim (r ?_)⟩
    intro y e
    exact Classical.byContradiction fun b =>
      d ⟨y,fun i l t =>
        (FoundationsCheck.equal m (past m _ _ _ _ l e) q v).mp (h i l t),b⟩
  obtain ⟨y,e,b⟩ := z
  let l := fun i => if i≤n then x.light i else false
  refine ⟨⟨y,l,?_⟩,fun i k => if_pos k,fun i k => if_neg (Nat.not_le_of_lt k),b⟩
  intro i u
  by_cases p : i≤n
  · exact e i p ((if_pos p).symm.trans u)
  exact False.elim (Bool.noConfusion ((if_neg p).symm.trans u))

theorem passive_case (m : Memory s) (p : Plan a f q g) (b : Bare g)
    (e : dst s v a 0 h) : ∃ w, dst U w a 0 base := by
  let D : Task (Paint s v q) := ⟨fresh s v q h,fun i x => x.light i,
    fun n x => (dark m x n g).choose,fun n => fresh s v q (suits m v q f n h).choose⟩
  have d : Sound D :=
    ⟨fun n x => (dark m x n g).choose_spec.1,
      fun n i l => ((suits m v q f n h).choose_spec.1 i l).symm⟩
  have u : Passive D := fun n x => (dark m x n g).choose_spec.2.1
  refine deliver m p D Paint.point d (.inl u) ⟨rfl,fun i x => x.valid i,?_,?_⟩ e
  · intro n r
    exact ⟨(suits m v q f n h).choose_spec.2 h (fun _ _ => rfl) r,
      fun _ z => decide_eq_true z⟩
  intro n x z t r
  exact ⟨(dark m x n g).choose_spec.2.2 z.point
    (fun i l e => z.valid i ((t i l).symm.trans e)) r,fun y => False.elim (y b.1)⟩

end Foundations.Tight.Exact
