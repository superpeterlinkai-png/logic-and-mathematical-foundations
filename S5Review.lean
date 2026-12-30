import S5Degree

/-!
# A direct two-letter check of the printed S5 translation

Caridroit et al., AAAI 2017, pp. 3864–3866, Definition 2 and Theorem 2.
https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=2

The example below uses exactly p and q and no propositional constants.
The four propositional variables in the two-world expansion are independent.
The contradiction in that expansion uses no model-size theorem and no
tableau result. The general family in S5Degree is compared separately.
-/

set_option autoImplicit false
namespace Foundations.S5Review

open Foundations.S5Degree Foundations.S5Degree.Formula

def l0 := neg 0
def l1 := both (pos 0) (neg 1)
def l2 := both (pos 0) (pos 1)
def first := both l0 (dia l1)
def second := both l1 (dia l2)
def body := either (either l2 first) second
def example2 := both l0 (box body)

def TwoLetters : Formula → Prop
  | top | bot => False
  | pos p | neg p => p = 0 ∨ p = 1
  | both a b | either a b => TwoLetters a ∧ TwoLetters b
  | box a | dia a => TwoLetters a

theorem example_stats :
    TwoLetters example2 ∧ width example2 = 2 ∧ depth example2 = 2 ∧
    diamonds example2 = 2 ∧ dd example2 = 1 ∧ cost false example2 = 2 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  have a : TwoLetters l0 := Or.inl rfl
  have b : TwoLetters l1 := ⟨Or.inl rfl,Or.inr rfl⟩
  have c : TwoLetters l2 := ⟨Or.inl rfl,Or.inr rfl⟩
  exact ⟨a,⟨c,a,b⟩,b,c⟩

/-- World 1 has neither letter, world 2 has p, world 3 has both. -/
def three : Val (Fin 3) := fun i p => p < i.val

theorem enum_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  obtain ⟨j,h⟩ := i
  match j with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr rfl)
  | n + 3 => exact False.elim (Nat.not_le_of_gt h (Nat.le_add_left 3 n))

theorem model : holds three example2 0 := by
  have root : holds three l0 0 := Nat.not_lt_zero _
  have mid : holds three l1 1 := ⟨Nat.zero_lt_succ 0,Nat.lt_irrefl 1⟩
  have last : holds three l2 2 := ⟨Nat.zero_lt_succ 1,Nat.lt_succ_self 1⟩
  refine ⟨root,fun i => ?_⟩
  rcases enum_three i with e|e|e <;> subst i
  · exact Or.inl (Or.inr ⟨root,1,mid⟩)
  · exact Or.inr ⟨mid,2,last⟩
  · exact Or.inl (Or.inl last)

/-- The printed disjunction at a world whose letters have values p, q.
The last two arguments abbreviate the two existential expansions. -/
def clause (p q d1 d2 : Prop) :=
  ((p ∧ q) ∨ (¬ p ∧ d1)) ∨ ((p ∧ ¬ q) ∧ d2)

/-- One-based expanded formula, with p₁, q₁, p₂, q₂ its only variables. -/
def expansion (p₁ q₁ p₂ q₂ : Prop) :=
  let d1 := (p₁ ∧ ¬ q₁) ∨ (p₂ ∧ ¬ q₂)
  let d2 := (p₁ ∧ q₁) ∨ (p₂ ∧ q₂)
  ¬ p₁ ∧ (clause p₁ q₁ d1 d2 ∧ clause p₂ q₂ d1 d2)

theorem contradiction (p₁ q₁ p₂ q₂ : Prop) : ¬ expansion p₁ q₁ p₂ q₂ := by
  rintro ⟨np₁,h₁,h₂⟩
  have middle : p₂ ∧ ¬ q₂ := by
    rcases h₁ with ((h|h)|h)
    · exact False.elim (np₁ h.1)
    · exact h.2.resolve_left (fun g => np₁ g.1)
    · exact False.elim (np₁ h.1.1)
  rcases h₂ with ((h|h)|h)
  · exact middle.2 h.2
  · exact h.1 middle.1
  · exact h.2.elim (fun g => np₁ g.1) (fun g => middle.2 g.2)

/-- The pre-existing translator indexes worlds by 0 and 1. The folds
insert neutral elements that disappear under Boolean evaluation. -/
theorem expansion_iff (w : Val Nat) :
    eval w (tr 2 example2 0) ↔ expansion (w 0 0) (w 0 1) (w 1 0) (w 1 1) := by
  have omit (p q : Prop) : (False ∨ p) ∨ q ↔ p ∨ q :=
    or_congr ⟨fun h => h.elim False.elim id,Or.inr⟩ Iff.rfl
  have atWorld (i : Nat) : eval w (tr 2 body i) ↔
      clause (w i 0) (w i 1) ((w 0 0 ∧ ¬ w 0 1) ∨ (w 1 0 ∧ ¬ w 1 1))
        ((w 0 0 ∧ w 0 1) ∨ (w 1 0 ∧ w 1 1)) :=
    or_congr (or_congr Iff.rfl (and_congr Iff.rfl (omit _ _)))
      (and_congr Iff.rfl (omit _ _))
  exact and_congr Iff.rfl (and_congr
    (Iff.trans ⟨And.right,fun h => ⟨True.intro,h⟩⟩ (atWorld 0)) (atWorld 1))

theorem three_expansion : SAT example2 3 := by
  let w : Val Nat := fun i p => p < i
  have m : eval w (tr 3 l1 1) := ⟨Nat.zero_lt_succ 0,Nat.lt_irrefl 1⟩
  have t : eval w (tr 3 l2 2) := ⟨Nat.zero_lt_succ 1,Nat.lt_succ_self 1⟩
  have z : eval w (tr 3 l0 0) := Nat.not_lt_zero _
  have a : eval w (tr 3 body 0) := Or.inl (Or.inr ⟨z,Or.inl (Or.inr m)⟩)
  have b : eval w (tr 3 body 1) := Or.inr ⟨m,Or.inr t⟩
  have c : eval w (tr 3 body 2) := Or.inl (Or.inl t)
  exact ⟨w,z,⟨⟨True.intro,a⟩,b⟩,c⟩

theorem theorem2_fails :
    Sat example2 ∧ AtSize example2 3 ∧ SAT example2 3 ∧
    ¬ SAT example2 (dd example2 + 1) := by
  refine ⟨⟨_,_,_,model⟩,⟨_,_,model⟩,three_expansion,?_⟩
  rintro ⟨w,h⟩
  exact contradiction _ _ _ _ ((expansion_iff w).mp h)

/-- De Lima's 2019 HDR, §7.2.2, Theorem 7.4 (print p. 126), uses
dd without the extra root. Its Definition 7.1 expands worlds 1 through n.
That variant also fails on this constant-free example. -/
theorem no_extra_root_fails : Sat example2 ∧ ¬ SAT example2 (dd example2) := by
  refine ⟨⟨_,_,_,model⟩,?_⟩
  rintro ⟨w,h⟩
  have negp : ¬ w 0 0 := h.1
  have clause₁ : eval w (tr 1 body 0) := h.2.2
  rcases clause₁ with ((t|f)|s)
  · exact negp t.1
  · exact Or.elim f.2 False.elim (fun m => negp m.1)
  · exact negp s.1.1

/-- Removing the empty conjunctions in the generated chain gives the
constant-free formula above, with the same truth at each world. -/
theorem chain_iff {W : Type} (v : Val W) (x : W) :
    holds v (chain 2) x ↔ holds v example2 x := by
  have a (y : W) : holds v (label 2 0) y ↔ holds v l0 y :=
    ⟨And.right,fun p => ⟨True.intro,p⟩⟩
  have b (y : W) : holds v (label 2 1) y ↔ holds v l1 y :=
    and_congr ⟨And.right,fun p => ⟨True.intro,p⟩⟩ Iff.rfl
  have c (y : W) : holds v (label 2 2) y ↔ holds v l2 y :=
    and_congr ⟨And.right,fun p => ⟨True.intro,p⟩⟩ Iff.rfl
  have aux (y : W) : holds v (steps 2 2) y ↔ holds v body y :=
    or_congr (or_congr (c y) (and_congr (a y) (exists_congr b)))
      (and_congr (b y) (exists_congr c))
  exact and_congr (a x) (forall_congr' aux)

/-- An equivalent formula evaluated at modal depth one. -/
def flat := both l0 (both (dia l1) (dia l2))

theorem flat_stats : depth flat = 1 ∧ diamonds flat = 2 ∧ dd flat = 2 :=
  ⟨rfl,rfl,rfl⟩

/-- Both diamonds are forced, even when truth values are arbitrary
propositions and a general case split on atomic truth is unavailable. -/
theorem flat_of_nested {W : Type} (v : Val W) (x : W) (h : holds v example2 x) :
    holds v flat x := by
  obtain ⟨np,all⟩ := h
  have mid : ∃ y, holds v l1 y := by
    rcases all x with ((e|f)|g)
    · exact False.elim (np e.1)
    · exact f.2
    · exact False.elim (np g.1.1)
  refine ⟨np,mid,?_⟩
  obtain ⟨y,p,nq⟩ := mid
  rcases all y with ((e|f)|g)
  · exact False.elim (nq e.2)
  · exact False.elim (f.1 p)
  · exact g.2

/-- For the reverse direction the labels exhaust the possible values
of p and q. Use Boolean valuations to make this bivalence explicit. -/
theorem flat_iff {W : Type} (v : W → Nat → Bool) (x : W) :
    holds (fun i a => v i a = true) example2 x ↔
    holds (fun i a => v i a = true) flat x := by
  refine ⟨flat_of_nested _ x,?_⟩
  rintro ⟨np,mid,last⟩
  refine ⟨np,fun i => ?_⟩
  by_cases p : v i 0 = true
  · by_cases q : v i 1 = true
    · exact Or.inl (Or.inl ⟨p,q⟩)
    · exact Or.inr ⟨⟨p,q⟩,last⟩
  · exact Or.inl (Or.inr ⟨p,mid⟩)

end Foundations.S5Review
