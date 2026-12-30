import S5Review

/-!
# Reading condition 7 in the S5 tableau

AAAI 2017, p. 3866, prints a quantified s′ and ends condition 7 in s.
Proof step 4 allows another row. The authors' French text at JFPC 2017
ends condition 7 in s′ and retains the same Lemma 2 and Theorem 2.
https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf#page=3
https://www.afpc-asso.org/assets/actes/actes-JFPC-2017.pdf#page=70

The proof of the lower bound below uses the row conditions directly.
The semantic construction of a three-row tableau is separate.
-/

set_option autoImplicit false
namespace Foundations.S5Review

open Foundations.S5Degree Foundations.S5Degree.Formula

/-- Syntactic descendants, including the formula itself. The NNF
constructors neg and bot stand for negated atoms and negated truth. -/
inductive Sub (root : Formula) : Formula → Prop where
  | self : Sub root root
  | negated {i} : Sub root (neg i) → Sub root (pos i)
  | truth : Sub root bot → Sub root top
  | conjLeft {a b} : Sub root (both a b) → Sub root a
  | conjRight {a b} : Sub root (both a b) → Sub root b
  | disjLeft {a b} : Sub root (either a b) → Sub root a
  | disjRight {a b} : Sub root (either a b) → Sub root b
  | boxed {a} : Sub root (box a) → Sub root a
  | possible {a} : Sub root (dia a) → Sub root a

inductive Reading where
  | printed
  | witness

def Reading.place {I : Type} : Reading → I → I → I
  | .printed, i, _ => i
  | .witness, _, j => j

/-- The row index ranges over the whole nonempty set. The root is
the distinguished entry. Different indices describe different sets. -/
structure Tableau (mode : Reading) (a : Formula) (I : Type) where
  row : I → Formula → Prop
  root : I
  initial : row root a
  subset : ∀ {i b}, row i b → Sub a b
  distinct : ∀ i j, (∀ b, row i b ↔ row j b) → i = j
  noBot : ∀ i, ¬ row i bot
  positive : ∀ {i p}, row i (pos p) → ¬ row i (neg p)
  negative : ∀ {i p}, row i (neg p) → ¬ row i (pos p)
  bothIn : ∀ {i b c}, row i (both b c) → row i b ∧ row i c
  eitherIn : ∀ {i b c}, row i (either b c) → row i b ∨ row i c
  allIn : ∀ {i b}, row i (box b) → ∀ j, row j b
  someIn : ∀ {i b}, row i (dia b) → ∃ j, row (mode.place i j) b

variable {I : Type} {mode : Reading}

theorem everywhere (T : Tableau mode example2 I) (i : I) : T.row i body :=
  T.allIn (T.bothIn T.initial).2 i

theorem zero_in (T : Tableau mode example2 I) : T.row T.root l0 :=
  (T.bothIn T.initial).1

/-- The right alternative of the outer disjunction is impossible at
the root. In the remaining disjunction only the transition is possible. -/
theorem first_forced (T : Tableau mode example2 I) : T.row T.root first := by
  have h := T.negative (zero_in T)
  rcases T.eitherIn (everywhere T T.root) with g|g
  · rcases T.eitherIn g with f|f
    · exact False.elim (h (T.bothIn f).1)
    · exact f
  · exact False.elim (h (T.bothIn (T.bothIn g).1).1)

/-- At a row with the middle label the very same outer disjunction
requires its right alternative. -/
theorem second_forced (T : Tableau mode example2 I) (i : I) (m : T.row i l1) :
    T.row i second := by
  obtain ⟨p,nq⟩ := T.bothIn m
  rcases T.eitherIn (everywhere T i) with g|g
  · rcases T.eitherIn g with f|f
    · exact False.elim (T.negative nq (T.bothIn f).2)
    · exact False.elim (T.positive p (T.bothIn f).1)
  · exact g

/-- With the missing prime taken literally, the first existential
forces p at the root. This refutes the forward construction of Lemma 1. -/
theorem printed_impossible (T : Tableau .printed example2 I) : False := by
  obtain ⟨_,m⟩ := T.someIn (T.bothIn (first_forced T)).2
  exact T.negative (zero_in T) (T.bothIn m).1

theorem printed_lemma1_fails :
    Sat example2 ∧ ¬ ∃ I : Type, Nonempty (Tableau .printed example2 I) := by
  refine ⟨⟨_,_,_,model⟩,?_⟩
  rintro ⟨_,⟨T⟩⟩
  exact printed_impossible T

/-- Witness reading. The two different demands are forced even if
all useful rows are reused and the tableau is chosen to be minimal. -/
theorem witness_trace (T : Tableau .witness example2 I) :
    ∃ j k, T.row T.root first ∧ T.row j l1 ∧ T.row j second ∧ T.row k l2 ∧
      T.root ≠ j ∧ T.root ≠ k ∧ j ≠ k := by
  have r := first_forced T
  obtain ⟨j,m⟩ := T.someIn (T.bothIn r).2
  change T.row j l1 at m
  have s := second_forced T j m
  obtain ⟨k,t⟩ := T.someIn (T.bothIn s).2
  change T.row k l2 at t
  refine ⟨j,k,r,m,s,t,?_,?_,?_⟩
  · intro e
    subst j
    exact T.negative (zero_in T) (T.bothIn m).1
  · intro e
    subst k
    exact T.negative (zero_in T) (T.bothIn t).1
  · intro e
    subst k
    exact T.negative (T.bothIn m).2 (T.bothIn t).2

theorem witness_min {n : Nat} (T : Tableau .witness example2 (Fin n)) : 3 ≤ n := by
  obtain ⟨j,k,_,_,_,_,x,y,z⟩ := witness_trace T
  have a : T.root.val ≠ j.val := fun e => x (Fin.ext e)
  have b : T.root.val ≠ k.val := fun e => y (Fin.ext e)
  have c : j.val ≠ k.val := fun e => z (Fin.ext e)
  apply Nat.le_of_not_lt
  intro l
  have little (i : Fin n) : i.val = 0 ∨ i.val = 1 := by
    have lt : i.val < 2 := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l)
    match e : i.val with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | m+2 =>
      have bad := (congrArg (fun j => j < 2) e).mp lt
      exact False.elim (Nat.not_le_of_gt bad (Nat.le_add_left 2 m))
  rcases little T.root with g|g <;> rcases little j with d|d <;>
    rcases little k with f|f <;>
      first | exact a (g.trans d.symm) | exact b (g.trans f.symm) | exact c (d.trans f.symm)

/-- Select the true subformulas at each of the three displayed worlds. -/
def truthRow (i : Fin 3) (a : Formula) := Sub example2 a ∧ holds three a i

theorem truthRow_distinct (i j : Fin 3) (h : ∀ a, truthRow i a ↔ truthRow j a) :
    i = j := by
  have h₂ : Sub example2 l2 :=
    .disjLeft (.disjLeft (.boxed (.conjRight .self)))
  have same (p : Nat) (u : Sub example2 (pos p)) : p < i.val ↔ p < j.val :=
    ⟨fun q => ((h (pos p)).mp ⟨u,q⟩).2,fun q => ((h (pos p)).mpr ⟨u,q⟩).2⟩
  have a := same 0 (.conjLeft h₂)
  have b := same 1 (.conjRight h₂)
  rcases enum_three i with e|e|e <;> subst i <;>
    rcases enum_three j with e|e|e <;> subst j
  · rfl
  · exact False.elim (Nat.not_lt_zero _ (a.mpr (Nat.zero_lt_succ 0)))
  · exact False.elim (Nat.not_lt_zero _ (a.mpr (Nat.zero_lt_succ 1)))
  · exact False.elim (Nat.not_lt_zero _ (a.mp (Nat.zero_lt_succ 0)))
  · rfl
  · exact False.elim (Nat.lt_irrefl _ (b.mpr (Nat.lt_succ_self 1)))
  · exact False.elim (Nat.not_lt_zero _ (a.mp (Nat.zero_lt_succ 1)))
  · exact False.elim (Nat.lt_irrefl _ (b.mp (Nat.lt_succ_self 1)))
  · rfl

def threeRows : Tableau .witness example2 (Fin 3) where
  row := truthRow
  root := 0
  initial := ⟨.self,model⟩
  subset h := h.1
  distinct := truthRow_distinct
  noBot _ h := h.2
  positive p n := n.2 p.2
  negative n p := n.2 p.2
  bothIn h := ⟨⟨.conjLeft h.1,h.2.1⟩,⟨.conjRight h.1,h.2.2⟩⟩
  eitherIn h := Or.imp (fun p => ⟨.disjLeft h.1,p⟩) (fun p => ⟨.disjRight h.1,p⟩) h.2
  allIn h j := ⟨.boxed h.1,h.2 j⟩
  someIn h := by
    obtain ⟨j,d⟩ := h.2
    exact ⟨j,.possible h.1,d⟩

/-- Even the existential small-tableau reading of Lemma 2 fails. -/
theorem witness_lemma2_fails :
    Nonempty (Tableau .witness example2 (Fin 3)) ∧
    ¬ ∃ n, n ≤ dd example2 + 1 ∧ Nonempty (Tableau .witness example2 (Fin n)) := by
  refine ⟨⟨threeRows⟩,?_⟩
  rintro ⟨n,h,⟨T⟩⟩
  change n ≤ 2 at h
  exact Nat.not_succ_le_self 2 (Nat.le_trans (witness_min T) h)

/- Condition 7 without a prime collapses tableau existence to one-world
satisfiability for every NNF input. This identifies exactly what changes
if one reads the quantifier literally. -/

theorem singleton_sound {a : Formula} (T : Tableau .printed a I)
    (b : Formula) (h : T.row T.root b) (i : Fin 1) :
    holds (fun _ : Fin 1 => fun p => T.row T.root (pos p)) b i := by
  induction b generalizing i with
  | top => exact True.intro
  | bot => exact False.elim (T.noBot _ h)
  | pos _ => exact h
  | neg _ => exact T.negative h
  | both _ _ f g => exact ⟨f (T.bothIn h).1 i,g (T.bothIn h).2 i⟩
  | either _ _ f g => exact Or.imp (fun l => f l i) (fun r => g r i) (T.eitherIn h)
  | box _ f => exact fun j => f (T.allIn h T.root) j
  | dia _ f =>
    obtain ⟨_,p⟩ := T.someIn h
    exact ⟨i,f p i⟩

theorem one_index (i j : Fin 1) : i = j :=
  Fin.ext (Nat.le_antisymm
    (Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _))
    (Nat.le_trans (Nat.le_of_lt_succ j.isLt) (Nat.zero_le _)))

def singletonRows {a : Formula} (v : Val (Fin 1)) (x : Fin 1) (h : holds v a x) :
    Tableau .printed a (Fin 1) where
  row i b := Sub a b ∧ holds v b i
  root := x
  initial := ⟨.self,h⟩
  subset p := p.1
  distinct i j _ := one_index i j
  noBot _ p := p.2
  positive p n := n.2 p.2
  negative n p := n.2 p.2
  bothIn p := ⟨⟨.conjLeft p.1,p.2.1⟩,⟨.conjRight p.1,p.2.2⟩⟩
  eitherIn p := Or.imp (fun l => ⟨.disjLeft p.1,l⟩) (fun r => ⟨.disjRight p.1,r⟩) p.2
  allIn p j := ⟨.boxed p.1,p.2 j⟩
  someIn {i b} p := by
    obtain ⟨j,d⟩ := p.2
    have e := one_index j i
    subst j
    exact ⟨i,.possible p.1,d⟩

theorem printed_iff_one (a : Formula) :
    (∃ I : Type, Nonempty (Tableau .printed a I)) ↔ AtSize a 1 := by
  constructor
  · rintro ⟨_,⟨T⟩⟩
    exact ⟨_,_,singleton_sound T a T.initial 0⟩
  · rintro ⟨v,x,h⟩
    exact ⟨_,⟨singletonRows v x h⟩⟩

end Foundations.S5Review
