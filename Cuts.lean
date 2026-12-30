import Coverage
set_option autoImplicit false
namespace Foundations.Cuts
open Polynomial Polynomial.Rig Support Coverage
variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K] [DecidableEq K]
local infix:50 " ≼ " => Below
variable {d x y t : K}

-- A minimum is not needed. The list may have repeated entries.
theorem descend (p : K → Prop) (xs : List K) (x : K) (h : p x) :
    ∃ t, p t ∧ t ≼ x ∧ ∀ a ∈ xs, p a → a ≼ t → t ≼ a := by
  induction xs generalizing x with
  | nil => exact ⟨x,h,self _,by simp⟩
  | cons a xs ih =>
    by_cases b : p a ∧ a ≼ x
    · obtain ⟨t,w,l,g⟩ := ih a b.1
      refine ⟨t,w,Support.next l b.2,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | m
      · subst z; exact fun _ _ => l
      · exact g z m
    · obtain ⟨t,w,l,g⟩ := ih x h
      refine ⟨t,w,l,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | m
      · subst z; exact fun u r => False.elim (b ⟨u,Support.next r l⟩)
      · exact g z m

theorem separates (o : Ordered K) (top : Top K) (fl : Floor d)
    (xs : List K) (all : ∀ z, z ∈ xs) (n : ¬x ≼ y) :
    ∃ t, Prime t ∧ t ≼ x ∧ ¬t ≼ y := by
  obtain ⟨t,b,l,minimal⟩ := descend (fun z => ¬z ≼ y) xs x n
  refine ⟨t,⟨fun e => b (e.symm ▸ le0 y),?_⟩,l,b⟩
  intro a c q
  have test : ∀ z, ¬t ≼ z → gate d z t ≼ y := by
    intro z m
    apply Classical.byContradiction
    intro u
    have r : gate d z t ≼ t := by rw [gateComm];exact gateLeft top fl _ _
    exact m (Support.next (minimal _ (all _) u r) (gateLeft top fl _ _))
  by_cases e : t ≼ a
  · exact .inl e
  by_cases g : t ≼ c
  · exact .inr g
  apply False.elim
  apply b
  rw [← gateFull top fl o _ _ q,gateDist top o]
  exact joinLe top (test a e) (test c g)

theorem byCuts (o : Ordered K) (top : Top K) (fl : Floor d)
    (xs : List K) (all : ∀ z, z ∈ xs) :
    x ≼ y ↔ ∀ t, Prime t → t ≼ x → t ≼ y := by
  refine ⟨fun e _ _ p => Support.next p e,fun h => ?_⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨a,p,l,r⟩ := separates o top fl xs all n
  exact r (h a p l)

def combine (xs : List K) (p : K → Prop) [DecidablePred p] :=
  total (fun t => if p t then t else 0) xs

theorem combine_iff (o : Ordered K) {xs : List K} (all : ∀ z, z ∈ xs)
    (p : K → Prop) [DecidablePred p] (pr : Prime t)
    (down : ∀ a, t ≼ a → p a → p t) : t ≼ combine xs p ↔ p t := by
  rw [combine,cutTotal o pr]
  constructor
  · rintro ⟨a,_,h⟩
    by_cases r : p a
    · rw [if_pos r] at h; exact down a h r
    · rw [if_neg r] at h;exact False.elim (pr.proper (o _ _ h (le0 _)))
  · intro h
    exact ⟨t,all _,by rw [if_pos h];exact self _⟩

-- The two-column test also gives the converse to the prime-cut lemma.
def testPair (t a b : K) : Matrix Bool Bool K :=
  fun i j => if j then (if i then b else a) else t

def Reads (d t : K) : Prop :=
  ∀ (a b : K), t ≼ trim d [false,true] [false,true] (testPair t a b) false false →
    t ≼ a ∨ t ≼ b

theorem reads_iff (o : Ordered K) (top : Top K) (fl : Floor d) (nz : t ≠ 0) :
    Reads d t ↔ Prime t := by
  constructor
  · intro h
    refine ⟨nz,fun a b v => h a b ?_⟩
    refine lowerBound top fl o (self _) (cap_greatest o top fl _ _ _ _ ?_)
    intro j
    cases j
    · simp [mass,total,testPair,az,addId top];exact self _
    · simpa [mass,total,testPair,az] using v
  · intro q a b h
    have g := (cutTrim o top fl q [false,true] [false,true]
      (by intro j;cases j <;> simp) (testPair t a b) false false).mp h
    obtain ⟨w,_,u⟩ := g.2 true
    cases w
    · exact .inl u
    · exact .inr u

/-- Every prime is indispensable, even if general threshold tests are allowed.
    The list may contain all other elements of K, prime or otherwise. -/
theorem indispensable (o : Ordered K) (p : Prime t) (tests : List K)
    (reflects : ∀ a b : K, (∀ u ∈ tests, u ≼ a → u ≼ b) → a ≼ b) :
    t ∈ tests := by
  letI := Classical.propDecidable
  apply Classical.byContradiction
  intro miss
  let f : K → K := fun a => if a ≼ t then a else 0
  have h : t ≼ total f tests := by
    apply reflects
    intro a m e
    have l := total_part f tests a m
    simpa [f,e] using l
  obtain ⟨a,m,u⟩ := (cutTotal o p tests f).mp h
  by_cases l : a ≼ t
  · have v : t ≼ a := by simpa [f,l] using u
    exact miss ((o t a v l).symm ▸ m)
  · have v : t ≼ (0:K) := by simpa [f,l] using u
    exact p.proper (o _ _ v (le0 _))
end Foundations.Cuts
