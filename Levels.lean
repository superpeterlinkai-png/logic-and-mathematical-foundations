import Tableau
import Cuts
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Levels
open Agency Elim Tableau Polynomial Support Coverage Cuts
attribute [local instance] Enum.allDec Enum.someDec Search.decReach

variable {S J K : Type} (c : Cells S) (R : S → S → Prop) (pass : J → S → Prop)
def Live (x : S) := ∃ P, P x ∧ c.Whole P ∧ ∀ y, P y → Works R pass P y

theorem monotone {R T : S → S → Prop} (sub : ∀ u v, R u v → T u v) (x : S) :
    Live c R pass x → Live c T pass x := by
  rintro ⟨P,h,w,b⟩
  have up : ∀ u v, Within R P u v → Within T P u v :=
    fun u v e => ⟨e.1,e.2.1,sub u v e.2.2⟩
  refine ⟨P,h,w,fun y hy => ?_⟩
  obtain ⟨⟨z,e⟩,g⟩ := b y hy
  exact ⟨⟨z,up y z e⟩,fun j => reach_mono up (g j)⟩

theorem fair (lift : c.Lifts R) (jobs : List J) (all : ∀ j, j ∈ jobs)
    (x : S) (h : Live c R pass x) :
    ∃ g : Nat → S, g 0=x ∧ (∀ n, R (g n) (g (n+1))) ∧ Fair pass g := by
  obtain ⟨P,hx,ok⟩ := h
  let D := livePaths c R pass lift jobs all P ((supported_iff ..).mpr ok)
  obtain ⟨p,r⟩ := D.at_zero ⟨x,hx⟩
  exact ⟨fun i => (p.atTime i).val,congrArg Subtype.val r,p.step,p.fair⟩

section
variable [Enum S] [DecidableEq S] [Enum J] [DecidableRel c.same] [DecidableRel R]
  [∀ j, DecidablePred (pass j)]
local instance withinD (P : S → Prop) [DecidablePred P] (x y : S) :
    Decidable (Within R P x y) := by unfold Within;infer_instance

local instance worksD (P : S → Prop) [DecidablePred P] (x : S) :
    Decidable (Works R pass P x) := by unfold Works;infer_instance

local instance pruneD (P : S → Prop) [DecidablePred P] (x : S) :
    Decidable (Prune c R pass P x) := by unfold Prune;infer_instance

def iterate : Nat → List S
  | 0 => Enum.vals
  | n+1 =>
    let prev := iterate n
    Search.scan (Prune c R pass (fun x => x ∈ prev))

theorem stage_eq (n : Nat) (x : S) : x ∈ iterate c R pass n ↔ Stage c R pass n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => True.intro,fun _ => Enum.all _⟩
  | succ n ih =>
    have eq : (fun y => y ∈ iterate c R pass n) = Stage c R pass n := funext fun y => propext (ih y)
    rw [iterate,Search.scan_iff,eq];exact Iff.rfl

theorem rounds_eq (x : S) :
    x ∈ iterate c R pass (Enum.vals (A:=S)).length ↔ Live c R pass x := by
  rw [stage_eq]
  apply survivor_iff
  obtain ⟨k,le,good⟩ := finite_stop c R pass Enum.vals Enum.all
  generalize (Enum.vals (A:=S)).length = n at le ⊢
  induction le with
  | refl => exact good
  | step _ ih => exact prune_mono _ _ _ ih
end

variable [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K] [DecidableEq K]
local infix:50 " ≼ " => Below
variable (r : S → S → K) {t d : K}
def graph (t : K) := c.MaxEdge (fun x y => t ≼ r x y)

theorem weaker {a b : K} (ab : a ≼ b) (x y : S) (e : graph c r b x y) :
    graph c r a x y := by
  refine ⟨Support.next ab e.1,fun z h => ?_⟩
  obtain ⟨w,m,f⟩ := e.2 z h
  exact ⟨w,m,Support.next ab f⟩

section
variable [Enum S] [DecidableEq S] [Enum J] [DecidableRel c.same] [DecidableRel c.joint]
  [∀ j, DecidablePred (pass j)] [Enum K]

local instance graphD (a : K) (x y : S) : Decidable (graph c r a x y) := by
  unfold graph Cells.MaxEdge Below;infer_instance

def score (x : S) := combine Enum.vals
  (fun a => x ∈ iterate c (graph c r a) pass (Enum.vals (A:=S)).length)

theorem score_iff (o : Ordered K) (p : Prime t) (x : S) :
    t ≼ score c pass r x ↔ Live c (graph c r t) pass x := by
  unfold score
  rw [combine_iff o Enum.all _ p,rounds_eq]
  intro b l h
  exact (rounds_eq ..).mpr (monotone c pass (weaker c r l) x ((rounds_eq ..).mp h))

theorem history (o : Ordered K) (p : Prime t) (x : S) (h : t ≼ score c pass r x) :
    ∃ g : Nat → S, g 0=x ∧ (∀ n, t ≼ r (g n) (g (n+1))) ∧ Fair pass g := by
  obtain ⟨g,b,e,a⟩ := fair c (graph c r t) pass (c.max_lifts _) Enum.vals Enum.all x
    ((score_iff c pass r o p x).mp h)
  exact ⟨g,b,fun n => (e n).1,a⟩

theorem trim_live (o : Ordered K) (top : Top K) (fl : Floor d) (p : Prime t)
    (xs ys : S → List S) (row : ∀ x w, w ∈ xs x ↔ c.joint x w)
    (col : ∀ y z, z ∈ ys y ↔ c.same y z) (x : S) :
    t ≼ score c pass r x ↔
      Live c (fun u v => t ≼ trim d (xs u) (ys v) r u v) pass x := by
  rw [score_iff c pass r o p]
  have eq : (fun u v => t ≼ trim d (xs u) (ys v) r u v) = graph c r t :=
    funext fun u => funext fun v => propext (cut_D4 o top fl p c r u v _ _ (row u) (col v))
  rw [eq]

theorem dominates (o : Ordered K) (top : Top K) (fl : Floor d)
    (r' : S → S → K) (x : S) :
    score c pass r x ≼ score c pass r' x ↔
      ∀ a, Prime a → Live c (graph c r a) pass x → Live c (graph c r' a) pass x := by
  rw [byCuts o top fl Enum.vals Enum.all]
  exact forall_congr' (fun a => forall_congr' fun p =>
    imp_congr (score_iff c pass r o p x) (score_iff c pass r' o p x))
end

-- This wrapper uses no choice of infinitely many histories.
theorem tableau_iff {I : Type} [DecidableEq I] [Enum I] (u : Holders I) (f : Formula I) :
    Sat f ↔ ∃ x : Point u f, Live (cells u f) (edge u f) Tableau.pass x ∧ readBit x.val.2 f := by
  have e : Sat f ↔ run u f = true := ⟨complete u,sound⟩
  rw [e,run_iff]
  exact exists_congr fun x => and_congr (survivor_iff _ _ _ (stable u f) x) Iff.rfl
/-- Two states in one moment and one joint class suffice for the converse. -/
def together : Cells Bool where
  same := fun _ _ => True
  joint := fun _ _ => True
  eqM := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  eqG := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  refines := fun _ => trivial

def done : Bool → Bool → Prop := fun _ _ => True

theorem pair_live {a b u : K} (l : u ≼ t) (e : u ≼ a ∨ u ≼ b) :
    Live together (graph together (testPair t a b) u) done false := by
  refine ⟨fun _ => True,trivial,fun _ _ => trivial,fun y _ => ⟨⟨false,trivial,trivial,l,?_⟩,?_⟩⟩
  · intro z _
    cases z
    · exact ⟨false,trivial,l⟩
    · rcases e with h|h
      · exact ⟨false,trivial,h⟩
      · exact ⟨true,trivial,h⟩
  · exact fun _ => .hit trivial

local instance sameB : DecidableRel together.same := fun _ _ => isTrue trivial
local instance jointB : DecidableRel together.joint := fun _ _ => isTrue trivial
local instance doneB (j : Bool) : DecidablePred (done j) := fun _ => isTrue trivial

variable [Enum K]

attribute [local instance] graphD

theorem contributed {a b u : K} (l : u ≼ t) (e : u ≼ a ∨ u ≼ b) :
    u ≼ score together done (testPair t a b) false := by
  let w := testPair t a b
  let ok := fun z => false ∈ iterate together (graph together w z) done (Enum.vals (A:=Bool)).length
  have h : ok u := (rounds_eq ..).mpr (pair_live l e)
  have z := total_part (fun v => if ok v then v else (0:K)) Enum.vals u (Enum.all u)
  change (if ok u then u else 0) ≼ _ at z
  rw [if_pos h] at z
  exact z

theorem detects_prime (o : Ordered K) (top : Top K) (fl : Floor d) (nz : t ≠ 0) :
    (∀ a b, t ≼ score together done (testPair t a b) false →
      Live together (graph together (testPair t a b) t) done false) ↔ Prime t := by
  refine ⟨fun correct => ⟨nz,fun a b h => ?_⟩,fun pr a b => (score_iff _ _ _ o pr _).mp⟩
  have sa : gate d a t ≼ t := by rw [gateComm];exact gateLeft top fl _ _
  have sb : gate d b t ≼ t := by rw [gateComm];exact gateLeft top fl _ _
  have reach : t ≼ score together done (testPair t a b) false := by
    have pa : gate d a t ≼ score together done (testPair t a b) false :=
      contributed sa (.inl (gateLeft top fl _ _))
    have pb : gate d b t ≼ score together done (testPair t a b) false :=
      contributed sb (.inr (gateLeft top fl _ _))
    have g := joinLe top pa pb
    rwa [← gateDist top o,gateFull top fl o _ _ h] at g
  obtain ⟨_,hi,_,works⟩ := correct a b reach
  obtain ⟨_,_,_,_,q⟩ := (works false hi).1
  obtain ⟨z,_,e⟩ := q true trivial
  cases z
  · exact .inl e
  · exact .inr e
/-- Even the 2-by-2 test family attains its aggregate on every nonzero
    instance exactly when the natural order is total. -/
theorem attainment_iff (o : Ordered K) (top : Top K) :
    (∀ t a b : K, let r := testPair t a b
                  let v := score together done r false
                  v ≠ 0 → Live together (graph together r v) done false) ↔
    ∀ a b : K, a ≼ b ∨ b ≼ a := by
  constructor
  · intro att a b
    let v := score together done (testPair (a+b) a b) false
    have l : a ≼ v := contributed (part a b) (.inl (self _))
    have u : b ≼ v := contributed (by rw [Polynomial.Rig.plus];exact part _ _) (.inr (self _))
    by_cases z : v=0
    · left;exact Support.next l (by rw [z];exact le0 _)
    obtain ⟨_,hi,_,works⟩ := att (a+b) a b z
    obtain ⟨_,_,_,_,q⟩ := (works false hi).1
    obtain ⟨w,_,e⟩ := q true trivial
    cases w
    · exact .inr (Support.next u e)
    · exact .inl (Support.next l e)
  · intro ord t a b r v nz
    have p : Prime v := by
      refine ⟨nz,fun x y e => ?_⟩
      rcases ord x y with l|l
      · exact .inr (Support.next e (joinLe top l (self _)))
      · exact .inl (Support.next e (joinLe top (self _) l))
    exact (score_iff _ _ _ o p _).mp (self _)

theorem attain {T U : Type} [Enum T] [Enum U] [DecidableEq T]
    (c : Cells T) [DecidableRel c.same] [DecidableRel c.joint]
    (pass : U → T → Prop) [∀ j, DecidablePred (pass j)] (r : T → T → K)
    (o : Ordered K) (top : Top K) (ord : ∀ a b : K, a ≼ b ∨ b ≼ a)
    (x : T) (nz : score c pass r x ≠ 0) :
    Live c (graph c r (score c pass r x)) pass x ∧
      ∀ u, Live c (graph c r u) pass x → u ≼ score c pass r x := by
  have pr : ∀ u : K, u ≠ 0 → Prime u := by
    intro u g
    refine ⟨g,fun a b e => ?_⟩
    rcases ord a b with l|l
    · exact .inr (Support.next e (joinLe top l (self _)))
    · exact .inl (Support.next e (joinLe top (self _) l))
  refine ⟨(score_iff _ _ _ o (pr _ nz) _).mp (self _),fun u h => ?_⟩
  by_cases z : u=0
  · rw [z]; exact le0 _
  · exact (score_iff _ _ _ o (pr _ z) _).mpr h
end Foundations.Levels
