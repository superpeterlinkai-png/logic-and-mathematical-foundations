import ThreeProbeCover
import ThreeUniversal
/-!
# Finite observations cannot recognize universality for the three-box fragment

Fix a finite list of arbitrary pure history formulas. The binary frame U supports
every satisfiable formula with at most three boxes. On a second binary frame
some satisfiable one-letter, depth-two, three-box formula fails under every
valuation. Yet the two frames realize exactly the same truth vectors for the
given list, with a common valuation inside each vector.

* ThreeProbeDemand forces n+1 names on a single departing ray.
* ThreeProbeChoice finds a later offshoot with few incoming witnesses and
  the same entry types as an earlier one.
* ThreeProbeFrame, ThreeProbeJoin and ThreeProbeSplice transplant the earlier
  offshoot, including its future, and keep all required pasts.
* ThreeProbeCover maps U onto the resulting frame, preserving the full
  equivalence relation at each time in both directions.
* ThreeUniversal supplies the original binary frame and its universality.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.ThreeProbe
open Recall Recall.BForm BinaryTree FoundationsCheck Layers Classical
open ThreeStore (Name U mem)
variable {H : Type} {s : Slice H} {h : H} {P : List BForm}

abbrev Vector (P : List BForm) := Fin P.length → Bool

noncomputable def vector (P : List BForm) (s : Slice H) (h : H) (v : Val H) : Vector P :=
  fun j => decide (dst s v (P.get j) 0 h)

theorem read_vector {K : Type} {r : Slice K} {o : K} {v : Val H} {w : Val K} :
    vector P s h v=vector P r o w ↔ ∀ a ∈ P, (dst s v a 0 h ↔ dst r w a 0 o) := by
  constructor
  · intro e a b
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
    have d := Bool.eq_iff_iff.mp (congrFun e i)
    simp only [vector,decide_eq_true_eq] at d
    exact d
  intro e
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [vector,decide_eq_true_eq]
  exact e _ (List.get_mem P i.val i.isLt)

/-- One valuation per realizable truth vector suffices. This is a finite
    observation list even though neither the histories nor the valuations
    form a finite set. -/
theorem representatives (P : List BForm) (s : Slice H) (h : H) :
    ∃ l : Tests H, ∀ v, ∃ w, vector P s h v=vector P s h w ∧ ∀ a ∈ P, Knows l w a := by
  let choose : Vector P → Val H := fun q =>
    if e : ∃ w, vector P s h w=q then e.choose else fun _ _ _ => False
  let form := fun a => (parts a)
  let L : Tests H := Tableau.Enum.cross (fun a q => (a,choose q)) (P.map form).join Tableau.Enum.vals
  refine ⟨L,fun v => ⟨choose (vector P s h v),?_,fun a m b p => ?_⟩⟩
  · have e : ∃ w, vector P s h w=vector P s h v := ⟨v,rfl⟩
    simp only [choose,dif_pos e]
    exact e.choose_spec.symm
  · exact Tableau.Enum.cross_mem (fun a q => (a,choose q))
      (stack_mem (w:=parts a) (List.mem_map.mpr ⟨a,m,rfl⟩) p) (Tableau.Enum.all _)

def Realizes (s : Slice H) (h : H) (P : List BForm) (q : Vector P) :=
  ∃ v, vector P s h v=q

/-- The original frame realizes all three-box satisfiabilities. Its chosen
    finite observations are also possible on a frame refuting demand n.
    In the reverse direction every valuation transports for all formulas. -/
theorem comparison (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Binary r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      (∀ v, ∃ w, vector P U origin v=vector P r o w) ∧
      (∀ w, ∃ v, ∀ a, dst U v a 0 origin ↔ dst r w a 0 o) := by
  obtain ⟨l,a⟩ := representatives P U origin
  obtain ⟨k,n,b,_,e,d,g,z⟩ := cut l mem origin (fun i => ⟨_,ThreeStore.limit i⟩)
  obtain ⟨f,p⟩ := assign mem g z
  obtain ⟨j,bw⟩ := pullback e d
  have m := graft_mem mem origin k n l.length
  have y := graft_binary mem ThreeStore.binary origin k n l.length
  have h := graft_bound mem e n l.length
  refine ⟨_,_,_,n,m,y,?_,?_,fun w => ⟨j w,bw w⟩⟩
  · rintro ⟨v,u⟩
    obtain ⟨x,c,l,r⟩ := one_ray m y u
    obtain ⟨w,t⟩ := h
    exact Nat.not_le_of_lt d (LinearSplit.limit_of_injection (fun i => w (x i))
      (fun i j q => r i j (t _ _ (c i) (c j) (l i j) q)))
  · intro v
    obtain ⟨w,q,a⟩ := a v
    exact ⟨splice w f,q.trans (read_vector.mpr (fun x z => (keep_root p (a x z)).symm))⟩

theorem profile_gap (P : List BForm) :
    ∃ (K : Type) (r : Slice K) (o : K) (n : Nat),
      Memory r ∧ Binary r ∧ (¬∃ v, dst r v (demand n) 0 o) ∧
      Realizes U origin P=Realizes r o P := by
  obtain ⟨K,r,o,n,m,y,d,f,b⟩ := comparison P
  refine ⟨K,r,o,n,m,y,d,?_⟩
  funext q
  apply propext
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,e⟩ := f v
    exact ⟨w,e.symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,e⟩ := b w
    exact ⟨v,read_vector.mpr (fun a _ => e a)⟩

/-- The negative result allows arbitrary tests, arbitrary Boolean decisions
    about their outcomes and arbitrary shared-valuation sublists. -/
theorem indistinguishable (P : List BForm) :
    Universal U origin ∧ ∃ (K : Type) (r : Slice K) (o : K),
      Memory r ∧ Binary r ∧ ¬Universal r o ∧ Realizes U origin P=Realizes r o P := by
  obtain ⟨K,r,o,n,m,y,d,e⟩ := profile_gap P
  exact ⟨ThreeStore.universal,K,r,o,m,y,
    fun t => d (t _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)),e⟩

theorem not_testable (P : List BForm) (decideFrame : (Vector P → Prop) → Prop) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (Universal r o ↔ decideFrame (Realizes r o P))) := by
  intro claim
  obtain ⟨a,K,r,o,m,y,d,q⟩ := indistinguishable P
  have yes := (claim U origin mem ThreeStore.binary).mp a
  rw [q] at yes
  exact d ((claim r o m y).mpr yes)

theorem shares_iff {K : Type} {r : Slice K} {o : K}
    (z : Realizes s h P=Realizes r o P) {L : List BForm} (p : ∀ a ∈ L, a ∈ P) :
    Shares s h L ↔ Shares r o L := by
  have fw {A B : Type} {s : Slice A} {r : Slice B} {x : A} {y : B}
      (e : Realizes s x P=Realizes r y P) : Shares s x L → Shares r y L := by
    rintro ⟨v,g⟩
    have d : Realizes r y P (vector P s x v) := e ▸ (show Realizes s x P _ from ⟨v,rfl⟩)
    obtain ⟨w,t⟩ := d
    exact ⟨w,fun a b => (read_vector.mp t a (p a b)).mpr (g a b)⟩
  exact ⟨fw z,fw z.symm⟩

theorem no_finite (P : List BForm) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → (Universal r o ↔ Pass r o P)) := by
  intro claim
  obtain ⟨a,K,r,o,m,_,d,q⟩ := indistinguishable P
  have test := (claim U origin mem).mp a
  apply d
  apply (claim r o m).mpr
  intro f z
  obtain ⟨v,g⟩ := test f z
  have t : Realizes r o P (vector P U origin v) := q ▸ (show Realizes U origin P _ from ⟨v,rfl⟩)
  obtain ⟨w,e⟩ := t
  exact ⟨w,(read_vector.mp e f z).mpr g⟩

/-- A query reveals the entire set of truth vectors, not just one yes/no
    satisfiability answer. A strategy can use the complete earlier record and
    may run without ever accepting. -/
abbrev Oracle := (P : List BForm) → Vector P → Prop
abbrev Record := List ((P : List BForm) × (Vector P → Prop))
abbrev Strategy := Record → Option (List BForm)

inductive Accepts (plan : Strategy) (obs : Oracle) : Record → Prop
  | done {xs} : plan xs=none → Accepts plan obs xs
  | ask {xs P} : plan xs=some P → Accepts plan obs (⟨P,obs P⟩::xs) → Accepts plan obs xs

theorem finite_run {plan : Strategy} {obs : Oracle} {xs : Record} (e : Accepts plan obs xs) :
    ∃ L : List (List BForm), ∀ obs' : Oracle,
      (∀ p ∈ L, obs p=obs' p) → Accepts plan obs' xs := by
  induction e with
  | done e => exact ⟨[],fun _ _ => .done e⟩
  | @ask xs p u _ ih =>
    obtain ⟨L,d⟩ := ih
    refine ⟨p::L,fun y a => .ask u ?_⟩
    rw [←a p (.head _)]
    exact d y (fun q h => a q (.tail _ h))

theorem subvector {K : Type} {r : Slice K} {o : K}
    (z : Realizes s h P=Realizes r o P) {L : List BForm} (p : ∀ a ∈ L, a ∈ P) :
    Realizes s h L=Realizes r o L := by
  have fw {A B : Type} {s : Slice A} {r : Slice B} {x : A} {y : B}
      (e : Realizes s x P=Realizes r y P) (q : Vector L) :
      Realizes s x L q → Realizes r y L q := by
    rintro ⟨v,rfl⟩
    have d : Realizes r y P (vector P s x v) := e ▸ (show Realizes s x P _ from ⟨v,rfl⟩)
    obtain ⟨w,t⟩ := d
    exact ⟨w,read_vector.mpr (fun a b => read_vector.mp t a (p a b))⟩
  exact funext fun q => propext ⟨fw z q,fw z.symm q⟩

/-- The obstruction uses only a positive instance at U and the necessity of
    each member of the demand family. All intermediate frame properties inherit it. -/
theorem no_adaptive_between
    (F : {K : Type} → Slice K → K → Prop)
    (onU : F U origin)
    (needed : ∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r → F r o →
      ∀ n, ∃ v, dst r v (demand n) 0 o) (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (F r o ↔ Accepts plan (Realizes r o) [])) := by
  intro claim
  obtain ⟨L,d⟩ := finite_run ((claim U origin mem ThreeStore.binary).mp onU)
  obtain ⟨K,r,o,n,m,b,e,g⟩ := profile_gap L.join
  have a := (claim r o m b).mpr (d (Realizes r o) (fun _ u => subvector g (fun _ p => stack_mem u p)))
  exact e (needed r o m b a n)

/-- Even accepting just the universal instances by some finite run per
    instance is impossible. No termination assumption is made on failures. -/
theorem no_adaptive (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (Universal r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_between (@Universal) ThreeStore.universal
    (fun _ _ _ _ a n => a _ (Nat.le_of_eq (demand_shape n).1) (demand_sat n)) plan

def Handles (F : BForm → Prop) (s : Slice H) (h : H) :=
  ∀ a, F a → FibExt.Sat a → ∃ v, dst s v a 0 h

def OneLetterThree (a : BForm) :=
  (scopes a).length=3 ∧ Encoding.depth a=2 ∧ BitSyntax.extent a=1

/-- The lower end can be as small as the explicit family demand. The upper
    end permits all three-box formulas, with arbitrary depth and alphabet. -/
theorem no_adaptive_fragment (F : BForm → Prop)
    (small : ∀ n, F (demand n)) (large : ∀ a, F a → (scopes a).length≤3)
    (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (Handles F r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_between (fun {_} r o => Handles F r o)
    (fun a b => ThreeStore.universal a (large a b))
    (fun _ _ _ _ a n => a _ (small n) (demand_sat n)) plan

theorem no_adaptive_one_letter (plan : Strategy) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (Handles OneLetterThree r o ↔ Accepts plan (Realizes r o) [])) :=
  no_adaptive_fragment OneLetterThree demand_shape (fun _ e => Nat.le_of_eq e.1) plan

theorem not_testable_fragment (F : BForm → Prop)
    (small : ∀ n, F (demand n)) (large : ∀ a, F a → (scopes a).length≤3)
    (P : List BForm) (decideFrame : (Vector P → Prop) → Prop) :
    ¬ (∀ {K : Type} (r : Slice K) (o : K), Memory r → Binary r →
      (Handles F r o ↔ decideFrame (Realizes r o P))) := by
  intro claim
  obtain ⟨K,r,o,n,m,b,e,g⟩ := profile_gap P
  have yes := (claim U origin mem ThreeStore.binary).mp
    (fun a z => ThreeStore.universal a (large a z))
  rw [g] at yes
  exact e ((claim r o m b).mpr yes _ (small n) (demand_sat n))

end Foundations.ThreeProbe