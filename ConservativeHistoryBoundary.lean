import ConservativeHistoryCountermodel
/-!
# How much the initial observation table can detect

The same equation at the distinguished point and over its whole initial
class gives different answers. A box after a next step requires still more
information. An example shows that the unguarded projection can miss a
new old-language consequence in that case.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory.Examples
open Recall Recall.BForm Blocks
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {P : Context}

def p := atom 0
def q := atom 1
def sameValue (a b : BForm) := conj (implies a b) (implies b a)
def here := conj (sameValue p q) (neg (box q))
def throughout := conj (box (sameValue p q)) (neg (box q))

theorem same_iff (s : Slice H) (v : Val H) (t : Nat) (h : H) :
    dst s v (sameValue p q) t h ↔ (v 0 t h ↔ v 1 t h) :=
  ⟨fun e => ⟨(imp ..).mp e.1,(imp ..).mp e.2⟩,
    fun e => ⟨(imp ..).mpr e.mp,(imp ..).mpr e.mpr⟩⟩

def flat : Slice Bool := fun _ _ _ => True
theorem flat_mem : Memory flat :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩

/-- The fresh atom can be given the value of p at the point and made false
    on a second copy, preserving all old truths including arbitrary U. -/
theorem here_conservative (o : Over old P) : Conservative old P (single here) := by
  intro a z
  refine ⟨?_,weaken⟩
  intro b H s h m v e
  let u : Val Bool := fun _ _ x => x=true ∧ v 0 0 h
  let w := merge old v u
  have d : dst (product s flat) w here 0 (h,true) := by
    refine ⟨(same_iff ..).mpr ⟨fun p => ⟨rfl,p⟩,fun p => p.2⟩,?_⟩
    intro j
    have k : False := Bool.false_ne_true (j (h,false) ⟨(m.eqv 0).refl _,trivial⟩).1
    exact k
  exact (left (s:=s) (v:=v) (u:=u) flat_mem z 0 (h,true)).mp
    (b _ _ (product_mem m flat_mem) w (join_iff.mpr
      ⟨fun _ k => (left flat_mem (o _ k) _ _).mpr (e _ k),single_iff.mpr d⟩))

theorem here_model (m : Memory s) (v : Val H) (h : H) :
    (∃ w, Agrees old v w ∧ dst s w here 0 h) ↔
    (v 0 0 h → ∃ y, s 0 h y ∧ y≠h) := by
  constructor
  · rintro ⟨w,e,d,k⟩ p
    have j := (same_iff ..).mp d
    have z := j.mp ((e 0 rfl 0 h).mp p)
    apply Classical.byContradiction
    intro q
    exact k fun y u => by
      have a : y=h := Classical.byContradiction fun r => q ⟨y,u,r⟩
      subst y
      exact z
  · intro d
    let w : Val H := fun i t y => if i=1 then y=h ∧ v 0 0 h else v i t y
    refine ⟨w,fun i k _ _ => by simp [w,of_decide_eq_true k],(same_iff ..).mpr
      ⟨fun p => ⟨rfl,p⟩,fun p => p.2⟩,?_⟩
    intro g
    by_cases b : v 0 0 h
    · obtain ⟨y,u,l⟩ := d b
      exact l (g y u).1
    · exact b (g h ((m.eqv 0).refl _)).2

theorem here_blocked : ¬ModelConservative old (single truth) (single here) := by
  let v : Val Unit := fun _ _ _ => True
  intro e
  obtain ⟨w,a,t⟩ := e linear () linear_mem v (single_iff.mpr (top linear v 0 ()))
  obtain ⟨y,_,d⟩ := (here_model linear_mem v ()).mp
    ⟨w,a,single_iff.mp (join_iff.mp t).2⟩ trivial
  exact d rfl

def copy (v : Val H) : Val H := fun i => if i=1 then v 0 else v i
theorem copy_agrees (v : Val H) : Agrees old v (copy v) := by
  intro i b t x
  have j : i≠1 := of_decide_eq_true b
  simp [copy,j]

theorem requires : Entails (join P (single throughout)) (neg (box p)) := by
  intro H s h _ v b t
  have z := single_iff.mp (join_iff.mp b).2
  exact z.2 fun x d => ((same_iff ..).mp (z.1 _ d)).mp (t x d)

/-- The exact new old-language requirement introduced by putting the
    equation under the box. -/
theorem throughout_iff (o : Over old P) :
    (Conservative old P (single throughout) ↔ Entails P (neg (box p))) ∧
    (ModelConservative old P (single throughout) ↔ Entails P (neg (box p))) := by
  have n : Conservative old P (single throughout) → Entails P (neg (box p)) :=
    fun e => (e (neg (box p)) rfl).mp (requires (P:=P))
  have s : Entails P (neg (box p)) → ModelConservative old P (single throughout) := by
    intro k H s h m v a
    refine ⟨copy v,copy_agrees v,join_iff.mpr
      ⟨fun _ z => (same_frame (copy_agrees v) (o _ z) _ _).mp (a _ z),single_iff.mpr ?_⟩⟩
    exact ⟨fun _ _ => (same_iff ..).mpr Iff.rfl,k s h m v a⟩
  exact ⟨⟨n,fun e => model_implies (s e)⟩,⟨fun e => n (model_implies e),s⟩⟩

/-- The new atom q is synchronized with p at time one on all initially
    accessible histories. The last conjunct tests the next class. -/
def future := conj (box (next (sameValue p q))) (next (box q))

theorem next_requires : Entails (join P (single future)) (next (box p)) := by
  intro H s h m v a y u
  have d := single_iff.mp (join_iff.mp a).2
  exact ((same_iff ..).mp (d.1 y (m.back 0 h y u))).mpr (d.2 y u)

theorem next_changes : ¬Conservative old (single (next p)) (single future) := by
  intro c
  have e : Entails (single (next p)) (next (box p)) :=
    (c (next (box p)) rfl).mp (next_requires (P:=single (next p)))
  let v : Val Bool := fun _ _ x => x=true
  exact Bool.false_ne_true (e flat true flat_mem v (single_iff.mpr rfl) false trivial)

/-- Separate all histories at step one while leaving every initial class
    unchanged. -/
def thin (s : Slice H) : Slice H
  | 0 => s 0
  | _+1 => Eq

theorem thin_mem (m : Memory s) : Memory (thin s) := by
  constructor
  · intro t
    cases t with
    | zero => exact m.eqv _
    | succ _ => exact ⟨Eq.refl,Eq.symm,Eq.trans⟩
  · intro t x y a
    change x=y at a
    subst y
    cases t with
    | zero => exact (m.eqv _).refl _
    | succ _ => rfl

theorem thin_future (b : dst s v (next p) 0 h) : dst (thin s) (copy v) future 0 h := by
  refine ⟨fun _ _ => (same_iff ..).mpr Iff.rfl,?_⟩
  intro y d
  change h=y at d
  subst y
  exact b

theorem unchanged_description (s : Slice H) (v : Val H) (h : H)
    (i : Nat) (f : BForm) : Match (observations i (columns old f)) s v h (thin s) (copy v) h := by
  have eq (x : H) : Match (columns old f) s v x (thin s) (copy v) x := by
    intro a e
    have k := columns_old old f a e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    rw [column_iff,column_iff]
    rw [column_uses] at k
    exact copy_agrees v _ k _ _
  exact (observations_iff i).mpr ⟨eq h,fun x b => ⟨x,b,eq x⟩,fun x b => ⟨x,b,eq x⟩⟩

theorem coarse (i : Nat) : Entails (single (next p)) (project i old future) := by
  intro H s h m v e
  refine (project_iff ..).mpr ?_
  intro a t j
  obtain ⟨d,k⟩ := excluded.mp t
  have a := (match_cube (unchanged_description s v h i future) d).mp j
  exact k ⟨_,_,_,_,thin_mem m,thin_future (single_iff.mp e),a⟩

theorem coarse_check (i : Nat) : checkConservative i old (next p) future=true := by
  rw [check_projection]
  exact coarse i

/-- This statement concerns the semantically specified result of the
    unguarded computation. The guarded entry point stops before the tableau. -/
theorem boundary :
    checkConservative 0 old (next p) future=true ∧
    ¬Conservative old (single (next p)) (single future) ∧
    analyze 0 old (next p) future=none :=
  ⟨coarse_check 0,next_changes,rfl⟩

end Foundations.ConservativeHistory.Examples
