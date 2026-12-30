import FibExtFrame
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.BranchBoundary
open Recall FibExt BinaryTree
variable {H : Type} {s : Slice H} {v : Val H} {h : H}

/-- Each atom is constant on every class at its own time. -/
def Determined (s : Slice H) (v : Val H) :=
  ∀ p t g w, s t g w → (v p t g ↔ v p t w)

/-- A sequence picks one class at every level. Memory makes the
    consecutive compatibility condition equivalent to nesting. -/
def Full (s : Slice H) :=
  ∀ f : Nat → H, (∀ t, s t (f t) (f (t+1))) → ∃ g, ∀ t, s t (f t) g

theorem nesting (m : Memory s) (f : Nat → H) :
    (∀ t, s t (f t) (f (t+1))) ↔
    ∀ t g, s (t+1) (f (t+1)) g → s t (f t) g :=
  ⟨fun c t _ e => (m.eqv t).trans (c t) (m.back t _ _ e),
    fun c t => c t _ ((m.eqv _).refl _)⟩

/-- The third clause of the formula provides a true child at each
    level. No assumption about the identity of histories is used. -/
theorem chain (m : Memory s) (e : dst s v formula 0 h) :
    ∃ f : Nat → H, s 0 h (f 0) ∧
      ∀ t, s t (f t) (f (t+1)) ∧ v 0 (t+1) (f (t+1)) := by
  let A := {g : H // s 0 h g}
  have child (t : Nat) (g : A) : ∃ w : A, s t g.val w.val ∧ v 0 (t+1) w.val := by
    obtain ⟨w,p,q⟩ := ((laws m).mp e).2.2 g.val g.property t
    exact ⟨⟨w,FibSplit.root m g.property p⟩,p,q⟩
  let f : Nat → A := Nat.rec (motive:=fun _ => A) ⟨h,(m.eqv 0).refl _⟩
    (fun t g => Classical.choose (child t g))
  exact ⟨fun t => (f t).val,(f 0).property,fun t => Classical.choose_spec (child t (f t))⟩

/-- A history through all the chosen classes would have p at every
    positive time, contradicting eventual permanent falsity. -/
theorem excluded (m : Memory s) (d : Determined s v) (a : Full s) :
    ¬ dst s v formula 0 h := by
  intro e
  obtain ⟨f,start,c⟩ := chain m e
  obtain ⟨g,z⟩ := a f (fun t => (c t).1)
  have root : s 0 h g := (m.eqv _).trans start (z 0)
  obtain ⟨u,r⟩ := ((laws m).mp e).2.1 g root
  exact r (u+1) (Nat.le_succ _) ((d 0 _ _ _ (z (u+1))).mp (c u).2)

namespace CompleteTree

def base : Path := fun _ => false

theorem separate : Distinct through :=
  fun _ _ d => funext (fun i => d (i+1) i (Nat.lt_succ_self _))

theorem full : Full through := by
  intro f c
  refine ⟨fun i => f (i+1) i,fun t i l => ?_⟩
  change f t i = f (i+1) i
  induction l with
  | refl => rfl
  | @step t h ih => exact (c t i h).symm.trans ih

/-- A path is marked immediately after its last true edge, if it has one. -/
def values : Val Path
  | _,0,_ => False
  | _,t+1,g => g t=true ∧ ∀ i, t<i → g i=false

theorem model : dst through values formula 0 base := by
  apply (laws prefix_mem).mpr
  refine ⟨?_,?_,?_⟩
  · intro t g e
    cases t with
    | zero => exact id
    | succ t => exact fun v => Bool.noConfusion ((e t (Nat.lt_succ_self _)).trans v.1)
  · intro g _
    by_cases z : ∃ i, values 0 (i+1) g
    · obtain ⟨i,u⟩ := z
      refine ⟨i+2,fun t l => ?_⟩
      cases t with
      | zero => omega
      | succ t => exact fun v => Bool.noConfusion ((u.2 t (by omega)).symm.trans v.1)
    · refine ⟨0,fun t _ => ?_⟩
      cases t with
      | zero => exact id
      | succ t => exact fun v => z ⟨t,v⟩
  · intro g _ t
    let w : Path := fun i => if i<t then g i else decide (i=t)
    refine ⟨w,fun _ l => (if_pos l).symm,?_,?_⟩
    · simp [w]
    · intro i l
      simp [w,Nat.not_lt_of_ge (Nat.le_of_lt l),Nat.ne_of_gt l]

theorem not_determined : ¬ Determined through values :=
  fun d => excluded prefix_mem d full model

end CompleteTree

namespace Bundle

/-- All binary paths that are eventually constantly false. -/
def Run := {g : Path // ∃ t, ∀ i, t≤i → g i=false}

def base : Run := ⟨CompleteTree.base,0,fun _ _ => rfl⟩

def agree : Slice Run := fun t g w => through t g.val w.val

theorem memory : Memory agree :=
  ⟨fun t => ⟨fun _ => (prefix_mem.eqv t).refl _,
    fun r => (prefix_mem.eqv t).symm r,
    fun r z => (prefix_mem.eqv t).trans r z⟩,
    fun t _ _ r => prefix_mem.back t _ _ r⟩

theorem separate : Distinct agree :=
  fun _ _ d => Subtype.eq (CompleteTree.separate _ _ d)

/-- All atoms read the most recent edge. This is decided by the class. -/
def values : Val Run
  | _,0,_ => False
  | _,t+1,g => g.val t=true

theorem determined : Determined agree values := by
  intro p t g w u
  cases t with
  | zero => rfl
  | succ t => simp only [values,u t (Nat.lt_succ_self _)]

theorem model : dst agree values formula 0 base := by
  apply (laws memory).mpr
  refine ⟨?_,?_,?_⟩
  · intro t g e
    cases t with
    | zero => exact id
    | succ t => exact fun v => Bool.noConfusion ((e t (Nat.lt_succ_self _)).trans v)
  · intro g _
    obtain ⟨u,r⟩ := g.property
    refine ⟨u+1,fun t d => ?_⟩
    cases t with
    | zero => omega
    | succ t => exact fun v => Bool.noConfusion ((r t (by omega)).symm.trans v)
  · intro g _ t
    let w : Run := ⟨chooseAt g.val t true,by
      obtain ⟨u,r⟩ := g.property
      exact ⟨u+t+1,fun i l => (if_neg (by omega : i≠t)).trans (r i (by omega))⟩⟩
    exact ⟨w,choose_path _ _ _⟩

theorem not_full : ¬ Full agree :=
  fun a => excluded memory determined a model

end Bundle

/-- Both witnesses separate distinct histories. The first meets every
    nested sequence of classes. The second has class-determined atoms. -/
theorem independent :
    (∃ (H : Type) (s : Slice H) (v : Val H) (h : H),
      Memory s ∧ Distinct s ∧ Full s ∧ ¬ Determined s v ∧ dst s v formula 0 h) ∧
    (∃ (H : Type) (s : Slice H) (v : Val H) (h : H),
      Memory s ∧ Distinct s ∧ Determined s v ∧ ¬ Full s ∧ dst s v formula 0 h) :=
  ⟨⟨_,through,_,_,prefix_mem,CompleteTree.separate,CompleteTree.full,
      CompleteTree.not_determined,CompleteTree.model⟩,
    ⟨_,Bundle.agree,_,_,Bundle.memory,Bundle.separate,Bundle.determined,
      Bundle.not_full,Bundle.model⟩⟩

end Foundations.BranchBoundary
