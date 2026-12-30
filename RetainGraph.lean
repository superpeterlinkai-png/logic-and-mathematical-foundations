import RetainEdge
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Agency SearchCost
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m : Nat} {f : Formula (Fin m)} {u : Holders (Fin m)} [DecidableEq I]

def discharge (a : Names I) (l i k : I) :=
  backward a.xs (goal a.up none (some k))
    (extend a.up.up (some (some l)) (some none) none) (member none (some i))

def works (a : Names I) (l i : I) :=
  gate false (any a.xs (inside a.up (some l) (some i) none))
    (all a.cols (discharge a.up (some l) (some i) none))

def retain (a : Names I) (l i : I) :=
  all a.xs (imp (testMask false a.up.width (some i) none)
    (gate false (member (some l) none) (works a.up (some l) none)))

variable {a : Names I} {d : Data I} {x : Point u f} {i k l : I}
  {v : List (Point u f)} {z : Col f}

theorem Has.discharge (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (ex : d i = DTDS.point x) (ez : d k = colKey z) :
    Means (bound f) 79 (discharge a l i k) d
      (Reach (Elim.Within (edge u f) (fun t => t ∈ v)) (pass z) x) := by
  have g := large_bound f
  have ok := TotalCost.represents u f
  let G := graph u f
  have av : ∀ w : List (Point u f), (Sweep.pack DTDS.point w).length ≤ (Sweep.pack DTDS.point G.xs).length →
      short w := fun _ hw => Nat.le_trans hw (source_bound u f)
  refine ⟨(G.mem (G.flood v z).1 x).1,?_,?_⟩
  · unfold discharge
    refine backward_run (r:=36) g a.xs DTDS.point G v z (G.equal x) (graph_bound u f)
      h.xs h.xs_bound sv ?_ ?_ ?_
    · intro y
      have cy := (h.up (DTDS.point y)).goal (i:=none) (k:=Option.some k)
        (x:=y) rfl ez
      exact Fast.raise g (by decide : 13 ≤ 36) (cy.fast (ok.finish z y))
    · intro w hw y
      have hy := (h.up (Sweep.pack DTDS.point w)).up (DTDS.point y)
      exact hy.extend (l:=Option.some (Option.some l)) (k:=Option.some none)
        (i:=none) (x:=y) sv hv (av w hw) rfl rfl
    · intro w hw
      have t := member_run (d:=add d (Sweep.pack DTDS.point w))
        (l:=none) (i:=Option.some i) (x:=x) (av w hw) rfl ex
      exact Fast.raise g (by decide : 4 ≤ 36) (t.fast (Graph.mem_iff ok w x))
  · exact (Graph.mem_iff ok _ x).trans (Graph.flood_iff ok v z x)

theorem Has.works (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (ex : d i = DTDS.point x) :
    Means (bound f) 84 (works a l i) d
      (Elim.Works (edge u f) pass (fun t => t ∈ v) x) := by
  have g := large_bound f
  have step : Means (bound f) 34
      (any a.xs (Retain.inside a.up (Option.some l) (Option.some i) none)) d
      (∃ y, Elim.Within (edge u f) (fun t => t ∈ v) x y) := by
    refine h.some (r:=32) (fun y => ?_)
    exact (h.up (DTDS.point y)).inside (l:=Option.some l) (i:=Option.some i)
      (j:=none) (y:=y) sv hv ex rfl
  have todo : Means (bound f) 83
      (all a.cols (Retain.discharge a.up (Option.some l) (Option.some i) none)) d
      (∀ z, Reach (Elim.Within (edge u f) (fun t => t ∈ v)) (pass z) x) := by
    refine h.jobs (r:=79) (fun j => ?_)
    exact (h.up (colKey j)).discharge (l:=Option.some l) (i:=Option.some i)
      (k:=none) (z:=j) sv hv ex rfl
  have ans := step.and todo g
  exact Means.raise g (by decide) ans

theorem Has.prune (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (ex : d i = DTDS.point x) :
    Means (bound f) 90 (retain a l i) d
      (Elim.Prune (cells u f) (edge u f) pass (fun t => t ∈ v) x) := by
  have g := large_bound f
  unfold retain Elim.Prune
  refine h.every (r:=86) (fun y => ?_)
  have hy := h.up (DTDS.point y)
  have hs := hy.same (i:=Option.some i) (j:=none) (y:=y) ex rfl
  have live := member_run (d:=add d (DTDS.point y)) (l:=Option.some l)
    (i:=none) (x:=y) sv hv rfl
  have job := hy.works (l:=Option.some l) (i:=none) (x:=y) sv hv rfl
  have ans := hs.imp (live.and job g) g
  exact Means.raise g (by decide) ans

theorem retain_iff (v : List (Point u f)) (x : Point u f) :
    (Sweep.retain (graph u f) v x).1=true ↔
      Elim.Prune (cells u f) (edge u f) pass (fun t => t ∈ v) x := by
  have z := Graph.delete_iff (TotalCost.represents u f) v x
  change x ∈ (Meter.keep (Sweep.retain (graph u f) v) (points u f)).1 ↔ _ at z
  rw [Meter.keep_iff,and_iff_right (points_cover x)] at z
  exact z

theorem Has.test (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (ex : d i = DTDS.point x) :
    Eval (retain a l i) d (Sweep.retain (graph u f) v x).1 (Keys.limit f ^ 450) := by
  have z := (h.prune sv hv ex).fast (retain_iff v x)
  unfold Fast bound at z
  rw [← Nat.pow_mul] at z
  exact z

end Foundations.Machine.Retain
