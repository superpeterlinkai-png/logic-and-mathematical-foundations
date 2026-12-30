import RetainTemporal
import RetainJoint
import RetainFlood
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Agency
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m : Nat} {f : Formula (Fin m)} {u : Holders (Fin m)}

def graph (u : Holders (Fin m)) (f : Formula (Fin m)) :=
  TotalCost.machine u f (points u f)

theorem graph_bound (u : Holders (Fin m)) (f : Formula (Fin m)) : (graph u f).Budget (bound f) := by
  have h := TotalCost.budget u f
  have e := cap_bound f
  have p := Nat.pow_le_pow_left e 16
  exact ⟨Nat.le_trans h.large e,Nat.le_trans h.count e,Nat.le_trans h.tasks e,
    fun x y => Nat.le_trans (h.eq x y) p,fun x y => Nat.le_trans (h.same x y) p,
    fun x y => Nat.le_trans (h.arc x y) p,fun j x => Nat.le_trans (h.goal j x) p,
    fun x => Nat.le_trans (h.root x) p⟩

def short (v : List (Point u f)) := (Sweep.pack DTDS.point v).length ≤ bound f

variable [DecidableEq I]
def lifts (a : Names I) (i j : I) :=
  any a.xs (gate false (masked a.up.flags (some i) none) (coherent a.up none (some j)))

def arc (a : Names I) (i j : I) :=
  gate false (coherent a i j)
    (all a.xs (imp (testMask false a.up.width (some j) none) (Retain.lifts a.up (some i) none)))

def member (l i : I) := any l (equal (some i) none)

def inside (a : Names I) (l i j : I) :=
  gate false (member l i) (gate false (member l j) (arc a i j))

def extend (a : Names I) (l k i : I) :=
  gate true (member k i) (any a.xs
    (gate false (Retain.inside a.up (some l) (some i) none) (member (some k) none)))

variable {a : Names I} {d : Data I} {x y : Point u f} {i j l k : I}
  {v w : List (Point u f)}

theorem Has.lifts (h : Has u f a d) (e : d i = DTDS.point x) (b : d j = DTDS.point y) :
    Means (bound f) 24 (lifts a i j) d (∃ z, (cells u f).joint x z ∧ Coherent z y) := by
  unfold lifts
  refine h.some (r:=22) (fun z => ?_)
  have hz := h.up (DTDS.point z)
  have first := hz.joint (i:=Option.some i) (j:=none) (y:=z) e rfl
  have second := hz.coherent (i:=none) (j:=Option.some j) (x:=z) rfl b
  have c := first.and second (large_bound f)
  exact Means.raise (large_bound f) (by decide) c

theorem Has.arc (h : Has u f a d) (e : d i = DTDS.point x) (b : d j = DTDS.point y) :
    Means (bound f) 30 (arc a i j) d (edge u f x y) := by
  have g := large_bound f
  have main := h.coherent e b
  have back : Means (bound f) 29
      (all a.xs (imp (testMask false a.up.width (Option.some j) none)
        (Retain.lifts a.up (Option.some i) none))) d
      (∀ z, (cells u f).same y z → ∃ w, (cells u f).joint x w ∧ Coherent w z) := by
    refine h.every (r:=25) (fun z => ?_)
    have hz := h.up (DTDS.point z)
    have ha := hz.same (i:=Option.some j) (j:=none) (y:=z) b rfl
    have hb := hz.lifts (i:=Option.some i) (j:=none) (y:=z) e rfl
    have t := ha.imp hb g
    exact Means.raise g (by decide) t
  have both := main.and back g
  exact Means.raise g (by decide) both

theorem points_eq (x y : Point u f) (e : d i = DTDS.point x) (b : d j = DTDS.point y) :
    Means (bound f) 2 (equal i j) d (x=y) := by
  have l : (d i).length = (d j).length := by rw [e,b,DTDS.length,DTDS.length]
  refine ⟨_,(equal_run d i j l).more (cheap (large_bound f) ?_),?_⟩
  · rw [e];have k := point_bound x;have g := large_bound f;omega
  · rw [decide_eq_true_iff,e,b,DTDS.injective]

theorem member_run (sv : short v) (hv : d l = Sweep.pack DTDS.point v) (ex : d i = DTDS.point x) :
    Means (bound f) 4 (member l i) d (x ∈ v) := by
  have k : (d l).length ≤ bound f := by rw [hv];exact sv
  have q := means_any (large_bound f) l DTDS.point v hv k
    (t:=equal (some i) none) (R:=fun y => x=y) (r:=2)
    (fun y => points_eq x y (d:=add d (DTDS.point y)) (i:=some i) (j:=none) ex rfl)
  exact q.iff ⟨fun ⟨_,m,e⟩ => e.symm ▸ m,fun m => ⟨x,m,rfl⟩⟩

theorem Has.inside (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (ex : d i = DTDS.point x) (ey : d j = DTDS.point y) :
    Means (bound f) 32 (inside a l i j) d (Elim.Within (edge u f) (fun z => z ∈ v) x y) := by
  have g := large_bound f
  have z := (member_run sv hv ex).and ((member_run sv hv ey).and (h.arc ex ey) g) g
  exact Means.raise g (by decide) z

theorem Has.extend (h : Has u f a d) (sv : short v) (hv : d l = Sweep.pack DTDS.point v)
    (sw : short w) (hw : d k = Sweep.pack DTDS.point w) (ex : d i = DTDS.point x) :
    Fast (bound f) 36 (extend a l k i) d (Sweep.reach (graph u f) v w x).1 := by
  have g := large_bound f
  have z : Means (bound f) 35 (any a.xs
      (gate false (Retain.inside a.up (Option.some l) (Option.some i) none)
        (member (Option.some k) none))) d
      (∃ y, Elim.Within (edge u f) (fun z => z ∈ v) x y ∧ y ∈ w) := by
    refine h.some (r:=33) (fun y => ?_)
    have hy := h.up (DTDS.point y)
    have p := hy.inside (l:=Option.some l) (i:=Option.some i) (j:=none) (y:=y) sv hv ex rfl
    have q := member_run (d:=add d (DTDS.point y)) (l:=Option.some k) (i:=none)
      (x:=y) sw hw rfl
    have t := p.and q g
    exact Means.raise g (by decide) t
  have ans := (member_run sw hw ex).or z g
  apply Fast.raise g (r:=max 4 35+1) (by decide)
  apply ans.fast
  have spec := TotalCost.represents u f
  unfold graph
  simp only [Sweep.reach,Meter.either,Bool.or_eq_true,Meter.some_iff,Meter.both,
    Bool.and_eq_true,SearchCost.Graph.mem_iff spec,SearchCost.Graph.within_iff spec]
  constructor
  · exact fun t => t.imp_right (fun ⟨y,_,hy⟩ => ⟨y,hy⟩)
  · exact fun t => t.imp_right (fun ⟨y,hy⟩ => ⟨y,points_cover y,hy⟩)

end Foundations.Machine.Retain
