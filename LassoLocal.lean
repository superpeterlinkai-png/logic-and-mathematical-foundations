import LassoCode
import LassoMeter
set_option autoImplicit false
namespace Foundations.Lasso
open Recall Tableau Breakpoint Breakpoint.Clock Encoding Gate

def types (Q : Type) [Enum Q] (f : BForm) : Pool Q (width Q f) :=
  ⟨Enum.vals, Enum.all, Nat.le_add_right _ _⟩

namespace Tests
variable {Q : Type} [Enum Q] (t : Tests Q) (f : BForm) (B : Nat)

def marks : Pool (Mark (t.schedule f)) (width Q f) :=
  ⟨Enum.vals,Enum.all,by
    have e : (Enum.vals (A:=Mark (t.schedule f))).length =
        (Enum.vals (A:=Q)).length * ((t.schedule f).length+1) := by
      rw [show (Enum.vals (A:=Mark (t.schedule f))) = Enum.cross Prod.mk
          (Enum.vals (A:=Q)) (Enum.vals (A:=Index (t.schedule f))) from rfl,
          Enum.cross_length, show (Enum.vals (A:=Index (t.schedule f))).length =
            (t.schedule f).length+1 from BitSyntax.count]
    rw [e,width]
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul (by omega) (Nat.succ_le_succ (t.schedule_size f))⟩

/-- 三帧供当前码、字段扫描及单个局部位或任务的读取。 -/
def clear (s : State (t.schedule f)) : Gate B (width Q f) 4 :=
  allAt (t.marks f) (fun x => (leaf B (width Q f) 3 (s.debt x)).neg)

def advance (v : Q → Bool) (x y : Mark (t.schedule f)) : Gate B (width Q f) 5 :=
  both (both (leaf B (width Q f) 3 (t.step x.1 y.1))
    (fun _ => leaf B (width Q f) 3 (t.turn f x.1 x.2 y.2)))
    (fun _ => leaf B (width Q f) 3 (v y.1))

def waiting (s : State (t.schedule f)) (x : Mark (t.schedule f)) :
    Gate B (width Q f) 7 :=
  both (either (leaf B (width Q f) 3 (s.debt x))
    (fun _ => both (t.clear f B s) (fun _ => leaf B (width Q f) 3 (s.live x.1))))
    (fun _ => both (leaf B (width Q f) 3 (decide (x.2.val=(t.schedule f).length))).neg
      (fun _ => (leaf B (width Q f) 3 (t.exit s.live x.1)).neg))

def incoming (s v : State (t.schedule f)) : Gate B (width Q f) 7 :=
  allAt (types Q f) (fun y => implies (leaf B (width Q f) 3 (v.live y)) (fun _ =>
    someAt (types Q f) (fun x => both (leaf B (width Q f) 3 (s.live x))
      (fun _ => leaf B (width Q f) 3 (t.step x y)))))

def outgoing (s v : State (t.schedule f)) : Gate B (width Q f) 9 :=
  allAt (t.marks f) (fun x => implies (leaf B (width Q f) 3 (s.live x.1)) (fun _ =>
    either (leaf B (width Q f) 3 (t.exit s.live x.1))
      (fun _ => someAt (t.marks f) (fun y => t.advance f B v.live x y))))

def subset (s : State (t.schedule f)) : Gate B (width Q f) 5 :=
  allAt (t.marks f) (fun x => implies (leaf B (width Q f) 3 (s.debt x))
    (fun _ => leaf B (width Q f) 3 (s.live x.1)))

def carry (s v : State (t.schedule f)) : Gate B (width Q f) 9 :=
  allAt (t.marks f) (fun x => implies (t.waiting f B s x) (fun _ =>
    someAt (t.marks f) (fun y => both (t.advance f B v.live x y)
      (fun _ => leaf B (width Q f) 3 (v.debt y)))))

def initial (s : State (t.schedule f)) : Gate B (width Q f) 5 :=
  both (leaf B (width Q f) 3 (t.start s.live s.root.1)) (fun _ => t.clear f B s)

def green (s : State (t.schedule f)) : Gate B (width Q f) 3 :=
  leaf B (width Q f) 3 (decide (s.root.2.val=(t.schedule f).length))

def edge (s v : State (t.schedule f)) : Gate B (width Q f) 15 :=
  both (leaf B (width Q f) 3 (t.ok s.live)) (fun _ =>
  both (leaf B (width Q f) 3 (s.live s.root.1)) (fun _ =>
  both (t.advance f B v.live s.root v.root) (fun _ =>
  both (t.incoming f B s v) (fun _ =>
  both (t.outgoing f B s v) (fun _ =>
  both (t.subset f B s) (fun _ => t.carry f B s v))))))

def logical : Search (Vertex (t.schedule f)) :=
  diagram (t.schedule f) (fun x y => t.step x y=true)
    (fun v q => t.exit (asBool v) q=true) (fun v => t.ok (asBool v)=true)
    (fun v q => t.start (asBool v) q=true)

theorem logical_iff : (t.logical f).Accept ↔ t.Goal f :=
  diagram_iff _ (fun U h => t.schedule_eq _ U h f)

theorem initial_iff (s : State (t.schedule f)) :
    (t.initial f B s).out=true ↔ (t.logical f).start s.view := by
  simp only [initial,clear,logical,diagram,State.view,asBool_mask,Breakpoint.Empty,
    both_iff,leaf_eq,allAt_iff,neg_iff]

theorem green_iff (s : State (t.schedule f)) :
    (t.green f B s).out=true ↔ (t.logical f).first s.view := by
  simp only [green,leaf_eq,decide_eq_true_eq,logical,diagram,Green,State.view]

theorem clear_iff (s : State (t.schedule f)) :
    (t.clear f B s).out=true ↔ (t.logical f).second s.view := by
  simp only [clear,allAt_iff,neg_iff,leaf_eq,logical,diagram,Breakpoint.Empty,State.view]

theorem edge_iff (s v : State (t.schedule f)) :
    (t.edge f B s v).out=true ↔ (t.logical f).edge s.view v.view := by
  simp only [edge,carry,advance,waiting,clear,incoming,outgoing,subset,
    both_iff,leaf_eq,allAt_iff,someAt_iff,implies_iff,either_iff,neg_iff,decide_eq_true_eq,
    turn_iff,logical,diagram,pending,hop,Green,Breakpoint.Empty,State.view,asBool_mask]

end Tests
end Foundations.Lasso
