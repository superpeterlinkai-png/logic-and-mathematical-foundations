import LassoGraph
set_option autoImplicit false
namespace Foundations.Lasso.Tests
open Recall Recall.BForm Tableau Breakpoint Breakpoint.Clock Encoding
variable {Q : Type} (t : Tests Q)

/-- 与 Graph.jobs 同序，每个任务由两个子式真值位决定。 -/
def slots : BForm → List (Q → Bool)
  | .atom _ => []
  | .neg a | .box a | .next a => slots a
  | .conj a b => slots a ++ slots b
  | .untilF b a =>
      (fun q => !(t.lab q (untilF b a)) || t.lab q b) :: (slots b ++ slots a)

def schedule (f : BForm) : Jobs Q := (t.slots f).map (fun g q => g q=true)

theorem schedule_size (f : BForm) : (t.schedule f).length ≤ nodes f := by
  rw [schedule, List.length_map]
  induction f <;> simp only [slots,nodes,List.length_nil,List.length_cons,List.length_append] <;>
    omega

theorem schedule_eq (R : Q → Q → Prop) (U : Nat → Q → Prop) (h : Prev R U)
    (f : BForm) :
    (graph (fun q a => t.lab q a=true) R U h).jobs f = t.schedule f := by
  unfold schedule
  induction f with
  | atom _ => rfl
  | neg _ ih | box _ ih | next _ ih => exact ih
  | conj a b ih jh => rw [Layers.Graph.jobs,slots,List.map_append,ih,jh]
  | untilF b a ih jh =>
    rw [Layers.Graph.jobs,slots,List.map_cons,List.map_append,ih,jh]
    congr 1
    funext q
    simp only [graph,Bool.or_eq_true,Bool.not_eq_true',Bool.not_eq_true]

variable (f : BForm)

def turn (q : Q) (i j : Index (t.schedule f)) : Bool :=
  if h : i.val < (t.slots f).length then
    if (t.slots f).get ⟨i.val,h⟩ q then decide (j.val=i.val+1) else decide (j.val=i.val)
  else decide (j.val=0)

theorem turn_iff (q : Q) (i j : Index (t.schedule f)) :
    t.turn f q i j=true ↔ Clock.Step (t.schedule f) q i j := by
  have eq : (t.schedule f).length = (t.slots f).length := List.length_map _ _
  by_cases h : i.val < (t.slots f).length
  · rw [turn,dif_pos h]
    have e : i.val < (t.schedule f).length := by omega
    have a : ¬Green (t.schedule f) i := Nat.ne_of_lt e
    have d (u : i.val < (t.schedule f).length) :
        (t.schedule f).get ⟨i.val,u⟩ q = ((t.slots f).get ⟨i.val,h⟩ q=true) := by
      unfold schedule
      rw [List.get_map]
    by_cases b : (t.slots f).get ⟨i.val,h⟩ q=true
    · rw [if_pos b,decide_eq_true_eq]
      exact ⟨fun v => ⟨fun z => False.elim (a z),fun u =>
        ⟨fun _ => v,fun z => False.elim (z ((d u).mpr b))⟩⟩,
        fun v => (v.2 e).1 ((d e).mpr b)⟩
    · rw [if_neg b,decide_eq_true_eq]
      exact ⟨fun v => ⟨fun z => False.elim (a z),fun u =>
        ⟨fun z => False.elim (b ((d u).mp z)),fun _ => v⟩⟩,
        fun v => (v.2 e).2 (fun z => b ((d e).mp z))⟩
  · rw [turn,dif_neg h,decide_eq_true_eq]
    have e : Green (t.schedule f) i := by unfold Green; omega
    exact ⟨fun v => ⟨fun _ => v,fun u => False.elim (h (by omega))⟩,fun v => v.1 e⟩

end Foundations.Lasso.Tests
