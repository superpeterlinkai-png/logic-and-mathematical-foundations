import ColumnClockScan
import ColumnParseHeader
import ColumnRows
import BridgeGates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Encoding Recall BitSyntax
variable {X Q : Type} {n : X → Nat} {a : X → Word} {f : X → BForm}

namespace ClockScan

def tag : BForm → Bool
  | .untilF _ _ => true
  | _ => false

theorem header (f : BForm) :
    SourceCols.matchesHead (unary 5 []) (PrintLower.raw f) = tag f := by
  cases f <;> rfl

theorem tags (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => (Layers.parts (f x)).map tag) := by
  have u : Listed n a (A:=fun _ => BForm) (fun _ => PrintLower.raw)
      (fun x => Layers.parts (f x)) := h.columns
  have v := Fragment.starts_bit u.item.snd (unary 5 [])
  have w := u.flat (o:=fun _ j => [tag j]) (v.eq (fun _ => header _))
  refine w.eq (fun x => ?_)
  dsimp only
  generalize Layers.parts (f x) = l
  induction l <;> simp [Front.concat, *]

theorem head_parts (f : BForm) (b : BForm → Bool) (w : Word) :
    (((Layers.parts f).map b ++ w).head?).getD false = b f := by
  cases f <;> rfl

/-- For an until key, the next preorder key is the goal. Its bit is
    inspected without removing it from the next iteration. -/
theorem traverse (t : Lasso.Tests Q) (q : Q) (f : BForm) (l w : Word) :
    scan ((Layers.parts f).map tag ++ l) ((Layers.parts f).map (t.lab q) ++ w) =
    (t.slots f).map (fun g => g q) ++ scan l w := by
  induction f generalizing l w with
  | atom _ => rfl
  | neg _ ih | box _ ih | next _ ih => exact ih l w
  | conj f g ih jh =>
    simp only [Layers.parts,List.map_cons,List.map_append,List.cons_append,List.append_assoc,
      tag,List.drop_succ_cons,List.drop_zero,Lasso.Tests.slots]
    rw [scan]
    simp only [List.drop_succ_cons,List.drop_zero,List.append_assoc,ih,jh]
  | untilF f g ih jh =>
    simp only [Layers.parts,List.map_cons,List.map_append,List.cons_append,List.append_assoc,
      tag,List.drop_succ_cons,List.drop_zero,Lasso.Tests.slots]
    rw [scan]
    simp only [List.drop_succ_cons,List.drop_zero,List.append_assoc,ih,jh]
    simp only [hit,List.head?_cons,Option.getD_some,List.drop_succ_cons,List.drop_zero,head_parts]

theorem values (t : Lasso.Tests Q) (q : Q) (f : BForm) :
    scan ((Layers.parts f).map tag) ((Layers.parts f).map (t.lab q)) =
      (t.slots f).map (fun g => g q) := by
  simpa only [List.append_nil,scan] using traverse t q f [] []

theorem length (l u v : Word) : (scan l u).length = (scan l v).length := by
  induction l generalizing u v with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [scan,List.length_cons,ih _ (v.drop 1)]

theorem width (t : Lasso.Tests Q) (q : Q) (f : BForm) :
    (scan ((Layers.parts f).map tag) []).length = (t.schedule f).length := by
  rw [length _ _ ((Layers.parts f).map (t.lab q)),values,Lasso.Tests.schedule,
    List.length_map,List.length_map]

theorem row_bits {f : BForm} (q : Bridge.Row f) :
    Keys.vector q = (Layers.parts f).map (Bridge.label q) := by
  rw [Keys.vector,← Fragment.column_list,List.map_map]
  apply congrArg (fun g => (Enum.vals (A:=Bridge.Col f)).map g)
  funext i
  simp only [Function.comp_apply,Bridge.label,Bridge.bit,dif_pos i.property]
  cases q i <;> rfl

end ClockScan
end Foundations.Machine.Bounded
