import ColumnExactTree

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Encoding Recall BitSyntax BinaryTree PrintLower
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}

namespace Safety

def allowed : BForm → Bool
  | .atom j => decide (j=0)
  | .box _ | .untilF _ _ => false
  | _ => true

def localCheck (f : BForm) : Bool := (Layers.parts f).all allowed

theorem checkBoth (a b : List BForm) :
    (a++b).all allowed=true ↔ a.all allowed=true ∧ b.all allowed=true := by
  simp only [List.all_eq_true]
  exact ⟨fun h => ⟨fun x s => h x (List.mem_append_of_mem_left _ s),
    fun x s => h x (List.mem_append_of_mem_right _ s)⟩,
    fun ⟨u,v⟩ x s => (Cmd.split_mem s).elim (u x) (v x)⟩

theorem local_iff (f : BForm) : localCheck f=true ↔ TwoColumn.Local f := by
  unfold localCheck
  constructor
  · induction f with
    | atom j =>
      intro e
      have h : j=0 := by simpa [Layers.parts,allowed] using e
      rw [h]
      exact .p
    | neg u ih => exact fun h => .no (ih h)
    | next u ih => exact fun h => .step (ih h)
    | conj u v ih jh =>
      intro e
      have both := (checkBoth (Layers.parts u) (Layers.parts v)).mp e
      exact .both (ih both.1) (jh both.2)
    | box _ | untilF _ _ => intro e;contradiction
  · intro h
    induction h with
    | p => rfl
    | no _ ih | step _ ih => exact ih
    | both _ _ ih jh => exact (checkBoth _ _).mpr ⟨ih,jh⟩

theorem allowed_raw (f : BForm) :
    (!(SourceCols.matchesHead [false,true] (raw f) ||
      SourceCols.matchesHead (unary 3 []) (raw f) ||
      SourceCols.matchesHead (unary 5 []) (raw f))) = allowed f := by
  cases f with
  | atom j =>
    cases j with
    | zero => rw [raw,embed,Keys.key,write,put,dif_pos rfl];rfl
    | succ j => rw [raw,embed,Keys.key,write,put,dif_neg (Nat.succ_ne_zero _)];rfl
  | _ => rfl

theorem all_allowed (f : BForm) :
    localCheck f=true ↔ ∀ u : Bridge.Col f, allowed u.val=true := by
  rw [localCheck,List.all_eq_true]
  exact ⟨fun h u => h u.val u.property,fun h v e => h ⟨v,e⟩⟩

end Safety
open Safety

theorem K.checkLocal (h : K n a (fun x => raw (f x))) :
    Bit n a (fun x => localCheck (f x)) := by
  refine Testable.toBit
    (h.asPacket.familyCols.all (p:=fun _ u => allowed u.val=true) ?_)
    (fun _ => all_allowed _)
  intro Y j d z _ key
  have b := Fragment.starts_bit key.colRaw [false,true]
  have c := Fragment.starts_bit key.colRaw (unary 3 [])
  have u := Fragment.starts_bit key.colRaw (unary 5 [])
  exact (((b.or c).or u).not.eq (fun y => allowed_raw (z y).val)).test

end Foundations.Machine.Bounded
