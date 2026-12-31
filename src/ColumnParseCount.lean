import ColumnParseHeader
import ExpLoop

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.Fragment
open Tableau Agency Alternation Front BitSyntax
open SourceCols (matchesHead)
variable {I X : Type} {n : X → Nat} {a : X → Word}

/-- Only the start of a validated subformula key is inspected. A nonzero
    natural number starts with a one, independently of its bit length. -/
def marks (w : Word) :=
  if matchesHead [false,true] w then bars 3
  else if matchesHead [true,true,true,false,true] w then bars 3
  else if matchesHead [true,true,true,false] w then bars 1 else []

theorem key_marks (f : Formula (Fin 1)) : marks (Keys.key f) = bars (weight f) := by
  cases f with
  | atom j =>
    cases j with
    | zero => rw [Keys.key,write,put,dif_pos rfl];rfl
    | succ j => rw [Keys.key,write,put,dif_neg (Nat.succ_ne_zero _)];rfl
  | modal m f =>
    by_cases e : m=.box
    · subst m
      rw [Keys.key,write,mode,put,dif_pos rfl]
      rfl
    · have q : mode m≠0 := fun h => e ((mode_eq m .box).mp h)
      rw [Keys.key,write,put,dif_neg q]
      cases m <;> first | rfl | contradiction
  | _ => rfl

def counter [DecidableEq I] (k : I) : Retain.Test I :=
  choose (starts k [false,true]) (literal _ (bars 3))
    (choose (starts k [true,true,true,false,true]) (literal _ (bars 3))
      (choose (starts k [true,true,true,false]) (literal _ (bars 1)) (literal _ [])))

theorem counter_run [DecidableEq I] (d : Data I) (k : I) :
    Writes (counter k) d (marks (d k)) 88 :=
  choose_run (starts_run d k [false,true]) (literal_run d (bars 3))
    (choose_run (starts_run d k [true,true,true,false,true]) (literal_run d (bars 3))
      (choose_run (starts_run d k [true,true,true,false])
        (literal_run d (bars 1)) (literal_run d [])))

theorem tally_bars (l : List (Formula (Fin 1))) :
    Front.concat (fun f => marks (Keys.key f)) l = bars (tally l) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [Front.concat,ih,tally]
    simp only [key_marks,Poly.bars_cat]

theorem count_run (l : List (Formula (Fin 1))) :
    Writes (flat () (counter none)) (fun _ => Sweep.pack Keys.key l)
      (bars (tally l)) (460*(Sweep.pack Keys.key l).length+13) := by
  let d : Data Unit := fun _ => Sweep.pack Keys.key l
  have e := flat_run d () Keys.key (fun f => marks (Keys.key f)) l (counter none) 88 rfl
    (fun f _ => counter_run (Retain.add d (Keys.key f)) none)
  rw [tally_bars] at e
  have h := Retain.packed_count Keys.key l
  refine e.weaken ?_
  dsimp only [d]
  omega

theorem count {f : X → Formula (Fin 1)} (h : K n a (fun x => packet (f x))) :
    K n a (fun x => bars (score (f x))) :=
  h.formulaColumns.afterPoly (flat () (counter none)) (.add (.mul (.const 460) .id) (.const 13))
    (fun x => count_run (parts (f x)))

theorem three (j : Nat) :
    (if matchesHead [true,true,true] (bars j) then [false] else [true]) = [decide (j≤2)] := by
  match j with
  | 0 | 1 | 2 => rfl
  | j+3 => rw [decide_eq_false (by omega : ¬j+3≤2)]; rfl

theorem small {f : X → Formula (Fin 1)} (h : K n a (fun x => packet (f x))) :
    Bit n a (fun x => decide (score (f x)≤2)) := by
  have m := starts_bit (count h) [true,true,true]
  exact (m.ite (h.lit [false]) (h.lit [true])).eq (fun x => three (score (f x)))

end Foundations.Machine.Bounded.Fragment
