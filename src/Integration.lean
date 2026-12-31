import Decision
import Determinacy
import Fine
set_option autoImplicit false
namespace Foundations.Integration
open TraceGame Encoding Blocks Decision Singleton Repair
variable {I : Type} {k m : Nat}

theorem old_synthesis (f : Finite k m) : Provable (sentence f) ↔ Realizable f :=
  (original f).trans (determined f).symm

theorem repaired_synthesis (f : Finite k m) : Repaired (sentence f) ↔ Realizable f :=
  (repaired f).trans (determined f).symm

theorem negative [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    Tableau.decideDTDS i (embed I (encode f)) = false ↔ Realizable f := by
  rw [determined,← simulates i]; simp

def synth (f : Finite k m) : Bool := !(Tableau.decideDTDS false (embed Bool (encode f)))

theorem synth_correct (f : Finite k m) : synth f = true ↔ Realizable f := by
  rw [← negative false,synth]
  cases Tableau.decideDTDS false (embed Bool (encode f)) <;> decide

theorem check_agrees (f : Finite k m) :
    Fine.check (sentence f) = synth f ∧ Fine.check (erase (sentence f)) = synth f := by
  have co : Fine.check (sentence f) = true ↔ synth f = true :=
    ((Fine.check_iff _).trans (old_synthesis f)).trans (synth_correct f).symm
  have eq : erase (sentence f) = sentence f := by rw [sentence,erase,unaffected]
  rw [eq,and_self]
  simpa using co

def count : F → Nat
  | .atom _ => 1
  | .neg a | .app _ a => count a+1
  | .meet a b | .untilF a b => count a+count b+1

theorem erase_size (a : F) : count (erase a) = count a := by
  induction a <;> simp [count,erase, *]

theorem keep_size (a : F) : (Tableau.parts (Fine.keep a)).length = count a := by
  induction a with
  | app o a ih => cases o <;> simp [count,Fine.keep,Tableau.parts,ih]
  | _ => simp [count,Fine.keep,Tableau.parts, *] <;> omega

theorem up_size (a : F) : (Tableau.parts (Pair.up a)).length = count a := by
  rw [← Fine.keep_erase,keep_size,erase_size]

theorem embed_size (I : Type) (a : Recall.BForm) :
    (Tableau.parts (embed I a)).length = nodes a := by
  induction a <;> simp [nodes,embed,Tableau.parts, *] <;> omega

theorem one_size (a : Recall.BForm) : count (one a) = nodes a := by
  induction a <;> simp [one,nodes,count, *]

theorem actual_bound (I : Type) (f : Finite k m) :
    (Tableau.parts (embed I (encode f))).length + 1 = count (sentence f) ∧
    count (sentence f) ≤ size f*(k+25) + k*(k+3) + m*20 + 4*k + 121 := by
  rw [embed_size,sentence,count,one_size]
  have h := quadratic f
  omega

end Foundations.Integration
