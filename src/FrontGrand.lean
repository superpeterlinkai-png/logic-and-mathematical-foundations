import SourceColsShape
import QueryFilter
set_option autoImplicit false
namespace Foundations.Machine.Front
open Tableau Agency Retain
open SourceCols (matchesHead signature)
variable {I : Type} [DecidableEq I] {m : Nat}

def peek (k : I) : Word → Cmd (Port I Bool)
  | [] => Retain.put true
  | b::xs => .branch (fun v => decide (v (.arg k) = some b))
      (.seq (.act fun _ i => if i = .arg k then .pop else .keep)
        (.seq (peek k xs) (.act fun _ i => if i = .arg k then .push b else .keep)))
      (Retain.put false)

theorem peek_run (d : Data I) (k : I) (xs : Word) :
    Within (peek k xs) (Retain.bank d zero [])
      (Retain.bank d zero [matchesHead xs (d k)]) (5*xs.length+1) := by
  induction xs generalizing d with
  | nil => exact (written ..).within
  | cons b xs ih =>
    rw [peek]
    cases e : d k with
    | nil =>
      refine ⟨_,.no ?_ (written d false),by simp;omega⟩
      change decide ((d k).head? = some b) = false
      rw [e];rfl
    | cons c ys =>
      by_cases a : b=c
      · subst c
        let d' : Data I := fun j => if j=k then ys else d j
        have q : d' k = ys := if_pos rfl
        obtain ⟨_,w,l⟩ := ih d'
        rw [q] at w
        rw [matchesHead,if_pos rfl]
        refine ⟨_,.yes ?_ (.seq (n:=1) ?_ (.seq w (m:=1) ?_)),by rw [List.length_cons];omega⟩
        · change decide ((d k).head? = some b) = true
          rw [e];exact decide_eq_true rfl
        all_goals
          apply Fetch.act_eq;intro i;cases i with
          | arg j =>
            by_cases u : j=k
            · subst j; simp [Retain.bank,d',e,edit]
            · simp [Retain.bank,d',u,edit]
          | _ => rfl
      · rw [matchesHead,if_neg a]
        refine ⟨_,.no ?_ (written d false),by simp;omega⟩
        change decide ((d k).head? = some b) = false
        rw [e];exact decide_eq_false (fun z => a (Option.some.inj z).symm)

def grand (k : I) : Retain.Test I := ⟨Bool,inferInstance,inferInstance,peek k (signature true)⟩

theorem grand_run (d : Data I) (k : I) (f : Formula (Fin m)) (e : d k=Keys.key f) :
    Eval (grand k) d (decide (top f=some .grand)) (4*(d k).length+100) := by
  have z := peek_run d k (signature true)
  rw [e,SourceCols.code_label] at z
  have w : SourceCols.label true f = decide (top f=some .grand) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact SourceCols.isGrand_iff _
  rw [w] at z
  exact z.weaken (by change 36 ≤ _;omega)

end Foundations.Machine.Front

