import ColumnParseSpec
import FrontGrand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.Fragment
open Tableau Agency Alternation Retain Front BitSyntax
open SourceCols (matchesHead)
variable {X I : Type} {n : X → Nat} {a b : X → Word}

/-- A failed validation leaves no candidate for the single-agent header test. -/
def clean (x : Word) := if (Parser.parse x).isSome then x else []

abbrev Reg := Link.R (Fin 0)

def validation : Wiring Reg (Port Unit Reg) where
  read i := match i with
    | .aux none => .out
    | j => .pad j
  write i := match i with
    | .arg _ => none
    | .pad (.aux none) => none
    | .pad j => some j
    | .out => some (.aux none)
  law i := by
    cases i with
    | aux j => cases j <;> rfl
    | _ => rfl

def validator : Retain.Test Unit :=
  ⟨Reg,inferInstance,inferInstance,
    .seq (Retain.copy () .tmp .src (by intro e;cases e)) (validation.link Front.validate)⟩

theorem validator_run (x : Word) :
    Writes validator (fun _ => x) (clean x) (4*x.length+3+Front.time x.length+1) := by
  let d : Data Unit := fun _ => x
  let base : Data (Port Unit Reg) := Retain.bank d zero []
  have start : validation.embed base (Link.raw x) = Retain.bank d (Link.raw x) [] := by
    funext i
    cases i with
    | pad j =>
      cases j with
      | aux k => cases k <;> rfl
      | _ => rfl
    | _ => rfl
  have finish : validation.embed base (Front.checked x) = Retain.bank d zero (clean x) := by
    funext i
    unfold clean Front.checked
    cases Parser.parse x <;> cases i with
    | pad j =>
      cases j with
      | aux k => cases k <;> rfl
      | _ => rfl
    | _ => rfl
  have copy : Exec (Retain.copy () (.tmp : Reg) .src (by intro e;cases e))
      (Retain.bank d zero []) (Retain.bank d (Link.raw x) []) (4*x.length+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne
      cases j <;> first | rfl | contradiction
  have e := validation.bounded base (Front.validated (Fin 0) x)
  rw [start,finish] at e
  exact copy.within.seq e

theorem validation_poly :
    IsPoly (fun n => 4*n+3+Front.time n+1) :=
  .add (.add (.add (.mul (.const 4) .id) (.const 3))
    (.add (.add (.add (.add (.mul (.add .id (.const 1))
      (.add (.mul (.const 34) .id) (.const 33))) (.mul (.const 2) .id)) (.const 5))
      (.mul (.const 4) .id)) (.const 9))) (.const 1)

def starts [DecidableEq I] (k : I) (p : Word) : Retain.Test I :=
  ⟨Bool,inferInstance,inferInstance,Front.peek k p⟩

theorem starts_run [DecidableEq I] (d : Data I) (k : I) (p : Word) :
    Retain.Eval (starts k p) d (matchesHead p (d k)) (5*p.length+1) :=
  Front.peek_run d k p

theorem starts_bit (h : K n a b) (p : Word) :
    Bit n a (fun x => matchesHead p (b x)) :=
  h.afterPoly (starts () p) (.const (5*p.length+1)) (fun x => starts_run (fun _ => b x) () p)

def one (x : Word) := matchesHead [true,false] (clean x)

theorem header (h : K n a b) : Bit n a (fun x => one (b x)) :=
  starts_bit (h.afterPoly validator validation_poly (fun x => validator_run (b x))) [true,false]

theorem one_iff (x : Word) : one x=true ↔ ∃ f : Formula (Fin 1), x=packet f := by
  constructor
  · intro h
    unfold one clean at h
    cases e : Parser.parse x with
    | none => rw [e] at h;contradiction
    | some v =>
      rw [e] at h
      obtain ⟨k,f⟩ := v
      have q := (Parser.parse_iff ..).mp e
      cases k with
      | zero => exact ⟨f,q⟩
      | succ k => rw [q] at h;contradiction
  · rintro ⟨f,rfl⟩
    rw [one,clean,Parser.roundtrip 0 f]
    rfl

end Foundations.Machine.Bounded.Fragment
