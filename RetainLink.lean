import RetainService
import FrontPacket
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Retain
open Tableau Agency Link
attribute [local instance] columnEnum Enum.eqDec
variable {S T : Type} {m : Nat} {p : Test Unit} {r j : Nat}

def generateWire : Wiring (Port Unit S) (R (Sum S T)) where
  read i := match i with
    | .arg _ => .aux none
    | .pad j => .aux (some (.inl j))
    | .out => .src
  write i := match i with
    | .aux none => some (.arg ())
    | .aux (some (.inl j)) => some (.pad j)
    | .src => some .out
    | _ => none
  law i := by
    cases i with
    | arg j => cases j;rfl
    | _ => rfl

def testWire : Wiring (Port Call T) (R (Sum S T)) where
  read i := match i with
    | .arg .input => .aux none
    | .arg .live => .old
    | .arg .item => .query
    | .pad j => .aux (some (.inr j))
    | .out => .ans
  write i := match i with
    | .aux none => some (.arg .input)
    | .old => some (.arg .live)
    | .query => some (.arg .item)
    | .aux (some (.inr j)) => some (.pad j)
    | .ans => some .out
    | _ => none
  law i := by
    cases i with
    | arg j => cases j <;> rfl
    | _ => rfl

theorem generation (gen : Generates p r) (f : Formula (Fin (m+1))) :
    Within ((generateWire (T:=T)).link p.code)
      (Front.banked (Sum p.Space T) [] (BitSyntax.packet f))
      (DTDS.prepared (user m) f) (Keys.limit f ^ r) := by
  have z := (generateWire (T:=T)).bounded zero (gen f)
  have e (w : Word) : (generateWire (S:=p.Space) (T:=T)).embed zero
      (bank (fun _ => BitSyntax.packet f) zero w) =
      Sweep.mem (DTDS.aux f) [] [] w [] [] [] [] [] := by
    funext i;cases i with
    | aux j => cases j with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl
  rw [e,e] at z
  exact z

theorem test_frame (f : Formula (Fin (m+1))) (c l s h a q b : Word) :
    let d : Data (R (Sum S T)) := Sweep.mem (DTDS.aux f) c l s h [] a q []
    testWire.embed d (bank (args (BitSyntax.packet f) l q) zero b) =
      Sweep.mem (DTDS.aux f) c l s h [] a q b := by
  intro d;funext i;cases i with
  | aux j => cases j with
    | none => rfl
    | some j => cases j <;> rfl
  | _ => rfl

def Bank (p : Test Unit) := Sum p.Space (service p).Space

instance bank_enum (p : Test Unit) : Enum (Bank p) :=
  union p.enum (service p).enum

instance bank_dec (p : Test Unit) : DecidableEq (Bank p) :=
  letI := p.dec
  letI := (service p).dec
  inferInstanceAs (DecidableEq (Sum p.Space (service p).Space))

def pre (p : Test Unit) : Cmd (R (Bank p)) :=
  .seq Front.validate (.branch valid
    ((generateWire (T:=(service p).Space)).link p.code) (.act fun _ _ => .keep))

def check (p : Test Unit) : Cmd (R (Bank p)) :=
  (testWire (S:=p.Space)).link (service p).code

def degree (r : Nat) := max r 451+1

theorem testsAll (gen : Generates p r) : TestsAll (check p) (degree r) := by
  intro x v hv y c s h a
  let f := x.formula
  let old := Sweep.pack DTDS.point v
  let d : Data (R (Sum p.Space (service p).Space)) :=
    Sweep.mem (DTDS.aux f) c old s h [] a (DTDS.point y) []
  have short_v : short v := Nat.le_trans hv (source_bound (user x.extra) f)
  have z := testWire.bounded d (service_run gen v y short_v)
  dsimp only [d,old] at z
  rw [test_frame,test_frame] at z
  exact z.weaken (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem validation_cost {n N : Nat} (larg : 256 ≤ N) (le : n ≤ N) :
    Front.time n ≤ N^4 := by
  have a : 64 ≤ N := by omega
  have b : 64*N ≤ N^2 := by simpa using high a 1
  have c : 64*N^2 ≤ N^3 := high a 2
  have e : 64*N^3 ≤ N^4 := high a 3
  have u : n+1 ≤ 2*N := by omega
  have v : 34*n+33 ≤ N^2 := by omega
  have t := Nat.mul_le_mul u v
  rw [Nat.mul_assoc,Nat.mul_comm N,← Nat.pow_succ] at t
  change (n+1)*(34*n+33) ≤ 2*N^3 at t
  unfold Front.time Front.budget;omega

theorem pre_cost {N : Nat} (larg : 256 ≤ N) (r : Nat) :
    N^4+N^r+3 ≤ N^(degree r) := by
  have h : 64 ≤ N := by omega
  have a := promote h (show 4 ≤ max r 451 by omega)
  have b := promote h (Nat.le_max_left r 451)
  have c := positive h (max r 451)
  have e := high h (max r 451)
  unfold degree;omega

theorem prepares (gen : Generates p r) : Prepares (pre p) (degree r) := by
  intro xs
  have size := Front.minimum xs
  have b := validation_cost size.1 size.2
  have e := pre_cost size.1 r
  obtain ⟨n,h,l⟩ := Front.validated (Bank p) xs
  unfold Front.checked at h
  cases eq : Parser.parse xs with
  | none =>
    rw [eq] at h
    exact ⟨_,.seq h (.no rfl (.act _ _)),by omega⟩
  | some x =>
    rw [eq,(Parser.parse_iff ..).mp eq] at h
    have g := generation (T:=(service p).Space) gen x.formula
    have z : Keys.limit x.formula = scale xs := by rw [(Parser.parse_iff ..).mp eq];rfl
    obtain ⟨k,t,l'⟩ := g
    rw [z] at l'
    rw [(Parser.parse_iff ..).mp eq]
    have cost : n+(k+1)+1 ≤ scale xs ^ degree r := by omega
    rw [(Parser.parse_iff ..).mp eq] at cost
    exact ⟨_,.seq h (.yes rfl t),cost⟩

def program (p : Test Unit) := main (pre p) (check p)

def Decision {I : Type} [Enum I] [DecidableEq I] (P : Cmd (R I)) (j : Nat) : Prop :=
  ∀ xs : Word, ∃ t ≤ TotalCost.tower (6*xs.length+8+j),
    let z := iter P.machine.step t (Stacks.lift (P.entry,raw xs))
    P.machine.halt z.1 = true ∧ z.2 .ans 0 = some (Pipeline.decideBits xs).1 ∧
      (z.2 .ans 0 = some true ↔
        ∃ n : Nat, 0 < n ∧ ∃ f : Formula (Fin n), xs=BitSyntax.packet f ∧ Sat f)

theorem sufficient (gen : Generates p r) (e : max r 451+78 ≤ 2^j) :
    Decision (program p) j :=
  Link.sufficient (prepares gen) (testsAll gen) (by unfold degree;omega)

end Foundations.Machine.Retain
