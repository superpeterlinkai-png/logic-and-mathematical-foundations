import MachineDTDS
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Link
open Tableau TotalCost
variable {I : Type}

abbrev R (I : Type) := Sweep.Reg (Option I)

/-- Initially the input is on the source tape alone. -/
def raw (xs : Word) : Data (R I) := Sweep.mem (fun _ => []) [] [] xs [] [] [] [] []

def stage : Option Parser.Input → Data (R I)
  | none => raw []
  | some x => DTDS.prepared (holders (0 : Fin (x.extra+1))) x.formula

def reject : Cmd (R I) := .act fun _ i => match i with
  | .ans => .push false
  | _ => .keep

def valid (v : View (R I)) := (v (.aux none)).isSome

def backend (p : Cmd (R I)) := Cmd.branch valid (Sweep.solve p DTDS.root) reject
def main (pre p : Cmd (R I)) := Cmd.seq pre (backend p)

def scale (xs : Word) := tower (6*xs.length + 8)

/-- Two uniform implementation obligations. Neither the parser nor the
    logical specification is called by the machine transition function. -/
def Prepares (pre : Cmd (R I)) (a : Nat) :=
  ∀ xs, Within pre (raw xs) (stage (Parser.parse xs)) (scale xs ^ a)

def TestsAll (p : Cmd (R I)) (r : Nat) :=
  ∀ x : Parser.Input, DTDS.Retains p r (holders (0 : Fin (x.extra+1))) x.formula

theorem large (xs : Word) : 2 ≤ scale xs :=
  Nat.le_trans (show 2 ≤ tower 0 by decide) (TotalCost.mono (Nat.zero_le _))

theorem branch_valid (x : Parser.Input) :
    valid (view (stage (I:=I) (some x))) = true := rfl

theorem negative : Exec (reject (I:=I)) (raw [])
    (Sweep.mem (fun _ => []) [] [] [] [] [] [] [] [false]) 1 := by
  apply Fetch.act_eq;intro i;cases i <;> rfl

variable {p pre : Cmd (R I)} {a r j : Nat}

theorem answer {A J : Type} (g : SearchCost.Graph A J) (u : Data I) (key : A → Word) :
    ((Sweep.result u key g.root (g.survivors g.xs.length).1) .ans).head? = some g.run.1 := rfl

theorem dispatch (hp : TestsAll p r) (xs : Word) :
    ∃ d, Within (backend p) (stage (Parser.parse xs)) d (scale xs ^ (r+74) + 1) ∧
      (d .ans).head? = some (Pipeline.decideBits xs).1 := by
  rw [Pipeline.cost]
  dsimp only
  cases e : Parser.parse xs with
  | none =>
    have h := large xs
    have l : 0 < scale xs ^ (r+74) := Nat.pow_pos (by omega)
    exact ⟨_,⟨_,.no rfl negative,by omega⟩,rfl⟩
  | some x =>
    let d := holders (0 : Fin (x.extra+1))
    let g := TotalCost.machine d x.formula (points d x.formula)
    have h := Sweep.decide_run (DTDS.aux x.formula) DTDS.point g (hp x)
      (DTDS.root_test (DTDS.aux x.formula))
    have small : Keys.limit x.formula = scale xs := by
      rw [(Parser.parse_iff ..).mp e]
      rfl
    have b := Nat.le_trans (DTDS.time d x.formula r (Keys.cap_limit _))
      (Nat.pow_le_pow_left (Nat.le_of_eq small) (r+74))
    obtain ⟨k,z,le⟩ := h
    have a : g.run.1 = (Pipeline.after (some x)).1 := by
      apply Bool.eq_iff_iff.mpr
      exact (DTDS.answer d x.formula).trans (Preparation.by_bits (0 : Fin (x.extra+1))
        x.formula).1.symm
    have lower : ∀ n m l : Nat, n ≤ m → 2*m ≤ l → n+1 ≤ l+1 := by intros;omega
    dsimp only [g,DTDS.list,TotalCost.machine] at b le
    have e₁ := lower _ _ _ le b
    have e₂ := (answer g (DTDS.aux (I:=I) x.formula) DTDS.point).trans (congrArg some a)
    exact ⟨_,⟨k+1,.yes (branch_valid x) z,e₁⟩,e₂⟩

theorem whole (h : Prepares pre a) (hp : TestsAll p r) (xs : Word) :
    ∃ d, Within (main pre p) (raw xs) d
      (scale xs ^ a + (scale xs ^ (r+74) + 1) + 1) ∧
      (d .ans).head? = some (Pipeline.decideBits xs).1 := by
  obtain ⟨d,w,e⟩ := dispatch hp xs
  exact ⟨d,(h xs).seq w,e⟩

theorem cost {N : Nat} (h : 2 ≤ N) :
    2*(N^a+(N^(r+74)+1)+1) ≤ N^(max a (r+74)+3) := by
  let k := max a (r+74)
  have h₁ : N^a ≤ N^k := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have h₂ : N^(r+74) ≤ N^k := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have z : 0 < N^k := Nat.pow_pos (by omega)
  have x : 8*N^k ≤ N^(k+3) := by
    rw [Nat.add_comm k,Nat.pow_add]
    exact Nat.mul_le_mul (LocalCost.constCap 3 h (by decide)) (Nat.le_refl _)
  exact Nat.le_trans (by omega) x

variable [Enum I] [DecidableEq I]

theorem sufficient (h : Prepares pre a) (hp : TestsAll p r)
    (e : max a (r+74)+3 ≤ 2^j) (xs : Word) :
    let P := main pre p
    ∃ t ≤ tower (6*xs.length+8+j),
      let z := iter P.machine.step t (Stacks.lift (P.entry,raw xs))
      P.machine.halt z.1 = true ∧ z.2 .ans 0 = some (Pipeline.decideBits xs).1 ∧
        (z.2 .ans 0 = some true ↔
          ∃ m : Nat, 0 < m ∧ ∃ f : Agency.Formula (Fin m), xs=BitSyntax.packet f ∧ Sat f) := by
  obtain ⟨d,w,o⟩ := whole h hp xs
  have b := Nat.le_trans (cost (a:=a) (r:=r) (large xs))
    (TotalCost.absorb (6*xs.length+8) e)
  have t := (main pre p).bounded w
  refine ⟨_,b,?_⟩
  dsimp only
  rw [t]
  have v : (Stacks.lift ((main pre p).exit,d)).2 .ans 0 = some (Pipeline.decideBits xs).1 :=
    (head (d .ans)).trans o
  exact ⟨rfl,v,by rw [v,Option.some.injEq];exact (Pipeline.specification xs).1⟩

end Foundations.Machine.Link
