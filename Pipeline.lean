import RowTree
import OneLetter
import Parser
set_option autoImplicit false

namespace Foundations.Pipeline
open BitSyntax Parser Preparation TotalCost
variable {k r : Nat}

def after : Option Parser.Input → Meter.Bit
  | none => (false,0)
  | some v => search (Tableau.holders (0 : Fin (v.extra+1))) v.formula

def decideBits (xs : Bits) : Meter.Bit := Meter.seq (front xs) after

theorem cost (xs : Bits) :
    decideBits xs = ((after (parse xs)).1, (front xs).2 + (after (parse xs)).2 + 1) := rfl

theorem agrees (xs : Bits) : (decideBits xs).1 = (Parser.run xs).1 := by
  rw [cost,run_eq]
  cases parse xs with
  | none => rfl
  | some v => simp only [after,Parser.solve,search_eq]

theorem specification (xs : Bits) :
    ((decideBits xs).1=true ↔
      ∃ m : Nat, 0 < m ∧ ∃ f : Agency.Formula (Fin m), xs=packet f ∧ Tableau.Sat f) ∧
    (decideBits xs).2 ≤ tower (6*xs.length+8) := by
  refine ⟨by rw [agrees,accepts],?_⟩
  have b : (after (parse xs)).2 ≤ tower (6*xs.length+7) := by
    cases z : parse xs with
    | none => exact Nat.zero_le _
    | some v =>
      rw [(parse_iff ..).mp z]
      exact (by_bits _ _).2
  have a := front_bound xs
  have t : 6*xs.length+7 ≤ tower (6*xs.length+7) :=
    Nat.le_trans (Tableau.Bound.two_pow _) (Tableau.Bound.two_pow _)
  have h := Nat.mul_le_mul_left (tower (6*xs.length+7))
    (by omega : 2 ≤ tower (6*xs.length+7))
  rw [cost,show 6*xs.length+8=6*xs.length+7+1 by omega,tower_succ]
  dsimp only
  omega

theorem decoded (f : Agency.Formula (Fin (k+1))) :
    decideBits (packet f) =
      let s := search (Tableau.holders (0 : Fin (k+1))) f
      (s.1,2*(packet f).length+s.2+1) := by
  rw [cost,front_exact _ _ (roundtrip k f),roundtrip]
  rfl

theorem negative (f : Agency.Formula (Fin (k+1))) :
    (decideBits (packet f)).1 = false ↔ ¬Tableau.Sat f := by
  have e := (by_bits (0 : Fin (k+1)) f).1
  rw [← Bool.not_eq_true,decoded]
  dsimp only
  rw [e]

open TurnOrder.Challenge
variable {S : Type}

def instanceBits (D : TurnOrder.Challenge.Input k 1 r) : Bits := packet (OneLetter.formula D)

theorem lower (D : TurnOrder.Challenge.Input k 1 r) :
    ((decideBits (instanceBits D)).1=false ↔ D.Wins) ∧
    Definitions.limit (OneLetter.formula D) = 1 ∧ Encoding.depth (OneLetter.goal D) = 2 ∧
    (instanceBits D).length ≤ 2 + (13*TurnOrder.Challenge.Input.bound D.length+200)*13 := by
  obtain ⟨_,l,d,_,b⟩ := OneLetter.restricted D
  refine ⟨?_,l,d,b⟩
  exact (negative (k:=0) (OneLetter.formula D)).trans (OneLetter.restricted D).1.symm

theorem alternating (T : Alternating S) (D : TurnOrder.Challenge.Input k 1 r)
    (E : Presentation T.machine D) :
    (T.Accept T.start ↔ (decideBits (instanceBits D)).1=false) ∧
    (T.Accept T.start ↔ ¬Tableau.Sat (OneLetter.formula D)) ∧
    (decideBits (instanceBits D)).2 ≤ tower (6*(instanceBits D).length+8) :=
  ⟨(T.rows E).trans (lower D).1.symm,
    (T.rows E).trans (OneLetter.restricted D).1,(specification _).2⟩

end Foundations.Pipeline
