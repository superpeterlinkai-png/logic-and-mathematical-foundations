import CellClass
import CellGraph

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.Machine.Single
open Tableau Alternation
variable {I Q : Type} [Enum I] [DecidableEq I] [Enum Q]
variable (P : Stacks I Q) (q₀ : Q) (src out : I)
local notation "M" => compile P q₀ src out

/-- With a live initial control, the very first pass visits every input
    position and its right blank. The inclusive cap is attained. -/
theorem visits_input (x : Word) (live : P.halt q₀ = false) (j : Nat) (h : j ≤ x.length) :
    ((M).run x j).head = j := by
  let d := input src x
  let z := P.delta q₀ (col d 0)
  have nonempty (k : Nat) (l : k < x.length) : col d k ≠ noneAt := by
    intro eq
    have le := (empty_iff ..).mp eq src
    simp only [d,input,if_pos rfl] at le
    exact Nat.not_le_of_gt l le
  have go (i : Nat) (l : i+1 ≤ x.length) :
      (M).run x (i+1) = outward z.1 d z.2 (i+1) := by
    induction i with
    | zero =>
      rw [Program.run,Program.run,initial,initial_step P q₀ src out q₀ _ live,forward_eq,
        if_neg (nonempty 0 l)]
    | succ i ih =>
      rw [Program.run,ih (by omega),right_step P q₀ src out _ _ _ _ (Nat.succ_pos _),
        forward_eq,if_neg (nonempty _ l)]
  cases j with
  | zero => rfl
  | succ j => rw [go j h];rfl

end Foundations.Machine.Single

namespace Foundations.Machine.CellChecks
open Tableau Single

def temporary : Cmd Bool := .seq (.act fun _ _ => .push true) (.act fun _ _ => .pop)

theorem peak :
    let data : Data Bool := fun _ => []
    Fits data 0 ∧ Exec temporary data data 3 ∧
      Space temporary data data 1 ∧ ¬Space temporary data data 0 := by
  intro data
  have lo : Fits data 0 := fun _ => Nat.zero_le _
  have hi := lo.larger (Nat.zero_le 1)
  have mid : Fits (fun _ : Bool => [true]) 1 := fun _ => Nat.le_refl _
  refine ⟨lo,Exec.seq (n:=1) (m:=1) (u:=fun _ => [true]) (.act _ _) (.act _ _),
    Space.seq (u:=fun _ => [true]) (.act _ _ hi mid) (.act _ _ mid hi),?_⟩
  intro e
  cases e with
  | seq a _ =>
    cases a with
    | act _ _ _ z => exact Nat.not_succ_le_zero 0 (z false)

def identity : Cmd Bool := .act fun _ _ => .keep

theorem last_blank (x : Word) :
    Space identity (input false x) (input false x) x.length ∧
    (compile identity.stack identity.entry false false |>.run x x.length).head = x.length :=
  ⟨Space.keep (input_fits _ _ (Nat.le_refl _)),visits_input identity.stack identity.entry false false x rfl _ (Nat.le_refl _)⟩

end Foundations.Machine.CellChecks

namespace Foundations.Machine.Bounded.Savitch
open Breakpoint Bits Stack Front
variable {w : Nat}

/-- Delimiters separate arbitrary binary strings, including empty ones. -/
theorem split_pair (a b c d : Word) : pair a b = pair c d ↔ a=c ∧ b=d := by
  induction a generalizing c with
  | nil => cases c <;> simp [pair,Fetch.field]
  | cons x a ih =>
    cases c with
    | nil => simp [pair,Fetch.field]
    | cons y c =>
      change (true::x::pair a b) = (true::y::pair c d) ↔ _
      simp only [List.cons.injEq,true_and,ih,and_assoc]

theorem count_eq (i j : Fin (2^w+1)) : indexCode i = indexCode j ↔ i=j := by
  rcases i with ⟨u,h⟩
  rcases j with ⟨v,g⟩
  cases u <;> cases v <;> simp only [indexCode,Fin.mk.injEq,List.cons.injEq,Bits.inj] <;> simp

theorem depth_eq (i j : Fin (w+1)) : bars i.val = bars j.val ↔ i=j := by
  refine ⟨fun e => Fin.ext ?_,fun e => by rw [e]⟩
  simpa only [bars_len] using congrArg List.length e

theorem pending_eq (l r : List (Wait w)) : pending l = pending r ↔ l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp [pending,frameWord]
  | cons a l ih =>
    cases r with
    | nil => simp [pending,frameWord]
    | cons b r =>
      cases a; cases b
      simp only [pending,frameWord,List.cons.injEq,split_pair,depth_eq,Bits.inj,Wait.mk.injEq,ih]
      constructor
      · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      · rintro ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem faithful (s t : State w) : code s = code t ↔ s=t := by
  obtain ⟨u,l⟩ := s
  obtain ⟨v,r⟩ := t
  cases u <;> cases v <;>
    simp [code,retWord,activeWord,split_pair,depth_eq,Bits.inj,count_eq,pending_eq,and_assoc]

end Foundations.Machine.Bounded.Savitch

namespace Foundations.Machine.CellChecks
open Bounded Breakpoint Alternation

/-- Width zero still names one vertex. All three path checks are reflexive.
    The graph accepts precisely when the input bit enables its only edge. -/
def bit (x : Word) := x.head?.getD false

def singleton (x : Word) : Search (Fin (2^0)) :=
  ⟨fun _ => True,fun _ _ => bit x = true,fun _ => True,fun _ => True⟩

instance stepDec (x : Word) : DecidableRel (singleton x).edge :=
  fun _ _ => inferInstanceAs (Decidable (bit x = true))
instance startDec (x : Word) : DecidablePred (singleton x).start := fun _ => isTrue trivial
instance firstDec (x : Word) : DecidablePred (singleton x).first := fun _ => isTrue trivial
instance secondDec (x : Word) : DecidablePred (singleton x).second := fun _ => isTrue trivial

theorem width_zero : RealizableSearch List.length id (fun _ => 0) singleton := by
  have width : K (List.length (α:=Bool)) id (fun _ => Front.bars 0) :=
    (K.source (Small.id List.length)).lit []
  obtain ⟨link,_⟩ := K.index_inputs (w:=fun _ => 0) width
  obtain ⟨base,_,_⟩ := K.ends_inputs (w:=fun _ => 0) width
  exact ⟨width,Bit.const link.base true,Bit.const link.base true,Bit.const link.base true,
    base.base.head.eq (fun i => by
      change bit i.1 = decide (bit i.1 = true)
      cases bit i.1 <;> rfl)⟩

theorem needs_edge (x : Word) : (singleton x).check = bit x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Search.check,scan_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,e,_⟩
    exact e
  · intro e
    let z : Fin (2^0) := ⟨0,by decide⟩
    have r : (singleton x).reach 0 z z = true :=
      decide_eq_true (show z=z ∨ (singleton x).edge z z from Or.inl rfl)
    exact ⟨z,z,z,z,trivial,trivial,trivial,r,r,e,r⟩

theorem one_vertex_machine : Single.StandardSpace bit := by
  obtain ⟨p,q,h,w⟩ := K.fixed (width_zero.check.eq needs_edge)
  exact Tiny.standardSpace p h w

end Foundations.Machine.CellChecks
