import ColumnPrintInitial
import RetainOutput

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.TwoColumn
open Machine Machine.Poly Machine.PrintLower Alternation Tableau Wire Recall Blocks
variable {c : Ctx} {r : c.X → Nat} {w : c.X → Word} {Q Γ : Type}
variable [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]

namespace Print

theorem clock (A : Type) [Enum A] [DecidableEq A] (a : Num c r) :
    Raw c (fun x => (layout A (r x)).clock) := by
  have k := width_pred A a
  have t := Raw.lit c Layout.mark
  have u := t.adv (width_num A a)
  have g := ((Raw.lit _ Layout.mark).adv (k.index.add (.const _ 1))).neg
  have y := Raw.all k (fun _ j => .neg (adv (j.val+1) Layout.mark)) g
  exact t.conj (y.conj ((t.implies u).conj (u.implies t)).always)

theorem valid (M : Program Q Γ) (a : Num c r) (p : ∀ x, 0<r x) (h : Can c w) :
    Raw c (fun x => (fromProgram M (w x)).valid (r x)) := by
  have u := init M a p h
  have v := run (fromProgram M []) a p
  exact (clock (Cell Q Γ) a).conj (Raw.conj u ((Raw.lit c Layout.mark).implies v).always)

theorem formula (M : Program Q Γ) (a : Num c r) (p : ∀ x, 0<r x) (h : Can c w) :
    Raw c (fun x => (fromProgram M (w x)).formula (r x)) :=
  ((valid M a p h).conj ((ask (Cell Q Γ) a).implies (Raw.lit c (.neg (.box (.atom 0))))).always).box

/-- The header specifies exactly one agent. The body is the original tree,
    including both occurrences of historical necessity. -/
theorem packet (M : Program Q Γ) (a : Num c r) (p : ∀ x, 0<r x) (h : Can c w) :
    Can c (fun x => (fromProgram M (w x)).packet (r x)) :=
  (Can.lit c (BitSyntax.unary 1 [])).cat (formula M a p h)

end Print

/-- A single transducer and a single time polynomial for all inputs, with
    the output replacing the input at the first halt and the head at zero. -/
theorem print_origin (M : Program Q Γ) {p : Nat → Nat} (hp : IsPoly p) :
    Single.AtOrigin (fun x => (fromProgram M x).packet (radius p x.length)) := by
  have n := Num.poly (radius_poly hp) (Num.length Can.source)
  exact Single.print_origin (Print.packet M n (fun _ => by unfold radius;omega) Can.source)

/-- Polynomial time and the polynomial packet-size bound are proved
    independently for the very same family as in sharp. -/
theorem print_sharp {L : Language} (h : ExpSpace L) :
    ∃ (F : List Bool → BForm) (encode : List Bool → List Bool) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, SafetyShape (F x) ∧ ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨Q,Γ,eq,eg,dq,dg,M,p,hp,e⟩ := h
  exact ⟨fun x => (fromProgram M x).formula (radius p x.length),_,_,
    print_origin M hp,polynomial (Cell Q Γ) hp,
    fun x => ⟨Tape.safety _ _,reduce e x _ rfl⟩⟩

end Foundations.TwoColumn
