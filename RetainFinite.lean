import RetainSingle
set_option autoImplicit false
namespace Foundations.Machine.Single
open Tableau
attribute [local instance] Enum.eqDec
variable {I Q : Type} [Enum I] [DecidableEq I]

def opEq : DecidableEq Op := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl |
    (rw [Op.push.injEq];infer_instance) | exact isFalse (by intro h;cases h)

attribute [local instance] opEq

/-- Compare finite control positions without an equality test on programs
    supplied by the caller. At an action or a guard all observations are finite. -/
def cmdEq : (p q : Cmd I) → Decidable (p = q)
  | .act f, .act g => by rw [Cmd.act.injEq];infer_instance
  | .seq p q, .seq r s => by
    letI := cmdEq p r
    letI := cmdEq q s
    rw [Cmd.seq.injEq];infer_instance
  | .branch a p q, .branch b r s => by
    letI := cmdEq p r
    letI := cmdEq q s
    rw [Cmd.branch.injEq];infer_instance
  | .loop a p, .loop b q => by
    letI := cmdEq p q
    rw [Cmd.loop.injEq];infer_instance
  | .act _, .seq _ _ | .act _, .branch _ _ _ | .act _, .loop _ _
  | .seq _ _, .act _ | .seq _ _, .branch _ _ _ | .seq _ _, .loop _ _
  | .branch _ _ _, .act _ | .branch _ _ _, .seq _ _ | .branch _ _ _, .loop _ _
  | .loop _ _, .act _ | .loop _ _, .seq _ _ | .loop _ _, .branch _ _ _ =>
      isFalse (by intro h;cases h)

def pcEq (p : Cmd I) : DecidableEq p.PC :=
  letI : DecidableEq (Cmd I) := cmdEq
  inferInstanceAs (DecidableEq {l // l ∈ ([] : Cmd.Code I)::p.sites []})

def stateEq (p : Cmd I) : DecidableEq (State I p.PC) :=
  letI := pcEq p
  inferInstance

end Foundations.Machine.Single
