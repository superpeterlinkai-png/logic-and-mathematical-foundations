import TwoColumnResult
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau Wire Recall Recall.BForm Encoding BitSyntax Two.Grid Blocks Alternation
variable {A T Q Γ H : Type} {r : Nat}

/-- A one-letter, bounded-lookahead Boolean test. -/
inductive Local : BForm → Prop where
  | p : Local (atom 0)
  | step {a} : Local a → Local (next a)
  | no {a} : Local a → Local (neg a)
  | both {a b} : Local a → Local b → Local (conj a b)

theorem Local.imp {p q : BForm} (h : Local p) (g : Local q) : Local (implies p q) :=
  .no (.both h (.no g))

theorem Local.advance {p : BForm} (h : Local p) (n : Nat) : Local (adv n p) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .step ih

theorem Local.finite (n : Nat) (f : Fin n → BForm) (h : ∀ i, Local (f i)) : Local (allFin n f) := by
  induction n with
  | zero => exact Local.p.imp Local.p
  | succ _ ih => exact .both (h _) (ih _ (fun j => h j.castSucc))

theorem Local.emitted (pos : T → Nat) (f : Expr T) : Local (emit pos f) := by
  induction f with
  | atom a => exact Local.p.advance (pos a)
  | neg _ ih => exact .no ih
  | both _ _ ih jh => exact .both ih jh

/-- Exactly three global tests, without nested temporal global operators. -/
def SafetyShape (f : BForm) :=
  ∃ x y z a b t, Local x ∧ Local y ∧ Local z ∧ Local a ∧ Local b ∧ Local t ∧
    f=query (conj (conj x (conj y (always z))) (conj a (always b))) t

variable [Enum A] [DecidableEq A] (D : Tape A)

theorem Tape.safety (r : Nat) : SafetyShape (D.formula r) := by
  let L := layout A r
  have tick : Local Layout.mark := .both .p (.step .p)
  have later := tick.advance L.width
  exact ⟨Layout.mark,_,_,_,_,_,tick,
    Local.finite (L.width-1) (fun j => neg (adv (j.val+1) Layout.mark))
      (fun j => .no (tick.advance (j.val+1))),
    .both (tick.imp later) (later.imp tick),
    Local.emitted L.pos (D.init r),tick.imp (Local.emitted L.pos (D.runRule r)),
    Local.emitted id (anyE L.trigger Enum.vals),rfl⟩

theorem Tape.lower_width {s : Slice H} {v : Val H} {h : H}
    (m : Memory s) (e : dst s v (D.formula r) 0 h) :
    ∃ f : Fin (2^r) → H, (∀ i, s 0 h (f i)) ∧ ∀ i j, f i=f j → i=j := by
  obtain ⟨R,g⟩ := Tape.extract (D.codec r) m e
  have see (i : Fin (2^r)) := Tape.covered g ⟨h,(m.eqv 0).refl h⟩ i.val i.isLt
  let f (i : Fin (2^r)) := Classical.choose (see i)
  have z (i : Fin (2^r)) : (R (f i)).j=i.val := Classical.choose_spec (see i)
  refine ⟨fun i => (f i).val,fun i => (f i).property,?_⟩
  intro i j u
  have y : f i=f j := Subtype.eq u
  exact Fin.ext ((z i).symm.trans (by rw [y,z]))

theorem Tape.minimum (r : Nat) (p : D.Safe (2^r)) :
    (∃ v : Val (Fin (2^r)), dst (fun _ _ _ => True) v (D.formula r) 0 ⟨0,Nat.two_pow_pos _⟩) ∧
    ∀ {S : Type} {s : Slice S} {v : Val S} {h : S},
      Memory s → dst s v (D.formula r) 0 h →
        ∃ f : Fin (2^r) → S, (∀ i, s 0 h (f i)) ∧ ∀ i j, f i=f j → i=j :=
  ⟨Tape.model (D.codec r) (Nat.two_pow_pos _) p,fun m e => D.lower_width m e⟩

variable {L : Language}

theorem sharp (h : ExpSpace L) :
    ∃ (F : List Bool → BForm) (encode : List Bool → List Bool) (q : Nat → Nat),
      IsPoly q ∧ ∀ x, SafetyShape (F x) ∧ ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨Q,Γ,eq,eg,dq,dg,M,p,hp,e⟩ := h
  obtain ⟨a,rfl⟩ := Arithmetic.reify hp
  exact ⟨fun x => (fromProgram M x).formula (a.width x),
    fun x => (fromProgram M x).packet (a.width x),_,polynomial (Cell Q Γ) hp,
    fun x => ⟨Tape.safety _ _,reduce e x _ (a.width_eq x)⟩⟩
end Foundations.TwoColumn
