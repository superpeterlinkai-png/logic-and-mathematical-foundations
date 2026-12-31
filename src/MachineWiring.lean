import MachineSweep
set_option autoImplicit false

namespace Foundations.Machine
open Tableau
variable {I J : Type}

/-- A static assignment of the registers of a callee to registers in its
    caller. Unassigned registers retain their full contents. -/
structure Wiring (I J : Type) where
  read : I → J
  write : J → Option I
  law : ∀ i, write (read i) = some i

namespace Wiring
variable (w : Wiring I J) (b : Data J)

def embed (d : Data I) : Data J := fun j =>
  match w.write j with
  | none => b j
  | some i => d i

def project (v : View J) : View I := fun i => v (w.read i)

theorem observe (d : Data I) : w.project (view (w.embed b d)) = view d := by
  funext i
  simp only [project,view,embed,w.law]

def action (f : Ops I) : Ops J := fun v j =>
  match w.write j with
  | none => .keep
  | some i => f (w.project v) i

def link : Cmd I → Cmd J
  | .act f => .act (w.action f)
  | .seq p q => .seq (link p) (link q)
  | .branch f p q => .branch (f ∘ w.project) (link p) (link q)
  | .loop f p => .loop (f ∘ w.project) (link p)

theorem run {p : Cmd I} {d e : Data I} {n : Nat} (h : Exec p d e n) :
    Exec (w.link p) (w.embed b d) (w.embed b e) n := by
  induction h with
  | act f d =>
    rw [link]
    apply Fetch.act_eq;intro j
    simp only [action,observe]
    cases z : w.write j <;> simp only [embed,z,update,edit]
  | seq _ _ a c => exact .seq a c
  | yes e _ a => exact .yes (by rw [Function.comp_apply,observe,e]) a
  | no e _ a => exact .no (by rw [Function.comp_apply,observe,e]) a
  | done e => exact .done (by rw [Function.comp_apply,observe,e])
  | more e _ _ a c => exact .more (by rw [Function.comp_apply,observe,e]) a c

theorem bounded {p : Cmd I} {d e : Data I} {n : Nat} (h : Within p d e n) :
    Within (w.link p) (w.embed b d) (w.embed b e) n := by
  obtain ⟨k,h,l⟩ := h
  exact ⟨k,w.run b h,l⟩

end Wiring

namespace Sweep

def fetchPorts : Wiring Fetch.Reg (Reg Fetch.Reg) where
  read i := match i with
    | .query => .query
    | .ans => .ans
    | r => .aux r
  write i := match i with
    | .query => some .query
    | .ans => some .ans
    | .aux .query | .aux .ans => none
    | .aux r => some r
    | _ => none
  law i := by cases i <;> rfl

def lookup := fetchPorts.link Fetch.lookup

theorem fetch_frame (w c l s h d q : Word) (a : Cell) :
    fetchPorts.embed (mem (Fetch.start w []) c l s h [] d [] [])
      (Fetch.state w q [] [] false a) =
      mem (Fetch.start w []) c l s h [] d q (Fetch.slot a) := by
  funext i;cases i with
  | aux r => cases r <;> rfl
  | _ => rfl

theorem lookup_test {A : Type} [DecidableEq A] (key : A → Word)
    (inj : ∀ x y, key x = key y ↔ x = y) (xs : List (A × Bool)) (l : Word)
    (f : A → Meter.Bit) (h : ∀ x, (f x).1 = Tableau.LocalCost.Storage.decode xs x) :
    let w := Fetch.encode key xs
    Tests (Fetch.start w []) key lookup l f (8*w.length+5) := by
  intro w x c s b d
  have e := fetchPorts.bounded (mem (Fetch.start w []) c l s b [] d [] [])
    (Fetch.correct key inj xs x)
  rw [Fetch.start,Fetch.result] at e
  change Within _ (fetchPorts.embed (mem (Fetch.start w []) c l s b [] d [] [])
    (Fetch.state w (key x) [] [] false none))
    (fetchPorts.embed (mem (Fetch.start w []) c l s b [] d [] [])
    (Fetch.state w (key x) [] [] false (some (Tableau.LocalCost.Storage.decode xs x)))) _ at e
  rw [fetch_frame,fetch_frame,← h x] at e
  exact e.weaken (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Sweep
end Foundations.Machine
