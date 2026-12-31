import RetainPrintCode

set_option autoImplicit false
namespace Foundations.Machine.PrintLower
open TraceGame Recall Encoding OneLetter Poly Blocks TurnOrder.Challenge

theorem coded_conj (p q : BForm) :
    coded (.conj p q) = BitSyntax.unary 2 [] ++ (coded p ++ coded q) :=
  raw_conj (enc (Three.rename p)) (enc (Three.rename q))

theorem concat_map {A B : Type} (f : B → Word) (g : A → B) (xs : List A) :
    Front.concat f (xs.map g) = Front.concat (fun x => f (g x)) xs := by
  induction xs <;> simp [Front.concat, *]

theorem coded_all (n : Nat) (f : Fin n → BForm) :
    coded (allFin n f) = Front.concat (fun i => BitSyntax.unary 2 [] ++ coded (f i))
      (BitSyntax.agentsList n) ++ coded truth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allFin,coded_conj,BitSyntax.agentsList,Front.concat,concat_map,ih]
    simp only [List.append_assoc]

variable {c : Ctx} {k : c.X → Nat}

theorem Coded.all (a : Num c k) {p : ∀ x : c.X, Fin (k x) → BForm}
    (h : Coded (child c k) (fun z => p z.1 z.2)) :
    Coded c (fun x => allFin (k x) (p x)) :=
  Can.eq ((Can.desc a ((Can.lit _ (BitSyntax.unary 2 [])).cat h)).cat
    (Can.lit _ (coded truth))) (fun x => (coded_all (k x) (p x)).symm)

theorem Coded.always {p : c.X → BForm} (h : Coded c p) :
    Coded c (fun x => Blocks.always (p x)) :=
  (h.neg.untilF (Coded.lit c truth)).neg

theorem Coded.clock (a : Num c k) : Coded c (fun x => clockRule (k x)) := by
  have t := Coded.lit c (.atom 1)
  have u := t.adv (a.add (.const c 1))
  have w := ((Coded.lit (child c k) (.atom 1)).adv (a.index.add (.const _ 1))).neg
  have y := Coded.all a (p:=fun _ i => .neg (Blocks.adv (i.val+1) (.atom 1))) w
  exact t.conj (y.conj ((t.implies u).conj (u.implies t)).always)

variable {u : ∀ x : c.X, Finite (k x) 2} {f g : ∀ x : c.X, Finite (k x) 1}

theorem Emit.main (a : Num c k) (h : Emit c u) : Coded c (fun x => Three.main (u x)) :=
  (Coded.lit c (.neg (.atom 0))).conj ((Coded.clock a).conj
    ((Coded.lit c (sometimes stop)).implies h.coded.neg))

theorem Emit.full (a : Num c k) (h : Emit c u) : Raw c (fun x => Three.full (u x)) := by
  have word := (Raw.lit c rule).conj ((Raw.lit c Three.copyRule).conj (h.main a).raw)
  exact ((Raw.lit c Three.uniform).conj (word.conj (Raw.lit c Three.splitRule))).box

theorem Emit.packet (a : Num c k) (h : Emit c u) :
    Can c (fun x => BitSyntax.packet (embed (Fin 1) (Three.full (u x)))) :=
  (Can.lit c (BitSyntax.unary 1 [])).cat (h.full a)

theorem test_emit (a : Num c k) (h : Print c f) (l : Print c g) :
    Emit c (fun x => test (f x) (g x)) := by
  have b := Emit.reply 0 a
  have no := ((b.conj b.neg).neg.untilF b).neg
  have gate := (b.conj b.neg).neg.next a
  have first := b.neg.untilF (b.conj gate.neg)
  exact ((no.conj h.emit).neg.conj (first.conj l.emit).neg).neg

theorem test_bits (a : Num c k) (h : Print c f) (l : Print c g) :
    Can c (fun x => BitSyntax.packet (embed (Fin 1) (Three.full (test (f x) (g x))))) :=
  (test_emit a h l).packet a

theorem output_bits {r : c.X → Nat} (D : ∀ x : c.X, Input (k x) 1 (r x))
    (a : Num c k) (h : Emit c (fun x => (D x).output)) :
    Can c (fun x => Three.bits (D x)) := h.packet a

end Foundations.Machine.PrintLower
