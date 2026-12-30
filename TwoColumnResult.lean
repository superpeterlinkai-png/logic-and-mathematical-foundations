import TwoColumnSize
import TwoColumnMachine
import AlternationArithmetic
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau Wire Recall Encoding BitSyntax Two.Grid Blocks Alternation
variable {A Q Γ I : Type} [Enum A] [DecidableEq A]

def width (A : Type) [Enum A] (r : Nat) := 2*Wire.size A r+3

def nodeBudget (A : Type) [Enum A] (n r : Nat) :=
  let b := width A r
  b*(b+6)+2*b+140+(Tape.initBudget A n r+Tape.ruleBudget A r)*(2*b+1)+
    TwoColumn.count A*(3*b+10)

def packetBudget (A : Type) [Enum A] (n r : Nat) := 2+nodeBudget A n r*13

namespace Tape
variable (D : Tape A)

theorem formula_size (r n : Nat) (e : D.input.length≤n) :
    nodes (D.formula r)≤nodeBudget A n r := by
  let L := layout A r
  have a := L.valid_size (D.init r) (D.runRule r)
  have b := L.ask_size
  have z := Nat.mul_le_mul_right (2*L.width+1) (Nat.add_le_add (D.init_size r n e) (D.run_size r))
  change nodes (L.valid (D.init r) (D.runRule r))+
    (nodes L.askForm+(1+1+1+1)+1+1+1+5+1+1)+1+1≤
    L.width*(L.width+6)+2*L.width+140+(initBudget A n r+ruleBudget A r)*(2*L.width+1)+
    TwoColumn.count A*(3*L.width+10)
  omega

def packet (r : Nat) := BitSyntax.packet (embed (Fin 1) (D.formula r))

theorem packet_size (r n : Nat) (e : D.input.length≤n) :
    (D.packet r).length ≤ packetBudget A n r := by
  have z := (BitSyntax.bytes (embed (Fin 1) (D.formula r)) []
    (Nat.le_of_eq (D.form r).2.2)).2
  rw [Integration.embed_size,List.length_nil] at z
  have h := D.formula_size r n e
  rw [packet,BitSyntax.packet,BitSyntax.unary_length,packetBudget]
  omega
end Tape

def budget (A : Type) [Enum A] (p : Nat → Nat) (n : Nat) :=
  packetBudget A (n+1) (radius p n)

theorem polynomial (A : Type) [Enum A] {p : Nat → Nat} (h : IsPoly p) :
    IsPoly (budget A p) := by
  have t := radius_poly h
  have d {f : Nat → Nat} (a : IsPoly f) :
      IsPoly (fun n => TurnOrder.Challenge.Tape.budget (TwoColumn.count (View A)) (f n)) :=
    .add a (.mul (.const _) (.add a (.const 10)))
  have b : IsPoly (fun n => width A (radius p n)) :=
    .add (.mul (.const 2) (.add (.add (.const (1+2*TwoColumn.count A))
      (.mul (.const 2) t)) (.const _))) (.const 3)
  have a : IsPoly (fun n => bitBudget (radius p n)) :=
    .add (.const 6) (.mul t (.add (.const 60) (.mul (.const 8) t)))
  have i : IsPoly (fun n => Tape.initBudget A (n+1) (radius p n)) :=
    .add (.add (.const 7) (.mul (.const 3) t))
      (d (.add (.const 6) (.mul (.add .id (.const 1)) (.add (.const 26) (.mul (.const 6) t)))))
  have s : IsPoly (fun n => Tape.ruleBudget A (radius p n)) :=
    .add (.add (.mul (.const 2) a) (.const 2)) (d (d
      (.add (.add (.const 124) (.mul (.const 18) t)) (.mul (.const (TwoColumn.count A))
        (.add (.add (.const 121) (.mul (.const 8) t)) (.mul (.const 6) a))))))
  have g : IsPoly (fun n => nodeBudget A (n+1) (radius p n)) :=
    .add (.add (.add (.add (.mul b (.add b (.const 6))) (.mul (.const 2) b)) (.const 140))
      (.mul (.add i s) (.add (.mul (.const 2) b) (.const 1))))
      (.mul (.const (TwoColumn.count A)) (.add (.mul (.const 3) b) (.const 10)))
  exact .add (.const 2) (.mul g (.const 13))

structure ReductionAt (yes : Bool) (f : BForm) (bits : List Bool) (bound : Nat) : Prop where
  exactShape : ∃ valid ask, f=query valid ask ∧ depth valid=0 ∧ depth ask=0
  single : extent f=1
  two : (BinaryTree.scopes f).length=2 ∧ depth f=2
  decision : ∀ {I : Type} [DecidableEq I] [Enum I], I → (Tableau.Sat (embed I f) ↔ yes=true)
  encoded : bits=BitSyntax.packet (embed (Fin 1) f)
  answer : (Pipeline.decideBits bits).1=yes
  size : bits.length≤bound

variable [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]
variable {M : Program Q Γ} {p : Nat → Nat} {L : Language}

theorem reduce (h : DecidesInSpace M p L) (x : List Bool) (r : Nat)
    (e : r=radius p x.length) :
    ReductionAt (L x) ((fromProgram M x).formula r) ((fromProgram M x).packet r)
      (budget (Cell Q Γ) p x.length) := by
  subst r
  let D := fromProgram M x
  let k := radius p x.length
  have z {I : Type} [DecidableEq I] [Enum I] (i : I) :=
    (D.reduction k i).trans (space_iff M x h)
  have y := (D.codec k).plain
  obtain ⟨a,b,c⟩ := D.form k
  refine ⟨⟨_,_,rfl,y.1,y.2.1⟩,c,⟨a,b⟩,fun i => z i,rfl,?_,D.packet_size k _ (M.word_size x)⟩
  have q := (Pipeline.negative (k:=0) (embed (Fin 1) (D.formula k))).trans
    (not_congr (z (0 : Fin 1)))
  change (Pipeline.decideBits (D.packet k)).1=L x
  change (Pipeline.decideBits (D.packet k)).1=false ↔ ¬L x=true at q
  cases e : (Pipeline.decideBits (D.packet k)).1 <;> cases g : L x <;> simp_all

theorem lower (h : ExpSpace L) :
    ∃ (F : List Bool → BForm) (encode : List Bool → List Bool) (q : Nat → Nat),
      IsPoly q ∧ ∀ x, ReductionAt (L x) (F x) (encode x) (q x.length) := by
  obtain ⟨Q,Γ,eq,eg,dq,dg,M,p,hp,e⟩ := h
  obtain ⟨a,rfl⟩ := Arithmetic.reify hp
  exact ⟨fun x => (fromProgram M x).formula (a.width x),
    fun x => (fromProgram M x).packet (a.width x),_,polynomial (Cell Q Γ) hp,
    fun x => reduce e x _ (a.width_eq x)⟩
end Foundations.TwoColumn
