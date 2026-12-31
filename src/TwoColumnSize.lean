import TwoColumnCodec
set_option autoImplicit false
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau Wire Recall Recall.BForm Encoding BitSyntax Two.Grid Blocks
variable {A T U : Type} {r : Nat}

theorem emit_size (pos : T → Nat) (f : Expr T) (m : Nat) (h : ∀ i, pos i ≤ m) :
    nodes (emit pos f) ≤ f.weight*(m+1) := by
  induction f with
  | atom a => simp only [emit,adv_size,nodes,Expr.weight,Nat.one_mul];have e := h a;omega
  | neg _ ih | both _ _ ih jh =>
    simp only [emit,nodes,Expr.weight,Nat.add_mul,Nat.one_mul];omega

theorem every_size [Inhabited T] (f : U → Expr T) (xs : List U)
    {b : Nat} (h : ∀ i, (f i).weight ≤ b) : (every f xs).weight ≤ 6+xs.length*(b+1) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.add_zero,every];exact TurnOrder.Challenge.Tape.const_size _ _
  | cons a xs ih =>
    rw [every,Expr.weight,List.length_cons,Nat.succ_mul]
    have z := h a
    omega

theorem iff_size (p q : Expr T) :
    (iffE p q).weight=2*p.weight+2*q.weight+7 := by
  simp only [iffE,Expr.weight];omega

namespace Layout
variable (L : Layout T A)

theorem clock_size : nodes L.clock ≤ L.width*(L.width+6)+2*L.width+70 := by
  have h := all_size (L.width-1) (L.width+5) (fun j => neg (adv (j.val+1) mark))
    (by intro j;rw [nodes,adv_size];change 4+(j.val+1)+1≤_;omega)
  have y := Nat.mul_le_mul_right (L.width+6) (Nat.sub_le L.width 1)
  rw [show L.width+5+1=L.width+6 by omega] at h
  have z := adv_size L.width mark
  change nodes (adv L.width mark)=4+L.width at z
  change 4+(nodes (allFin (L.width-1) (fun j => neg (adv (j.val+1) mark)))+
    (((4+(nodes (adv L.width mark)+1)+1+1)+((nodes (adv L.width mark)+(4+1)+1+1))+1+1+5+1+1))+1)+1≤_
  omega

theorem pos_size (p : Bool × T) : L.pos p ≤ 2*L.width := by
  have h := L.room p.2
  unfold pos
  split <;> omega

theorem valid_size (i s : Expr (Bool × T)) :
    nodes (L.valid i s) ≤ L.width*(L.width+6)+2*L.width+100+
      (i.weight+s.weight)*(2*L.width+1) := by
  have a := emit_size L.pos i _ L.pos_size
  have b := emit_size L.pos s _ L.pos_size
  have c := L.clock_size
  change nodes L.clock+(nodes (emit L.pos i)+
    (4+(nodes (emit L.pos s)+1)+1+1+1+5+1+1)+1)+1≤_
  rw [Nat.add_mul]
  omega

theorem ask_list_size (xs : List A) :
    nodes (emit id (every (fun a => .neg (L.trigger a)) xs)) ≤
      6+xs.length*(3*L.width+10) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.add_zero];change 5≤6;decide
  | cons a xs ih =>
    have y := L.room (L.ask a)
    rw [every,emit,nodes,emit,nodes,List.length_cons,Nat.succ_mul]
    have q : nodes (emit id (L.trigger a)) ≤ 3*L.width+6 := by
      simp only [trigger,emit,id_eq,adv_size,nodes];omega
    omega

theorem ask_size [Enum A] : nodes L.askForm ≤ 7+TwoColumn.count A*(3*L.width+10) := by
  rw [askForm,anyE,emit,nodes]
  have h := L.ask_list_size Enum.vals
  unfold TwoColumn.count
  omega
end Layout

namespace Wire
variable [Enum A]

def bitBudget (r : Nat) := 6+r*(60+8*r)
theorem eq_size (f g : Nat → Form A r) (u : ∀ i, i<r → (f i).weight≤25+4*r)
    (v : ∀ i, i<r → (g i).weight≤1) : (eqBits f g).weight ≤ bitBudget r := by
  have z : ∀ i : Fin r, (iffE (f i.val) (g i.val)).weight ≤ 59+8*r := by
    intro i
    rw [iff_size]
    have a := u _ i.isLt
    have b := v _ i.isLt
    omega
  have h := every_size _ Enum.vals z
  have e : (Enum.vals (A:=Fin r)).length=r := BitSyntax.count
  rw [e,show 59+8*r+1=60+8*r by omega] at h
  exact h

theorem inc_size (b : Bool) (i : Nat) (h : i<r) :
    (inc (A:=A) (r:=r) b i).weight ≤ 25+4*r := by
  rw [inc,Expr.weight,iff_size,item,Expr.weight]
  have z := TurnOrder.Challenge.Tape.ones_size (addr (A:=A) (r:=r) false b) i
  omega

theorem same_size : (same (A:=A) (r:=r)).weight≤bitBudget r :=
  eq_size _ _ (fun _ _ => by change 1≤_;omega) (fun _ _ => Nat.le_refl _)
theorem step_size : (countUp (A:=A) (r:=r)).weight≤bitBudget r :=
  eq_size _ _ (inc_size _) (fun _ _ => Nat.le_refl _)
theorem fixed_size : (fixed (A:=A) (r:=r)).weight≤bitBudget r :=
  eq_size _ _ (fun _ _ => by change 1≤_;omega) (fun _ _ => Nat.le_refl _)
theorem before_size (b : Bool) :
    (before (A:=A) (r:=r) b).weight ≤ 8+2*r+bitBudget r := by
  have z := TurnOrder.Challenge.Tape.ones_size (addr (A:=A) (r:=r) false b) r
  have q := eq_size (inc (A:=A) (r:=r) b) (item (!b)) (inc_size _) (fun _ _ => Nat.le_refl _)
  rw [before,Expr.weight,Expr.weight,last];omega
end Wire

namespace Tape
variable [Enum A] (D : Tape A)
open TurnOrder.Challenge.Tape

theorem test_size (b : Bool) : (test (A:=A) (r:=r) b).weight≤6 := const_size _ _

theorem select_size (b : Bool) (f : View A → Form A r)
    {n : Nat} (h : ∀ y, (f y).weight≤n) :
    (D.select b f).weight≤budget (count (View A)) n := table_size _ _ _ _ h

variable [DecidableEq A]

def initBudget (A : Type) [Enum A] (n r : Nat) :=
  7+3*r+budget (count (View A)) (6+n*(26+6*r))

theorem init_size (r n : Nat) (h : D.input.length≤n) : (D.init r).weight ≤ initBudget A n r := by
  rw [init,Expr.weight,zero]
  have u := addr_size (Wire.addr (A:=A) (r:=r) false false) 0 r
  unfold initBudget
  rw [show 7+3*r+budget (count (View A)) (6+n*(26+6*r)) =
    (6+3*r)+budget (count (View A)) (6+n*(26+6*r))+1 by omega]
  apply Nat.add_le_add_right
  exact Nat.add_le_add u (D.select_size _ _ (fun y =>
    Nat.le_trans (word_size _ _ _ _ _ _ (fun a => test_size _))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)))

theorem branch_size (p : Form A r) (f : Bool → Form A r) :
    (branch p f).weight=2*p.weight+(f true).weight+(f false).weight+8 := cond_size .. 

theorem delta_size (a b : View A) (r : Nat) : (D.delta (r:=r) a b).weight ≤ 84+14*r := by
  have u := addr_size (Wire.addr (A:=A) (r:=r) false true) 0 r
  have z := ones_size (Wire.addr (A:=A) (r:=r) false true) r
  have t (l : Bool) :
      (branch (last true) (fun right => test (A:=A) (r:=r) (decide
        (b.c=D.step l (if l then a.c else a.l) a.c (if right then D.blank else a.r))))).weight≤32+4*r := by
    rw [branch_size,last]
    have q := test_size (A:=A) (r:=r) (decide
      (b.c=D.step l (if l then a.c else a.l) a.c D.blank))
    have v := test_size (A:=A) (r:=r) (decide
      (b.c=D.step l (if l then a.c else a.l) a.c a.r))
    simp only [if_true,Bool.false_eq_true,if_false]
    omega
  rw [delta,branch_size,zero]
  have d := t true
  have e := t false
  omega

theorem move_size (a b : View A) (r : Nat) : (D.move (r:=r) a b).weight ≤ 110+18*r := by
  have h := D.delta_size a b r
  have z := ones_size (Wire.addr (A:=A) (r:=r) false false) r
  have t := test_size (A:=A) (r:=r) (decide (b=a))
  rw [move,branch_size,last]
  simp only [if_true,Bool.false_eq_true,if_false]
  omega

theorem signals_size (a : View A) (y : A) (r : Nat) :
    (signals (r:=r) a y).weight≤120+8*r+6*bitBudget r := by
  have t (b : Bool) := test_size (A:=A) (r:=r) b
  have c := t (decide (a.c=y))
  have l := t (decide (a.l=y))
  have u := t (decide (a.r=y))
  have x := before_size (A:=A) (r:=r) false
  have z := before_size (A:=A) (r:=r) true
  have s := same_size (A:=A) (r:=r)
  rw [signals,Expr.weight,iff_size,iff_size]
  have d := fun (x y : Form A r) =>
    (show (orE x y).weight=x.weight+1+(y.weight+1)+1+1 from rfl)
  rw [d,Expr.weight,Expr.weight,Expr.weight,Expr.weight]
  change 2*(1+1)+2*((same (A:=A) (r:=r)).weight+(test (decide (a.c=y)) : Form A r).weight+1)+7+
    (2*1+2*((before (A:=A) (r:=r) false).weight+(test (decide (a.l=y)) : Form A r).weight+1+1+
      ((before (A:=A) (r:=r) true).weight+(test (decide (a.r=y)) : Form A r).weight+1+1)+1+1)+7)+1≤_
  omega

def ruleBudget (A : Type) [Enum A] (r : Nat) :=
  2*bitBudget r+2+budget (count (View A)) (budget (count (View A))
    (124+18*r+count A*(121+8*r+6*bitBudget r)))

theorem run_size (r : Nat) : (D.runRule r).weight≤ruleBudget A r := by
  have h : (D.localRule r).weight ≤ budget (count (View A)) (budget (count (View A))
      (124+18*r+count A*(121+8*r+6*bitBudget r))) := by
    apply D.select_size
    intro a
    apply D.select_size
    intro b
    have v := every_size (signals (r:=r) a) Enum.vals (fun y => signals_size a y r)
    rw [show 120+8*r+6*bitBudget r+1=121+8*r+6*bitBudget r by omega] at v
    have t := test_size (A:=A) (r:=r) (!(D.reject a.c))
    have m := D.move_size a b r
    rw [Expr.weight,Expr.weight,allE]
    unfold TwoColumn.count
    omega
  have u := step_size (A:=A) (r:=r)
  have v := fixed_size (A:=A) (r:=r)
  rw [runRule,Expr.weight,Expr.weight,ruleBudget]
  omega
end Tape
end Foundations.TwoColumn
