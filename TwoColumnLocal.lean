import TwoColumnWire
set_option autoImplicit false
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau Wire
variable {A : Type} [Enum A] {r : Nat}

deriving instance DecidableEq for View

namespace Tape
variable (D : Tape A)

def fallback : View A := ⟨D.blank,D.blank,D.blank⟩
noncomputable def selected (v : Obs A r) (b : Bool) := TurnOrder.Challenge.Tape.readTable D.fallback
  Enum.vals (fun i => v (b,.view i))

def select (b : Bool) (f : View A → Form A r) : Form A r :=
  TurnOrder.Challenge.Tape.table D.fallback f Enum.vals (fun i => (b,.view i))

theorem select_eval (v : Obs A r) (b : Bool) (f : View A → Form A r) :
    (D.select b f).eval v ↔ (f (D.selected v b)).eval v := TurnOrder.Challenge.Tape.table_eval ..

noncomputable def data (x : Stream (Wire A r)) (n : Nat) := D.selected (pair x n) false

def test (u : Bool) : Form A r := TurnOrder.Challenge.Tape.constE default u

theorem test_eval (v : Obs A r) (u : Bool) : (test u).eval v ↔ u=true :=
  TurnOrder.Challenge.Tape.const_eval ..

def branch (p : Form A r) (f : Bool → Form A r) : Form A r :=
  TurnOrder.Challenge.Tape.condE p (f true) (f false)

theorem branch_eval (v : Obs A r) (p : Form A r) (f : Bool → Form A r) {P : Prop}
    [Decidable P] (e : p.eval v ↔ P) : (branch p f).eval v ↔ (f (decide P)).eval v := by
  unfold branch
  by_cases h : P
  · rw [TurnOrder.Challenge.Tape.cond_yes _ _ _ _ (e.mpr h),decide_eq_true h]
  · rw [TurnOrder.Challenge.Tape.cond_no _ _ _ _ (fun z => h (e.mp z)),decide_eq_false h]

variable [DecidableEq A]

def init (r : Nat) : Form A r := .both (zero false)
  (D.select false (fun a => TurnOrder.Challenge.Tape.word (addr false true) r D.blank
    (fun y => test (decide (a.c=y))) 0 D.input))

def delta (a b : View A) : Form A r :=
  branch (zero true) fun left => branch (last true) fun right =>
  test (decide (b.c=D.step left (if left then a.c else a.l) a.c (if right then D.blank else a.r)))

def move (a b : View A) : Form A r :=
  branch (last false) fun e => if e then D.delta a b else test (decide (b=a))

def signals (u : View A) (a : A) : Form A r :=
  .both (iffE (.neg (.atom (false,.offer a))) (.both same (test (decide (u.c=a)))))
    (iffE (.atom (false,.ask a))
      (orE (.both (before false) (test (decide (u.l=a))))
        (.both (before true) (test (decide (u.r=a))))))

def localRule (r : Nat) : Form A r := D.select false fun u => D.select true fun z =>
  .both (test (!(D.reject u.c))) (.both (D.move u z) (allE (signals u)))

def runRule (r : Nat) : Form A r := .both countUp (.both fixed (D.localRule r))

def Faithful (v : Obs A r) (j i : Nat) (u : View A) := ∀ a,
  (¬v (false,.offer a) ↔ j=i ∧ u.c=a) ∧
  (v (false,.ask a) ↔ (i+1=j ∧ u.l=a) ∨ (i=j+1 ∧ u.r=a))

def Correct (v : Obs A r) (j i : Nat) (u z : View A) :=
  D.reject u.c=false ∧ (if i+1=2^r then z.c=D.update (2^r) j u else z=u) ∧
    Faithful v j i u

variable {v : Obs A r} {j i : Nat}

theorem init_eval (k : Shows v false true j) (h : j<2^r) :
    (D.init r).eval v ↔ Shows v false false 0 ∧ (D.selected v false).c=D.initial j := by
  rw [init,Expr.eval,zero_iff,select_eval,
    TurnOrder.Challenge.Tape.word_eval _ _ _ _ 0 j _ k (Nat.zero_le _) h,
    test_eval,decide_eq_true_eq,Nat.sub_zero]
  exact Iff.rfl

theorem delta_eval (k : Shows v false true j) (h : j<2^r) (u z : View A) :
    (D.delta u z).eval v ↔ z.c=D.update (2^r) j u := by
  rw [delta,branch_eval _ _ _ (zero_eval k h),branch_eval _ _ _ (last_eval k h),
    test_eval,decide_eq_true_eq,update]
  simp only [decide_eq_true_eq]

theorem move_eval (c : Shows v false false i) (k : Shows v false true j)
    (g : i<2^r) (h : j<2^r) (u z : View A) :
    (D.move u z).eval v ↔ (if i+1=2^r then z.c=D.update (2^r) j u else z=u) := by
  rw [move,branch_eval _ _ _ (last_eval c g)]
  by_cases e : i+1=2^r
  · rw [if_pos e,decide_eq_true e];exact D.delta_eval k h u z
  · rw [if_neg e,decide_eq_false e];exact (test_eval ..).trans (Iff.of_eq decide_eq_true_eq)

theorem signals_eval (c : Shows v false false i) (k : Shows v false true j)
    (g : i<2^r) (h : j<2^r) (u : View A) :
    (allE (signals u)).eval v ↔ Faithful v j i u := by
  rw [all_eval,Faithful]
  apply forall_congr'
  intro a
  rw [signals,Expr.eval,iff_eval,iff_eval,or_eval]
  apply and_congr
  · rw [show (.both same (test (decide (u.c=a))) : Form A r).eval v ↔
        same.eval v ∧ (test (decide (u.c=a))).eval v from Iff.rfl,match_eval c k g h,
        test_eval,decide_eq_true_eq,eq_comm (a:=i) (b:=j)]
    exact Iff.rfl
  · apply iff_congr Iff.rfl
    apply or_congr
    · rw [Expr.eval,before_eval (b:=false) c k g h,test_eval,decide_eq_true_eq]
    · rw [Expr.eval,before_eval (b:=true) k c h g,test_eval,decide_eq_true_eq,eq_comm (a:=j+1) (b:=i)]

theorem local_eval (c : Shows v false false i) (k : Shows v false true j)
    (g : i<2^r) (h : j<2^r) :
    (D.localRule r).eval v ↔ D.Correct v j i (D.selected v false) (D.selected v true) := by
  rw [localRule,select_eval,select_eval,Expr.eval,Expr.eval,test_eval,Bool.not_eq_true',
      D.move_eval c k g h,signals_eval c k g h]
  exact Iff.rfl

theorem rules (x : Stream (Wire A r)) :
    Layout.Good x (D.init r) (D.runRule r) ↔
      (∀ n, Shows (pair x n) false false (n%2^r)) ∧
      ∃ j, j<2^r ∧ (∀ n, Shows (pair x n) false true j) ∧
        (D.data x 0).c=D.initial j ∧
        ∀ n, D.Correct (pair x n) j (n%2^r) (D.data x n) (D.data x (n+1)) := by
  constructor
  · rintro ⟨a,b⟩
    have c := clocked (x:=x) a.1 (fun n => (b n).1)
    obtain ⟨j,h,k⟩ := locked (x:=x) (fun n => (b n).2.1)
    exact ⟨c,j,h,k,((D.init_eval (k 0) h).mp a).2,fun n =>
      (D.local_eval (c n) (k n) (Nat.mod_lt _ (Nat.two_pow_pos _)) h).mp (b n).2.2⟩
  · rintro ⟨c,j,h,k,a,b⟩
    refine ⟨(D.init_eval (k 0) h).mpr ⟨by have z := c 0;rwa [Nat.zero_mod] at z,a⟩,?_⟩
    intro n
    refine ⟨(step_eval (c n)).mpr ?_,(fixed_eval (k n)).mpr (k (n+1)),
      (D.local_eval (c n) (k n) (Nat.mod_lt _ (Nat.two_pow_pos _)) h).mpr (b n)⟩
    exact fun m l => (c (n+1) m l).trans
      ((Binary.same_iff ((n+1)%2^r) (n%2^r+1) r).mpr
        (by rw [Nat.mod_mod,Nat.mod_add_mod]) m l)
end Tape
end Foundations.TwoColumn
