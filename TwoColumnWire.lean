import TwoColumnBits
set_option autoImplicit false
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau
variable {A : Type} {r : Nat}

instance viewEnum [Enum A] : Enum (View A) where
  vals := (Enum.vals (A:=A × A × A)).map fun (a,b,c) => ⟨a,b,c⟩
  all v := List.mem_map.mpr ⟨(v.l,v.c,v.r),Enum.all _,rfl⟩

def rank [DecidableEq A] (a : A) : List A → Nat
  | [] => 0
  | b::xs => if a=b then 0 else rank a xs+1

theorem ranked [DecidableEq A] (a : A) (xs : List A) (h : a ∈ xs) :
    rank a xs < xs.length ∧ xs.get? (rank a xs) = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [rank]
    split
    · rename_i e;subst a;exact ⟨Nat.zero_lt_succ _,rfl⟩
    · rename_i e
      obtain ⟨u,y⟩ := ih ((List.mem_cons.mp h).resolve_left e)
      exact ⟨Nat.succ_lt_succ u,y⟩

def count (A : Type) [Enum A] := (Enum.vals (A:=A)).length
def key [Enum A] [DecidableEq A] (a : A) := rank a Enum.vals
theorem key_lt [Enum A] [DecidableEq A] (a : A) : key a < count A :=
  (ranked a _ (Enum.all a)).1

theorem key_inj [Enum A] [DecidableEq A] {a b : A} (e : key a=key b) : a=b := by
  have u := (ranked a _ (Enum.all a)).2
  have v := (ranked b _ (Enum.all b)).2
  unfold key at e
  rw [e,v] at u
  exact (Option.some.inj u).symm

inductive Wire (A : Type) [Enum A] (r : Nat) where
  | dummy
  | offer (a : A)
  | ask (a : A)
  | counter (j : Fin r)
  | pin (j : Fin r)
  | view (k : Fin (count (View A)))
  deriving Inhabited

variable [Enum A]
namespace Wire

def size (A : Type) [Enum A] (r : Nat) := 1+2*count A+2*r+count (View A)
def indexOf [DecidableEq A] : Wire A r → Nat
  | .dummy => 0
  | .offer a => 1+key a
  | .ask a => 1+count A+key a
  | .counter j => 1+2*count A+j.val
  | .pin j => 1+2*count A+r+j.val
  | .view i => 1+2*count A+2*r+i.val

theorem small [DecidableEq A] (x : Wire A r) : indexOf x < size A r := by
  cases x with
  | dummy | view _ => simp only [size,indexOf];omega
  | offer a | ask a => have z := key_lt a;simp only [size,indexOf];omega
  | counter _ | pin _ => simp only [size,indexOf] <;> omega

theorem inj [DecidableEq A] {x y : Wire A r} (h : indexOf x=indexOf y) : x=y := by
  cases x <;> cases y <;> simp only [indexOf] at h
  case dummy.dummy =>
    rfl
  case dummy.offer b =>
    have _v := key_lt b
    omega
  case dummy.ask b =>
    have _v := key_lt b
    omega
  case offer.dummy a =>
    have _u := key_lt a
    omega
  case offer.offer a b =>
    have _u := key_lt a
    have _v := key_lt b
    exact congrArg offer (key_inj (by omega))
  case offer.ask a b =>
    have _u := key_lt a
    have _v := key_lt b
    omega
  case offer.counter a b =>
    have _u := key_lt a
    omega
  case offer.pin a b =>
    have _u := key_lt a
    omega
  case offer.view a b =>
    have _u := key_lt a
    omega
  case ask.dummy a =>
    have _u := key_lt a
    omega
  case ask.offer a b =>
    have _u := key_lt a
    have _v := key_lt b
    omega
  case ask.ask a b =>
    have _u := key_lt a
    have _v := key_lt b
    exact congrArg ask (key_inj (by omega))
  case ask.counter a b =>
    have _u := key_lt a
    omega
  case ask.pin a b =>
    have _u := key_lt a
    omega
  case ask.view a b =>
    have _u := key_lt a
    omega
  case counter.offer a b =>
    have _v := key_lt b
    omega
  case counter.ask a b =>
    have _v := key_lt b
    omega
  case counter.counter a b =>
    exact congrArg counter (Fin.ext (by omega))
  case pin.offer a b =>
    have _v := key_lt b
    omega
  case pin.ask a b =>
    have _v := key_lt b
    omega
  case pin.pin a b =>
    exact congrArg pin (Fin.ext (by omega))
  case view.offer a b =>
    have _v := key_lt b
    omega
  case view.ask a b =>
    have _v := key_lt b
    omega
  case view.view a b =>
    exact congrArg view (Fin.ext (by omega))
  all_goals omega

def index (b : Bool) (j : Fin r) : Wire A r := if b then .pin j else .counter j

def layout (A : Type) [Enum A] [DecidableEq A] (r : Nat) : Layout (Wire A r) A where
  count := size A r
  code := indexOf
  small := small
  distinct := inj
  offer := .offer
  ask := .ask
  order a := by have h := key_lt a;simp only [indexOf];omega

abbrev Form (A : Type) [Enum A] (r : Nat) := Expr (Bool × Wire A r)
abbrev Obs (A : Type) [Enum A] (r : Nat) := Bool × Wire A r → Prop
def idx (b : Bool) (i : Nat) : Wire A r :=
  if h : i<r then .index b ⟨i,h⟩ else .dummy

def addr (next privateBit : Bool) (i : Nat) : Bool × Wire A r := (next,idx privateBit i)
def item (b : Bool) (i : Nat) : Form A r := .atom (addr false b i)
def zero (b : Bool) : Form A r := Tape.addr (addr false b) 0 r
def last (b : Bool) : Form A r := Tape.ones (addr false b) r
def inc (b : Bool) (i : Nat) : Form A r :=
  .neg (iffE (item b i) (Tape.ones (addr false b) i))
def eqBits (f g : Nat → Form A r) : Form A r :=
  allE (fun i : Fin r => iffE (f i.val) (g i.val))

def same : Form A r := eqBits (item false) (item true)
def before (b : Bool) : Form A r :=
  .both (.neg (last b)) (eqBits (inc b) (item (!b)))
def countUp : Form A r := eqBits (inc false) (fun i => .atom (addr true false i))
def fixed : Form A r := eqBits (item true) (fun i => .atom (addr true true i))

def Shows (v : Obs A r) (nx b : Bool) (j : Nat) :=
  ∀ i, i<r → (v (addr nx b i) ↔ Binary.bit j i)

theorem represent (r : Nat) (P : Nat → Prop) :
    ∃ n, n<2^r ∧ ∀ i, i<r → (P i ↔ Binary.bit n i) := by
  induction r generalizing P with
  | zero => exact ⟨0,by decide,fun i h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨n,u,g⟩ := ih (fun i => P (i+1))
    rw [Nat.pow_succ]
    by_cases b : P 0
    · refine ⟨2*n+1,by omega,?_⟩
      rintro (_|i) h
      · rw [Binary.bit];exact iff_of_true b (by omega)
      · rw [Binary.bit,show (2*n+1)/2=n by omega];exact g i (by omega)
    · refine ⟨2*n,by omega,?_⟩
      rintro (_|i) h
      · rw [Binary.bit];exact iff_of_false b (by omega)
      · rw [Binary.bit,show 2*n/2=n by omega];exact g i (by omega)

variable {v : Obs A r} {b : Bool} {j : Nat}
theorem zero_eval (s : Shows v false b j) (h : j<2^r) :
    (zero b).eval v ↔ j=0 := by
  rw [zero,Tape.addr_eval _ _ j _ s,Nat.mod_eq_of_lt h,Nat.zero_mod]

theorem last_eval (s : Shows v false b j) (h : j<2^r) :
    (last b).eval v ↔ j+1=2^r := by
  rw [last,Tape.ones_eval _ _ j s,Nat.mod_eq_of_lt h]

theorem inc_eval (s : Shows v false b j) (i : Nat) (h : i<r) :
    (inc b i).eval v ↔ Binary.bit (j+1) i := by
  rw [inc,Expr.eval,iff_eval,item,Expr.eval,s i h,Binary.increment]
  have e := Tape.ones_eval (r:=i) v (addr false b) j
    (fun k l => s k (Nat.lt_trans l h))
  rw [e,Binary.carry_iff]

theorem eq_eval (f g : Nat → Form A r) :
    (eqBits f g).eval v ↔ ∀ i, i<r → ((f i).eval v ↔ (g i).eval v) := by
  simp only [eqBits,all_eval,iff_eval]
  exact ⟨fun h i l => h ⟨i,l⟩,fun h i => h i.val i.isLt⟩

theorem match_eval {i : Nat} (c : Shows v false false i) (k : Shows v false true j)
    (a : i<2^r) (h : j<2^r) : same.eval v ↔ i=j := by
  rw [same,eq_eval,← Nat.mod_eq_of_lt a,← Nat.mod_eq_of_lt h,← Binary.same_iff]
  exact forall_congr' fun m => forall_congr' fun l => iff_congr (c m l) (k m l)

theorem before_eval {i : Nat} (c : Shows v false b i) (k : Shows v false (!b) j)
    (a : i<2^r) (h : j<2^r) : (before b).eval v ↔ i+1=j := by
  rw [before,Expr.eval,Expr.eval,last_eval c a,eq_eval]
  have d : (∀ m, m<r → ((inc b m).eval v ↔ (item (!b) m).eval v)) ↔
      (i+1)%2^r=j%2^r := by
    rw [← Binary.same_iff]
    exact forall_congr' fun m => forall_congr' fun l => iff_congr (inc_eval c m l) (k m l)
  rw [d,Nat.mod_eq_of_lt h]
  by_cases g : i+1=2^r
  · omega
  · rw [Nat.mod_eq_of_lt (show i+1<2^r by omega)];omega

theorem step_eval {i : Nat} (c : Shows v false false i) :
    countUp.eval v ↔ Shows v true false (i+1) := by
  rw [countUp,eq_eval]
  exact forall_congr' fun m => forall_congr' fun l =>
    (iff_congr (inc_eval c m l) Iff.rfl).trans iff_comm

theorem fixed_eval (c : Shows v false true j) :
    fixed.eval v ↔ Shows v true true j := by
  rw [fixed,eq_eval]
  exact forall_congr' fun m => forall_congr' fun l => (iff_congr (c m l) Iff.rfl).trans iff_comm

theorem zero_iff : (zero false).eval v ↔ Shows v false false 0 := by
  obtain ⟨n,u,g⟩ := represent r (fun i => v (addr false false i))
  rw [zero_eval g u]
  exact ⟨fun e => e ▸ g,fun f => by
    have d := (Binary.same_iff n 0 r).mp (fun m l => (g m l).symm.trans (f m l))
    rwa [Nat.mod_eq_of_lt u,Nat.zero_mod] at d⟩

theorem mod_shows {nx : Bool} (s : Shows v nx b j) :
    Shows v nx b (j%2^r) :=
  fun m l => (s m l).trans ((Binary.same_iff j (j%2^r) r).mpr (Nat.mod_mod _ _).symm m l)

theorem clocked {x : Stream (Wire A r)} (start : (zero false).eval (pair x 0))
    (run : ∀ n, countUp.eval (pair x n)) (n : Nat) :
    Shows (pair x n) false false (n%2^r) := by
  apply mod_shows
  induction n with
  | zero => exact zero_iff.mp start
  | succ n ih => exact (step_eval ih).mp (run n)

theorem locked {x : Stream (Wire A r)} (run : ∀ n, fixed.eval (pair x n)) :
    ∃ j, j<2^r ∧ ∀ n, Shows (pair x n) false true j := by
  obtain ⟨j,u,g⟩ := represent r (fun i => pair x 0 (addr false true i))
  refine ⟨j,u,?_⟩
  intro n
  induction n with
  | zero => exact g
  | succ n ih => exact (fixed_eval ih).mp (run n)

end Wire
end Foundations.TwoColumn
