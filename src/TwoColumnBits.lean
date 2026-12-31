import TwoColumn
import TapeSyntax
set_option autoImplicit false
namespace Foundations.TwoColumn
open Recall Recall.BForm Blocks Encoding Two.Grid BitSyntax TurnOrder.Challenge
variable {A T U : Type}

def iffE (a b : Expr T) : Expr T :=
  .both (.neg (.both a (.neg b))) (.neg (.both b (.neg a)))

def orE (a b : Expr T) : Expr T := .neg (.both (.neg a) (.neg b))

def every [Inhabited T] (f : U → Expr T) : List U → Expr T
  | [] => TurnOrder.Challenge.Tape.constE default true
  | a::xs => .both (f a) (every f xs)

def anyE [Inhabited T] (f : U → Expr T) (xs : List U) : Expr T :=
  .neg (every (fun a => .neg (f a)) xs)

theorem iff_eval (v : T → Prop) (a b : Expr T) :
    (iffE a b).eval v ↔ (a.eval v ↔ b.eval v) := by
  simp only [iffE,Expr.eval,not_and,Classical.not_not]
  exact ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩

theorem or_eval (v : T → Prop) (a b : Expr T) :
    (orE a b).eval v ↔ a.eval v ∨ b.eval v := by
  simp only [orE,Expr.eval,not_and,Classical.not_not]
  exact ⟨fun z => Classical.or_iff_not_imp_left.mpr z,fun h n => h.resolve_left n⟩

theorem every_eval [Inhabited T] (v : T → Prop) (f : U → Expr T) (xs : List U) :
    (every f xs).eval v ↔ ∀ a, a ∈ xs → (f a).eval v := by
  induction xs <;> simp [every,TurnOrder.Challenge.Tape.const_eval,Expr.eval, *]

theorem any_eval [Inhabited T] (v : T → Prop) (f : U → Expr T) (xs : List U) :
    (anyE f xs).eval v ↔ ∃ a, a ∈ xs ∧ (f a).eval v := by
  simp [anyE,Expr.eval,every_eval]

def allE [Inhabited T] [Tableau.Enum U] (f : U → Expr T) := every f Tableau.Enum.vals

theorem all_eval [Inhabited T] [Tableau.Enum U] (v : T → Prop) (f : U → Expr T) :
    (allE f).eval v ↔ ∀ a, (f a).eval v :=
  (every_eval ..).trans ⟨fun z a => z a (Tableau.Enum.all _),fun z a _ => z a⟩

def emit (pos : T → Nat) : Expr T → BForm
  | .atom a => adv (pos a) (atom 0)
  | .neg f => neg (emit pos f)
  | .both f g => conj (emit pos f) (emit pos g)

theorem emitted (pos : T → Nat) (q : Bit) (t : Nat) (f : Expr T) :
    holds q (emit pos f) t ↔ f.eval (fun a => q (t+pos a)) := by
  induction f with
  | atom a => exact advance _ _ (atom 0) t (pos a) _
  | neg f ih => exact not_congr ih
  | both f g ih jh => exact and_congr ih jh

theorem emit_shape (pos : T → Nat) (f : Expr T) :
    depth (emit pos f)=0 ∧ extent (emit pos f)=1 := by
  induction f with
  | atom a => exact ⟨adv_depth ..,adv_bound ..⟩
  | neg _ ih => exact ih
  | both f g ih jh =>
    change max (depth (emit pos f)) (depth (emit pos g))=0 ∧
      max (extent (emit pos f)) (extent (emit pos g))=1
    rw [ih.1,ih.2,jh.1,jh.2]
    decide

/-- The false offer bit is followed (at a strictly larger position of
    the same block) by its positive request bit. -/
structure Layout (T A : Type) where
  count : Nat
  code : T → Nat
  small : ∀ x, code x < count
  distinct : ∀ {x y}, code x = code y → x=y
  offer : A → T
  ask : A → T
  order : ∀ a, code (offer a) < code (ask a)

abbrev Stream (T : Type) := Nat → T → Prop
def pair (x : Stream T) (n : Nat) (p : Bool × T) := x (if p.1 then n+1 else n) p.2

namespace Layout
variable (L : Layout T A)

def width := 2*L.count+3
def start (n : Nat) := L.width*n
def off (i : T) := 2*L.code i+3
def pos (i : Bool × T) := (if i.1 then L.width else 0)+L.off i.2
def point (n : Nat) (i : T) := L.start n+L.off i
def read (q : Bit) : Stream T := fun n i => q (L.point n i)
def write (x : Stream T) : Bit := fun t => t%L.width<2 ∨
  ∃ i, t%L.width=L.off i ∧ x (t/L.width) i

theorem room (i : T) : 3≤L.off i ∧ L.off i + 1 < L.width ∧ L.off i%2=1 := by
  have z := L.small i
  unfold off width
  omega

theorem pos_width : 2<L.width := by unfold width;omega

theorem recover (x : Stream T) : L.read (L.write x) = x := by
  funext n i
  have h := L.room i
  have b : 0<L.width := Nat.lt_trans (by decide) L.pos_width
  have a : L.off i<L.width := by omega
  apply propext
  simp only [read,write,point,start,Nat.mul_add_mod,Nat.mod_eq_of_lt a,
    Nat.mul_add_div b,Nat.div_eq_of_lt a,Nat.add_zero]
  constructor
  · rintro (d|⟨j,e,u⟩)
    · omega
    · unfold off at e
      exact (L.distinct (show L.code i=L.code j by omega)).symm ▸ u
  · exact fun u => .inr ⟨i,rfl,u⟩

def mark := OneLetter.tick
def clock := conj mark (conj (allFin (L.width-1) (fun j => neg (adv (j.val+1) mark)))
    (always (conj (implies mark (adv L.width mark)) (implies (adv L.width mark) mark))))

theorem cycle (q : Bit) : holds q L.clock 0 ↔
    ∀ t, holds q mark t ↔ ∃ n, t=L.start n := by
  have w := L.pos_width
  have h := schedule (L.width-1) (fun t => holds q mark t)
  simp only [Nat.sub_add_cancel (show 1≤L.width by omega), TraceGame.start,Nat.mul_comm _ L.width] at h
  refine Iff.trans ?_ h
  simp only [clock,holds,Polarity.read,atConj,finiteAnd,glob,imp,atNeg,advance,Nat.zero_add,
    Nat.zero_le,forall_const,true_implies]

theorem clocked (x : Stream T) : holds (L.write x) L.clock 0 := by
  rw [cycle]
  intro t
  have w := L.pos_width
  change (L.write x t ∧ L.write x (t+1)) ↔ _
  constructor
  · intro e
    have h : t%L.width+1<L.width := by
      rcases e.1 with h|⟨i,h,_⟩
      · omega
      · have u := L.room i;omega
    have d : (t+1)%L.width=t%L.width+1 := by
      rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt h]
    have z : t%L.width=0 := by
      rcases e with ⟨a|⟨i,a,_⟩,b|⟨j,b,_⟩⟩
      · omega
      · have u := L.room j;omega
      · have u := L.room i;omega
      · have u := L.room i;have v := L.room j;omega
    exact ⟨t/L.width,(by have a := Nat.div_add_mod t L.width;unfold start;omega)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨.inl (by rw [start,Nat.mul_mod_right];decide),
      .inl (by rw [start,Nat.mul_add_mod,Nat.mod_eq_of_lt (show 1<L.width by omega)];decide)⟩

theorem clock_shape : depth L.clock=0 ∧ extent L.clock=1 := by
  have a : depth (allFin (L.width-1) (fun j => neg (adv (j.val+1) mark)))=0 := by
    generalize L.width-1=k
    induction k with
    | zero => rfl
    | succ n ih =>
      change max (depth (adv (n+1) mark)) (depth (allFin n (fun j => neg (adv (j.val+1) mark))))=0
      rw [ih,adv_depth];rfl
  have b := all_bound (L.width-1) 1 (by decide) (fun j => neg (adv (j.val+1) mark))
    (fun j => Nat.le_of_eq (adv_bound (j.val+1) mark))
  have u (k : Nat) (f : BForm) (z : depth f=0) (e : extent f ≤ 1) :
      let g := conj mark (conj f (always (conj (implies mark (adv k mark)) (implies (adv k mark) mark))))
      depth g=0 ∧ extent g=1 := by
    unfold extent at *
    simp only [always,sometimes,truth,implies,depth,z,adv_depth,embed,Definitions.limit,adv_limit]
    change 0=0 ∧ max 1 (max (Definitions.limit (embed (Fin 1) f)) 1)=1
    exact ⟨rfl,by omega⟩
  exact u L.width _ a b

def valid (init step : Expr (Bool × T)) :=
  conj L.clock (conj (emit L.pos init) (always (implies mark (emit L.pos step))))

def Good (x : Stream T) (init step : Expr (Bool × T)) :=
  init.eval (pair x 0) ∧ ∀ n, step.eval (pair x n)

theorem eval (q : Bit) (f : Expr (Bool × T)) (n : Nat) :
    holds q (emit L.pos f) (L.start n) ↔ f.eval (pair (L.read q) n) := by
  rw [emitted]
  have z : (fun a => q (L.start n+L.pos a))=pair (L.read q) n := by
    funext a
    rcases a with ⟨_|_,i⟩ <;> simp [pos,pair,read,point,start,Nat.mul_succ,Nat.add_assoc]
  rw [z]

theorem valid_iff (q : Bit) (init step : Expr (Bool × T)) :
    holds q (L.valid init step) 0 ↔ holds q L.clock 0 ∧ Good (L.read q) init step := by
  have g : holds q (always (implies mark (emit L.pos step))) 0 ↔
      ∀ t, holds q mark t → holds q (emit L.pos step) t := by
    simp only [holds,Polarity.read,glob,imp,Nat.zero_le,true_implies]
  have z : L.start 0=0 := Nat.mul_zero _
  have d := L.eval q init 0
  rw [z] at d
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨h,d.mp a,fun n => (L.eval q step n).mp ((g.mp b) _ ((L.cycle q).mp h _ |>.mpr ⟨n,rfl⟩))⟩
  · rintro ⟨h,a,b⟩
    refine ⟨h,d.mpr a,g.mpr ?_⟩
    intro t e
    obtain ⟨n,rfl⟩ := ((L.cycle q).mp h _).mp e
    exact (L.eval q step n).mpr (b n)

variable [Tableau.Enum A]

def trigger (a : A) : Expr Nat :=
  let u := L.off (L.offer a)
  .both (.both (.atom (L.width-u)) (.atom (L.width-u+1))) (.atom (L.off (L.ask a)-u))

def askForm := emit id (anyE L.trigger Tableau.Enum.vals)

theorem hit (q : Bit) (h : holds q L.clock 0) (t : Nat) :
    holds q L.askForm t ↔ ∃ n a, t=L.point n (L.offer a) ∧ L.read q n (L.ask a) := by
  rw [askForm,emitted,any_eval]
  constructor
  · rintro ⟨a,_,u,b⟩
    have y := L.room (L.offer a)
    have k : holds q mark (t+(L.width-L.off (L.offer a))) := ⟨u.1,u.2⟩
    obtain ⟨n,d⟩ := ((L.cycle q).mp h _).mp k
    cases n with
    | zero => rw [start,Nat.mul_zero] at d;omega
    | succ n =>
      rw [start,Nat.mul_succ] at d
      have z := L.order a
      change q (t+(L.off (L.ask a)-L.off (L.offer a))) at b
      have l : L.off (L.offer a)<L.off (L.ask a) := by unfold off;omega
      exact ⟨n,a,by unfold point start;omega,by unfold read point start;rw [←show
        t+(L.off (L.ask a)-L.off (L.offer a))=L.width*n+L.off (L.ask a) by omega];exact b⟩
  · rintro ⟨n,a,rfl,b⟩
    have y := L.room (L.offer a)
    have z := L.order a
    have l : L.off (L.offer a)<L.off (L.ask a) := by unfold off;omega
    have k := ((L.cycle q).mp h (L.start (n+1))).mpr ⟨_,rfl⟩
    have f : L.point n (L.offer a)+(L.width-L.off (L.offer a))=L.start (n+1) := by
      unfold point start; rw [Nat.mul_succ];omega
    rw [←f] at k
    refine ⟨a,Tableau.Enum.all _,⟨k.1,k.2⟩,?_⟩
    change q (L.point n (L.offer a)+(L.off (L.ask a)-L.off (L.offer a)))
    unfold read point at b
    unfold point
    rwa [show L.start n+L.off (L.offer a)+(L.off (L.ask a)-L.off (L.offer a))=
      L.start n+L.off (L.ask a) by omega]

theorem plain (i s : Expr (Bool × T)) :
    depth (L.valid i s)=0 ∧ depth L.askForm=0 ∧ extent (L.valid i s)=1 ∧ extent L.askForm=1 := by
  have a := emit_shape L.pos i
  have b := emit_shape L.pos s
  have c := L.clock_shape
  have d := emit_shape id (anyE L.trigger Tableau.Enum.vals)
  refine ⟨?_,d.1,?_,d.2⟩
  · change max (depth L.clock) (max (depth (emit L.pos i)) (max (max 0 (depth (emit L.pos s))) 0))=0
    rw [c.1,a.1,b.1];rfl
  · change max (extent L.clock) (max (extent (emit L.pos i)) (max (max 1 (extent (emit L.pos s))) 1))=1
    rw [a.2,b.2,c.2];rfl
end Layout
end Foundations.TwoColumn
