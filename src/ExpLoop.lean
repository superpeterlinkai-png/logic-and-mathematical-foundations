import ExpBasic
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

theorem K.fixed (h : K n a b) :
    ∃ (p : Retain.Test Unit) (q : Nat → Nat), IsPoly q ∧
      ∀ x, Runs p (a x) (b x) (2^q (n x)) := by
  obtain ⟨p,_,⟨q,t,w⟩,k⟩ := h
  exact ⟨p,q,t,fun x => (k x).weaken (w x)⟩

theorem K.byCases {t : X → Bool} (d : Bit n a t)
    (i : K (fun x : {x // t x=true} => n x.val) (fun x => a x.val) (fun x => b x.val))
    (j : K (fun x : {x // t x=false} => n x.val) (fun x => a x.val) (fun x => b x.val)) :
    K n a b := by
  obtain ⟨p,m,h,g⟩ := K.fixed d
  obtain ⟨q,r,z,s⟩ := i.fixed
  obtain ⟨k,l,y,w⟩ := j.fixed
  have u := (Small.add (n:=n) (u:=fun x => 2^m (n x)) (v:=fun x => 2^r (n x))
    ⟨_,h,fun _ => Nat.le_refl _⟩ ⟨_,z,fun _ => Nat.le_refl _⟩).add
      (v:=fun x => 2^l (n x)) ⟨_,y,fun _ => Nat.le_refl _⟩
  refine ⟨Front.choose p q k,_,u.pad,fun x => ?_⟩
  have d₁ := (g x).weaken (Nat.le_trans (Nat.le_add_right _ (2^r (n x))) (Nat.le_add_right _ (2^l (n x))))
  cases e : t x with
  | true =>
    rw [e] at d₁
    exact d₁.yes ((s ⟨x,e⟩).weaken (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  | false =>
    rw [e] at d₁
    exact d₁.no ((w ⟨x,e⟩).weaken (Nat.le_add_left _ _))

theorem Bit.ite {t : X → Bool} (d : Bit n a t) (i : K n a b) (j : K n a c) :
    K n a (fun x => if t x then b x else c x) := by
  apply K.byCases d
  · exact (i.pull Subtype.val).eq (fun x => (if_pos x.property).symm)
  · exact (j.pull Subtype.val).eq (fun x => (if_neg (by rw [x.property];decide)).symm)

open Poly.Output (Reg)
variable {S : Type}
def active : Wiring (Poly.Output.Reg S) (Port Unit (Option (Front.Area S Bool))) where
  read i := match i with
    | .arg _ => .out
    | .pad j => .pad (some j)
    | .out => .pad none
  write i := match i with
    | .arg _ => none
    | .pad (some j) => some (.pad j)
    | .pad none => some .out
    | .out => some (.arg ())
  law i := by cases i <;> rfl

def again (p : Retain.Test Unit) : Cmd (Port Unit (Option (Front.Area p.Space Bool))) :=
  .loop (fun v => decide (v .out=some true))
    (.seq Retain.pop (active.link (Poly.Output.program p)))

def seed : Wiring (Port Unit Bool) (Port Unit (Option (Front.Area S Bool))) where
  read i := match i with
    | .arg k => .arg k
    | .pad false => .pad none
    | .pad true => .pad (some .rev)
    | .out => .out
  write i := match i with
    | .arg k => some (.arg k)
    | .pad none => some (.pad false)
    | .pad (some .rev) => some (.pad true)
    | .out => some .out
    | _ => none
  law i := by cases i with
    | pad b => cases b <;> rfl
    | _ => rfl

def drive (p : Retain.Test Unit) : Retain.Test Unit :=
  letI := p.dec
  letI := p.enum
  ⟨Option (Front.Area p.Space Bool),inferInstance,inferInstance,
    .seq (seed.link (Front.var ()).code)
      (.seq (Retain.put true) (.seq (again p) Retain.pop))⟩

def mem (x y : Word) : Data (Port Unit (Option (Front.Area S Bool))) :=
  Retain.bank (fun _ => x) zero y

theorem mem_fit {x y : Word} {k : Nat} (l : x.length ≤ k) (r : y.length ≤ k) :
    Single.Fits (mem (S:=S) x y) k :=
  bank_fits (fun _ => l) zero_fits r

theorem seeded (x : Word) :
    Space ((seed (S:=S)).link (Front.var ()).code) (mem x []) (mem x x) (5*x.length+3) := by
  have e (y : Word) : (seed (S:=S)).embed zero
      (Retain.bank (fun _ : Unit => x) (zero (S:=Bool)) y) = mem x y := by
    funext i;cases i with
    | pad j => cases j with
      | none => rfl
      | some z => cases z <;> rfl
    | _ => rfl
  rw [← e [],← e x]
  exact Wiring.space _ _ zero_fits (Runs.writes (Front.var_run (fun _ => x) ())
    (by change x.length+(4*x.length+3)≤5*x.length+3;omega))

theorem tick {p : Retain.Test Unit} {x y z : Word} {N : Nat}
    (a : Runs p y z N) (hx : x.length ≤ N) :
    Space (active.link (Poly.Output.program p)) (mem x y) (mem x z) (10*N+10) := by
  letI := p.dec
  have e (u : Word) : (active (S:=p.Space)).embed (mem x []) (Single.input (.arg ()) u) = mem x u := by
    funext i;cases i with
    | arg => rfl
    | pad j => cases j <;> simp [Wiring.embed,active,Single.input,mem,Retain.bank,zero]
    | out => simp [Wiring.embed,active,Single.input,mem,Retain.bank]
  rw [← e y,← e z]
  exact Wiring.space _ _ (mem_fit (by omega) (Nat.zero_le _)) a.program


inductive Route (R : Word → Word → Prop) : Word → Word → Prop where
  | last {y z} : R y (false::z) → Route R y z
  | more {y t z} : R y (true::t) → Route R t z → Route R y z

theorem popped (x y : Word) (b : Bool) {N : Nat} (l : x.length ≤ N) (r : y.length < N) :
    Space Retain.pop (mem (S:=S) x (b::y)) (mem x y) N := by
  apply Space.act_eq (mem_fit (y:=b::y) l r) (mem_fit l (Nat.le_of_lt r))
  intro i;cases i <;> rfl

theorem repeat_run {p : Retain.Test Unit} {x y z : Word} {N : Nat} (h : x.length ≤ N)
    (e : Route (fun y z => Runs p y z N) y z) :
    Space (again p) (mem x (true::y)) (mem x (false::z)) (10*N+10) := by
  induction e with
  | last a =>
    have k := a.input
    have b := tick a h
    exact .more rfl (.seq (popped _ _ _ (by omega) (by omega)) b) (.done rfl b.finish)
  | more a _ ih =>
    have k := a.input
    exact .more rfl (.seq (popped _ _ _ (by omega) (by omega)) (tick a h)) ih

theorem drive_run {p : Retain.Test Unit} {x z : Word} {N : Nat}
    (e : Route (fun y z => Runs p y z N) x z) : Runs (drive p) x z (10*N+10) := by
  have a : x.length ≤ N := by cases e with
    | last a => exact a.input
    | more a _ => exact a.input
  have f := repeat_run a e
  have d := seeded (S:=p.Space) x
  have u : Space (Retain.put true) (mem (S:=p.Space) x x) (mem x (true::x)) (10*N+10) := by
    apply Space.act_eq (d.finish.larger (by omega)) f.start
    intro i;cases i <;> rfl
  exact Space.seq (d.weaken (by omega)) (.seq u (.seq f
    (popped _ _ _ (by omega) (f.finish .out))))

def Reach (i : Y → X) (s t : Y → Word) (x : X) :=
  Route (fun y z => ∃ k, i k=x ∧ s k=y ∧ t k=z)

theorem iterate {i : Y → X} {s t : Y → Word} (h : K (fun k => n (i k)) s t)
    (r : ∀ x, Reach i s t x (a x) (b x)) : K n a b := by
  obtain ⟨p,q,e,u⟩ := h.fixed
  have bnd : Small n (fun x => 2^q (n x)) := ⟨_,e,fun _ => Nat.le_refl _⟩
  refine ⟨drive p,_,bnd.pad,fun x => drive_run ?_⟩
  have go {y z} (path : Reach i s t x y z) : Route (fun v w => Runs p v w (2^q (n x))) y z := by
    induction path with
    | last a =>
      obtain ⟨k,b,c,d⟩ := a
      apply Route.last
      rw [← b,← c,← d]
      exact u k
    | more a _ ih =>
      obtain ⟨k,b,c,d⟩ := a
      refine Route.more ?_ ih
      rw [← b,← c,← d]
      exact u k
  exact go (r x)

end Foundations.Machine.Bounded
