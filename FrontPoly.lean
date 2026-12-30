import FrontFlat
import FrontFields
import SourceWrites
import AlternationGeneration

set_option autoImplicit false
namespace Foundations.Machine.Poly
open Alternation Front
open Retain (Port add zero)
variable {I S : Type}

/-- Each instance has its own input words, with a common size parameter.
    The finite output routine and its polynomial are fixed before x. -/
structure Ctx where
  X : Type
  I : Type
  dec : DecidableEq I
  data : X → Data I
  size : X → Nat

attribute [instance] Ctx.dec

def Can (c : Ctx) (f : c.X → Word) : Prop :=
  ∃ (p : Retain.Test c.I) (q : Nat → Nat), IsPoly q ∧
    ∀ x, Writes p (c.data x) (f x) (q (c.size x))

def Num (c : Ctx) (n : c.X → Nat) := Can c (fun x => bars (n x))
def Bit (c : Ctx) (b : c.X → Bool) := Can c (fun x => [b x])

def child (c : Ctx) (n : c.X → Nat) : Ctx where
  X := (x : c.X) × Fin (n x)
  I := Option c.I
  dec := inferInstance
  data z := add (c.data z.1) (bars z.2.val)
  size z := c.size z.1

def input : Ctx := ⟨Word,Unit,inferInstance,fun x _ => x,List.length⟩

def ascList (n : Nat) := (BitSyntax.agentsList n).reverse

def upRows (c : Ctx) (n : c.X → Nat) (f : (child c n).X → Word) (x : c.X) :=
  concat (fun i => f ⟨x,i⟩) (ascList (n x))

def down (c : Ctx) (n : c.X → Nat) (f : (child c n).X → Word) (x : c.X) :=
  concat (fun i => f ⟨x,i⟩) (BitSyntax.agentsList (n x))

def copies : Nat → Word → Word
  | 0,_ => []
  | n+1,w => w ++ copies n w

variable {c : Ctx} {f g : c.X → Word} {n m : c.X → Nat} {b : c.X → Bool}

theorem Can.lit (c : Ctx) (w : Word) : Can c (fun _ => w) :=
  ⟨literal _ w,_,.const (2*w.length+1),fun _ => literal_run ..⟩

theorem Num.const (c : Ctx) (n : Nat) : Num c (fun _ => n) := Can.lit c (bars n)

theorem Bit.const (c : Ctx) (b : Bool) : Bit c (fun _ => b) := Can.lit c [b]

theorem Can.eq (a : Can c f) (e : ∀ x, f x = g x) : Can c g := by rw [← show f = g from funext e]; exact a

theorem Num.eq (a : Num c n) (e : ∀ x, n x = m x) : Num c m := by rw [← show n = m from funext e]; exact a

theorem Bit.eq {b' : c.X → Bool} (a : Bit c b) (e : ∀ x, b x = b' x) : Bit c b' :=
  by rw [← show b = b' from funext e]; exact a

theorem Can.size (a : Can c f) :
    ∃ q : Nat → Nat, IsPoly q ∧ ∀ x, (f x).length ≤ q (c.size x) := by
  obtain ⟨_,q,h,w⟩ := a
  exact ⟨q,h,fun x => (w x).length⟩

theorem Num.bound (a : Num c n) :
    ∃ q : Nat → Nat, IsPoly q ∧ ∀ x, n x ≤ q (c.size x) := by
  obtain ⟨q,h,w⟩ := Can.size a
  exact ⟨q,h,fun x => by simpa only [bars_len] using w x⟩

theorem Can.arg (c : Ctx) (i : c.I) {q : Nat → Nat} (h : IsPoly q)
    (u : ∀ x, (c.data x i).length ≤ q (c.size x)) : Can c (fun x => c.data x i) := by
  refine ⟨var i,_,.add (.mul (.const 4) h) (.const 3),?_⟩
  intro x
  exact (var_run (c.data x) i).weaken (Nat.add_le_add_right (Nat.mul_le_mul_left _ (u x)) _)

theorem Can.cat (a : Can c f) (u : Can c g) : Can c (fun x => f x ++ g x) := by
  obtain ⟨p,_,h,w⟩ := a
  obtain ⟨q,_,l,z⟩ := u
  refine ⟨Front.append p q,_,.add (.add (.add h l) (.mul (.const 4) h)) (.const 6),?_⟩
  intro x
  exact ((w x).append_run (z x)).weaken (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (w x).length) _) _)

theorem Bit.ite (t : Bit c b) (a : Can c f) (u : Can c g) :
    Can c (fun x => if b x then f x else g x) := by
  obtain ⟨p,_,h,w⟩ := t
  obtain ⟨q,_,l,z⟩ := a
  obtain ⟨r,_,e,y⟩ := u
  exact ⟨choose p q r,_,.add (.add (.add h l) e) (.const 4),fun x =>
    choose_run (p:=p) (b:=b x) (w x) (z x) (y x)⟩

theorem bars_cat (n m : Nat) : bars n ++ bars m = bars (n+m) := by
  induction n with
  | zero => simp [bars]
  | succ n ih => rw [Nat.succ_add,bars,List.cons_append,ih,bars]

theorem Num.add (a : Num c n) (u : Num c m) : Num c (fun x => n x+m x) :=
  Can.eq (Can.cat a u) (fun _ => bars_cat ..)

def upWire : Wiring (Port I S) (Port (Option I) S) where
  read i := match i with
    | .arg j => .arg (some j)
    | .pad s => .pad s
    | .out => .out
  write i := match i with
    | .arg none => none
    | .arg (some j) => some (.arg j)
    | .pad s => some (.pad s)
    | .out => some .out
  law i := by cases i <;> rfl

def lift (p : Retain.Test I) : Retain.Test (Option I) :=
  ⟨p.Space,p.enum,p.dec,upWire.link p.code⟩

theorem lift_run {p : Retain.Test I} {d : Data I} {x : Word} {k : Nat}
    (h : Writes p d x k) (y : Word) : Writes (lift p) (add d y) x k := by
  have e (w : Word) : (upWire (S:=p.Space)).embed (Retain.bank (add d y) zero [])
      (Retain.bank d zero w) = Retain.bank (add d y) zero w := by
    funext i;cases i with
    | arg j => cases j <;> rfl
    | _ => rfl
  have z := upWire.bounded (Retain.bank (add d y) zero []) h
  rw [e,e] at z
  exact z

theorem Can.up (n : c.X → Nat) (a : Can c f) : Can (child c n) (fun z => f z.1) := by
  obtain ⟨p,q,h,w⟩ := a
  exact ⟨lift p,q,h,fun z => lift_run (w z.1) (bars z.2.val)⟩

theorem Num.up (n : c.X → Nat) (a : Num c m) : Num (child c n) (fun z => m z.1) :=
  Can.up n a

theorem Bit.up (n : c.X → Nat) (a : Bit c b) : Bit (child c n) (fun z => b z.1) :=
  Can.up n a

theorem Num.index (a : Num c n) : Num (child c n) (fun z => z.2.val) := by
  obtain ⟨p,h,w⟩ := a.bound
  apply Can.arg (child c n) none h
  intro z
  change (bars z.2.val).length ≤ p (c.size z.1)
  rw [bars_len]
  exact Nat.le_trans (Nat.le_of_lt z.2.isLt) (w z.1)

end Foundations.Machine.Poly

