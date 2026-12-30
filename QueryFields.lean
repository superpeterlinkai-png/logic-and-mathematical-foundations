import RegisterLogic
import MaskLaw
import RetainShape
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum readDec
variable {A I : Type} {m N : Nat} {f : Formula (Fin m)} {d : Data I} {k i j : I}
    {key : A → Word}

def At (N : Nat) (d : Data I) (i : I) (w : Word) := d i=w ∧ w.length ≤ N

theorem At.up {w : Word} (e : At N d i w) (u : Word) :
    At N (add d u) (some i) w := e

theorem Range.bind (r : Range N d i key) (x : A) :
    At N (add d (key x)) none (key x) := by
  refine ⟨rfl,Nat.le_trans ?_ r.fits⟩
  obtain ⟨l,e,c⟩ := r.encoded
  rw [e]
  have u := c x
  clear c e
  induction l with
  | nil => cases u
  | cons y l ih =>
    rw [Sweep.pack,List.length_append,Fetch.width]
    rcases List.mem_cons.mp u with u|u
    · subst y;omega
    · have z := ih u;omega

abbrev Live (T : Table f) := {x : Row f // T x=true}
def rowKey {T : Table f} (x : Live T) := Keys.row x.val

def head (a : Mode (Fin m)) := BitSyntax.unary 3 (Masks.tag a)

theorem tag_eq (a b : Mode (Fin m)) : Masks.tag a=Masks.tag b ↔ a=b := by
  simp [Masks.tag,BitSyntax.put_eq,BitSyntax.mode_eq]

theorem under (t : Nat) (a b : Word) :
    BitSyntax.unary t a ++ b = BitSyntax.unary t (a++b) := by
  induction t <;> simp [BitSyntax.unary, *]

theorem number (n : Nat) (v w : Word) :
    BitSyntax.put n v ++ w = BitSyntax.put n (v++w) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    conv => lhs;arg 1;rw [BitSyntax.put]
    conv => rhs;rw [BitSyntax.put]
    split
    · rfl
    · simp [ih (n/2) (Nat.div_lt_self (by omega) (by decide))]

theorem writes (a : Formula (Fin m)) (v w : Word) :
    BitSyntax.write a v ++ w = BitSyntax.write a (v++w) := by
  induction a generalizing v <;> simp only [BitSyntax.write,under,number, *]

theorem modal_key (a : Mode (Fin m)) (b : Formula (Fin m)) :
    head a ++ Keys.key b = Keys.key (.modal a b) := by
  rw [head,under,Masks.tag,number];rfl

variable [DecidableEq I]

def eqG (i j : I) : Code I := ⟨equal i j,2⟩
def project (k i j : I) : Code I := ⟨masked k i j,2⟩
def shapeG (w : Word) (k i : I) (j : Option I) : Code I := ⟨shape w k i j,2⟩
def readG (k i j : I) : Code I := ⟨read k i j,2⟩

theorem eqG_ok {x y : Word} (a : At N d i x) (b : At N d j y)
    (l : x.length=y.length) (h : 64 ≤ N) : Proves N (eqG i j) d (x=y) := by
  have z := high h 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at z
  obtain ⟨r,e⟩ := a
  obtain ⟨s,_⟩ := b
  have u := equal_run d i j (by rw [r,s,l])
  rw [r,s] at u
  exact ⟨_,u.more (show 10*x.length+11≤N^2 by omega),decide_eq_true_iff _⟩

theorem project_ok {w x y : Word} (a : At N d k w) (b : At N d i x) (c : At N d j y)
    (l : x.length=y.length) (h : 64 ≤ N) :
    Proves N (project k i j) d (Retain.filter w x=Retain.filter w y) := by
  have z := high h 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at z
  obtain ⟨r,e⟩ := a
  obtain ⟨s,g⟩ := b
  obtain ⟨t,_⟩ := c
  have u := masked_run d k i j (by rw [s,t,l])
  rw [r,s,t] at u
  exact ⟨_,u.more (show 6*w.length+10*x.length+20≤N^2 by omega),decide_eq_true_iff _⟩

theorem match_ok {w x y : Word} {o : Option I} (a : At N d k w) (b : At N d i x)
    (c : Retain.optional d o=y ∧ y.length≤N) (p : Word) (l : p.length≤N) (h : 64 ≤ N) :
    Proves N (shapeG p k i o) d (w=p++(x++y)) := by
  have z := high h 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at z
  obtain ⟨r,e⟩ := a
  obtain ⟨s,g⟩ := b
  obtain ⟨t,q⟩ := c
  have u := shape_run d p k i o
  rw [r,s,t] at u
  exact ⟨_,u.more (show 6*w.length+6*x.length+6*y.length+4*p.length+17≤N^2 by omega),
    decide_eq_true_iff _⟩

theorem bit_ok (u : At N d k (columns f)) {x : Row f} {p : Col f}
    (b : At N d i (Keys.row x)) (c : At N d j (colKey p)) (h : 64 ≤ N) :
    Proves N (readG k i j) d (readBit x p.val) := by
  have z := high h 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at z
  have e : (d k).length ≤ N := u.1.symm ▸ u.2
  have l : (d i).length ≤ N := b.1.symm ▸ b.2
  have g : (d j).length ≤ N := c.1.symm ▸ c.2
  have y := u.1
  have a := read_bit d k i j x p.val _ y b.1 c.1
  exact ⟨_,a.more (show 35*(d k).length+6*(d i).length+6*(d j).length+28≤N^2 by omega),
    decide_eq_true_iff _⟩

end Foundations.Machine.Query
