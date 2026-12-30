import CellCompose
import SearchBits
import FrontPolyDigits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

def Small (n f : X → Nat) := ∃ p, IsPoly p ∧ ∀ x, f x ≤ 2^p (n x)
def K (n : X → Nat) (a b : X → Word) :=
  ∃ (p : Retain.Test Unit) (q : X → Nat), Small n q ∧ ∀ x, Runs p (a x) (b x) (q x)
def Bit (n : X → Nat) (a : X → Word) (b : X → Bool) := K n a (fun x => [b x])
def pair (y z : Word) := Fetch.field y ++ z

theorem Small.pull (h : Small n u) (k : Y → X) : Small (fun y => n (k y)) (fun y => u (k y)) := by
  obtain ⟨p,g,w⟩ := h
  exact ⟨p,g,fun y => w (k y)⟩
theorem Small.le (h : Small n u) (e : ∀ x, v x ≤ u x) : Small n v := by
  obtain ⟨p,g,w⟩ := h
  exact ⟨p,g,fun x => Nat.le_trans (e x) (w x)⟩
theorem Small.const (n : X → Nat) (m : Nat) : Small n (fun _ => m) :=
  ⟨_,.const m,fun _ => Nat.le_of_lt (Breakpoint.Bits.room m)⟩
theorem Small.id (n : X → Nat) : Small n n :=
  ⟨_,.id,fun x => Nat.le_of_lt (Breakpoint.Bits.room (n x))⟩
theorem Small.mul (h : Small n u) (j : Small n v) : Small n (fun x => u x * v x) := by
  obtain ⟨p,i,e⟩ := h
  obtain ⟨q,k,r⟩ := j
  exact ⟨_,.add i k,fun x => by rw [Nat.pow_add];exact Nat.mul_le_mul (e x) (r x)⟩
theorem Small.add (h : Small n u) (j : Small n v) : Small n (fun x => u x + v x) := by
  obtain ⟨p,i,e⟩ := h
  obtain ⟨q,k,r⟩ := j
  refine ⟨_,.add (.add i k) (.const 1),fun x => ?_⟩
  rw [Nat.pow_succ]
  have a := Nat.le_trans (e x) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ (q (n x))))
  have b := Nat.le_trans (r x) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left _ (p (n x))))
  change u x+v x ≤ _
  omega
theorem Small.poly {p : Nat → Nat} (h : Small n u) (j : IsPoly p) :
    Small n (fun x => p (u x)) := by
  induction j with
  | const a => exact .const _ _
  | id => exact h
  | mul _ _ f g => exact f.mul g
  | add _ _ f g => exact f.add g
theorem Small.pad (h : Small n u) : Small n (fun x => 10*u x+10) :=
  ((Small.const n 10).mul h).add (.const _ _)

theorem K.pull (h : K n a b) (k : Y → X) :
    K (fun y => n (k y)) (fun y => a (k y)) (fun y => b (k y)) := by
  obtain ⟨p,q,g,w⟩ := h
  exact ⟨p,_,g.pull k,fun y => w (k y)⟩
theorem K.eq (h : K n a b) (e : ∀ x, b x = c x) : K n a c := (funext e : b=c) ▸ h
theorem K.input (h : K n a b) : Small n (fun x => (a x).length) := by
  obtain ⟨_,_,g,w⟩ := h
  exact g.le (fun x => (w x).input)
theorem K.size (h : K n a b) : Small n (fun x => (b x).length) := by
  obtain ⟨_,_,g,w⟩ := h
  exact g.le (fun x => (w x).output)
theorem K.source (h : Small n (fun x => (a x).length)) : K n a a :=
  ⟨Front.var (),_,h.pad,fun x => Runs.writes (Front.var_run (fun _ : Unit => a x) ())
    (by change (a x).length+(4*(a x).length+3) ≤ 10*(a x).length+10;omega)⟩
theorem K.lit (h : K n a b) (w : Word) : K n a (fun _ => w) :=
  ⟨Front.literal Unit w,_,h.input.add (.const _ (2*w.length+1)),fun x =>
    Runs.writes (Front.literal_run (fun _ => a x) w) (Nat.le_refl _)⟩

theorem K.cat (h : K n a b) (j : K n a c) : K n a (fun x => b x ++ c x) := by
  obtain ⟨p,u,g,w⟩ := h
  obtain ⟨q,v,i,z⟩ := j
  exact ⟨Front.append p q,_,(g.add i).pad,fun x =>
    ((w x).weaken (Nat.le_add_right _ (v x))).cat ((z x).weaken (Nat.le_add_left _ _))⟩
theorem K.field (h : K n a b) : K n a (fun x => Fetch.field (b x)) := by
  obtain ⟨p,u,g,w⟩ := h
  exact ⟨Front.wrap p,_,g.pad,fun x => (w x).field⟩
theorem K.pair (h : K n a b) (j : K n a c) : K n a (fun x => pair (b x) (c x)) :=
  h.field.cat j
theorem K.thenK (h : K n a b) (j : K n b c) : K n a c := by
  obtain ⟨p,u,g,w⟩ := h
  obtain ⟨q,v,i,z⟩ := j
  exact ⟨Tiny.comp p q,_,(g.add i).pad,fun x =>
    ((w x).weaken (Nat.le_add_right _ (v x))).comp ((z x).weaken (Nat.le_add_left _ _))⟩
theorem K.afterPoly (h : K n a b) (p : Retain.Test Unit) {q : Nat → Nat} (hp : IsPoly q)
    (e : ∀ x, Front.Writes p (fun _ => b x) (c x) (q (b x).length)) : K n a c :=
  h.thenK ⟨p,_,h.size.add (h.size.poly hp),fun x => Runs.writes (e x) (Nat.le_refl _)⟩
theorem K.rev (h : K n a b) : K n a (fun x => (b x).reverse) :=
  h.afterPoly (Poly.reverseProg ()) (.add (.mul (.const 6) .id) (.const 5))
    (fun x => Poly.reverse_run (fun _ : Unit => b x) ())

end Foundations.Machine.Bounded
