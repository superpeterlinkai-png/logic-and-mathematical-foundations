import ExpMap
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

def Testable (n : X → Nat) (a : X → Word) (P : X → Prop) :=
  ∃ t : X → Bool, Bit n a t ∧ ∀ x, t x=true ↔ P x

variable {P Q : X → Prop} {t : X → Bool}
theorem Bit.test (h : Bit n a t) : Testable n a (fun x => t x=true) :=
  ⟨t,h,fun _ => Iff.rfl⟩
theorem Testable.iff (h : Testable n a P) (e : ∀ x, P x ↔ Q x) : Testable n a Q :=
  (show P=Q from funext (fun x => propext (e x))) ▸ h
theorem Testable.toBit (h : Testable n a P) (e : ∀ x, t x=true ↔ P x) : Bit n a t := by
  obtain ⟨_,u,r⟩ := h
  exact u.eq (fun x => Bool.eq_iff_iff.mpr ((r x).trans (e x).symm))
theorem Testable.dec (h : Testable n a P) [∀ x, Decidable (P x)] :
    Bit n a (fun x => decide (P x)) := h.toBit (fun _ => decide_eq_true_iff _)
theorem Testable.neg (h : Testable n a P) : Testable n a (fun x => ¬P x) := by
  obtain ⟨_,u,r⟩ := h
  exact u.not.test.iff (fun x => by rw [Bool.not_eq_true',Bool.eq_false_iff];exact not_congr (r x))
theorem Testable.both (h : Testable n a P) (j : Testable n a Q) :
    Testable n a (fun x => P x ∧ Q x) := by
  obtain ⟨_,u,r⟩ := h
  obtain ⟨_,v,l⟩ := j
  exact (u.and v).test.iff (fun x => by simp only [Bool.and_eq_true,r,l])
theorem Testable.either (h : Testable n a P) (j : Testable n a Q) :
    Testable n a (fun x => P x ∨ Q x) := by
  obtain ⟨_,u,r⟩ := h
  obtain ⟨_,v,l⟩ := j
  exact (u.or v).test.iff (fun x => by simp only [Bool.or_eq_true,r,l])
theorem Testable.imp (h : Testable n a P) (j : Testable n a Q) :
    Testable n a (fun x => P x → Q x) :=
  (h.neg.either j).iff (fun _ => ⟨fun z t => z.resolve_left (fun u => u t),fun z => (Classical.em _).elim (fun t => Or.inr (z t)) Or.inl⟩)
theorem Testable.equiv (h : Testable n a P) (j : Testable n a Q) :
    Testable n a (fun x => P x ↔ Q x) :=
  ((h.imp j).both (j.imp h)).iff (fun _ => ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩)
theorem K.equal (h : K n a b) (j : K n a c) : Testable n a (fun x => b x=c x) :=
  (h.same j).test.iff (fun _ => decide_eq_true_iff _)

structure LinkTo (n : X → Nat) (a : X → Word) (d : Y → Word) (j : Y → X) : Prop where
  base : K (fun y => n (j y)) d (fun y => a (j y))
variable {j : Y → X} {d : Y → Word}
theorem K.atBase (h : K n a b) (r : LinkTo n a d j) :
    K (fun y => n (j y)) d (fun y => b (j y)) := r.base.thenK (h.pull j)
theorem Bit.atBase (h : Bit n a t) (r : LinkTo n a d j) :
    Bit (fun y => n (j y)) d (fun y => t (j y)) := K.atBase h r
theorem LinkTo.trans {Z : Type} {z : Z → Word} {i : Z → Y} (r : LinkTo n a d j)
    (s : LinkTo (fun y => n (j y)) d z i) : LinkTo n a z (fun v => j (i v)) :=
  ⟨r.base.atBase s⟩

def Family (n : X → Nat) (a : X → Word) {A : X → Type} [∀ x, Enum (A x)]
    (k : (x:X) → A x → Word) :=
  Listed n a k (fun x => Enum.vals (A:=A x))
variable {A : X → Type} [∀ x, Enum (A x)] {k : (x:X) → A x → Word}

theorem Family.atBase (h : Family n a k) (r : LinkTo n a d j) :
    Family (fun y => n (j y)) d (A:=fun y => A (j y)) (fun y => k (j y)) :=
  K.atBase h r

theorem zeros {B : Type} (s : B → Bool) (l : List B) :
    Breakpoint.Bits.isZero (Front.concat (fun z => [s z]) l)=true ↔ ∀ z ∈ l, ¬s z=true := by
  induction l with
  | nil => simp [Front.concat,Breakpoint.Bits.isZero]
  | cons x l ih =>
    rw [Front.concat,List.singleton_append]
    cases e : s x <;> simp [Breakpoint.Bits.isZero,ih,e]

def Uniform (n : X → Nat) (a : X → Word) (k : (x:X) → A x → Word)
    (p : (x:X) → A x → Prop) :=
  ∀ {Y : Type} (j : Y → X) {d : Y → Word} (z : (y:Y) → A (j y)),
    LinkTo n a d j → K (fun y => n (j y)) d (fun y => k (j y) (z y)) →
      Testable (fun y => n (j y)) d (fun y => p (j y) (z y))

theorem Family.some {p : (x:X) → A x → Prop} (h : Family n a k) (u : Uniform n a k p) :
    Testable n a (fun x => ∃ i, p x i) := by
  let l := fun x => Enum.vals (A:=A x)
  have g := Listed.item h
  obtain ⟨t,ht,et⟩ := u (fun z : Item l => z.1) (fun z => z.2.val) ⟨g.fst⟩ g.snd
  let b := fun x (i:A x) => t ⟨x,i,Enum.all i⟩
  have k₀ := Listed.flat (o:=fun x i => [b x i]) h ht
  refine k₀.isZero.not.test.iff (fun x => ?_)
  have e (i:A x) : b x i=true ↔ p x i := et ⟨x,i,Enum.all _⟩
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  rw [Ne,zeros (b x)]
  simp only [e]
  exact ⟨fun m => Classical.byContradiction (fun z => m (fun i _ t => z ⟨i,t⟩)),
    fun ⟨i,z⟩ m => m i (Enum.all _) z⟩

theorem Family.all {p : (x:X) → A x → Prop} (h : Family n a k) (u : Uniform n a k p) :
    Testable n a (fun x => ∀ i, p x i) :=
  (h.some (p:=fun x i => ¬ p x i) (fun {_} j {_} z r e => (u j z r e).neg)).neg.iff
    (fun _ => by simp [Classical.not_not])

end Foundations.Machine.Bounded
