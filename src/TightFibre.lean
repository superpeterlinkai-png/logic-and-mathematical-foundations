import TightExact
set_option autoImplicit false

/-!
# Exact size of each individual departing ray

The bound in TightExact controls all rays by one colouring. Here an
enumeration also exhausts the histories on each particular ray. Enlarging
the fibres by an arbitrary schedule preserves universality by projection.
-/
namespace Foundations.Tight.Exact
open Recall BinaryTree FibExt ThreeProbe Classical
open ThreeStore (line)
variable {H : Type} {s : Slice H} {h : H} {b : Nat → Nat} {n k : Nat}

def Fibre (s : Slice H) (x : H) (k : Nat) :=
  ∃ f : Fin k → H, (∀ i t, s t x (f i)) ∧ (∀ i j, f i=f j → i=j) ∧
    ∀ y, (∀ t, s t x y) → ∃ i, f i=y

theorem per_ray (x : Name) (e : Leaves U base x n) : Fibre U x (n+1) := by
  have c : cap x.bits (n+1)=n+2 := (cap_eq e.1).symm.trans (large _)
  let f (i : Fin (n+1)) : Name := ⟨x.bits,i.val,x.finite,⟨n+1,by rw [c];omega⟩⟩
  refine ⟨f,fun _ t => (prefix_mem.eqv t).refl _,fun i j r => Fin.ext (congrArg Name.slot r),?_⟩
  intro y l
  have v := slot_lt (shares mem e (Nat.lt_succ_self _) (l (n+1)))
  refine ⟨⟨y.slot,v⟩,?_⟩
  have d : x.bits=y.bits := funext fun i => l (i+1) i (Nat.lt_succ_self _)
  cases x;cases y;simp_all [f]

theorem stem_fibre :
    (∀ j t, U t base (center j)) ∧ (∀ i j, center i=center j → i=j) ∧
    ∀ y, (∀ t, U t base y) → ∃ j, center j=y := by
  refine ⟨fun _ t => (prefix_mem.eqv t).refl _,fun _ _ => congrArg Name.slot,?_⟩
  intro y d
  refine ⟨y.slot,?_⟩
  have z : line=y.bits := funext fun i => d (i+1) i (Nat.lt_succ_self _)
  cases y;simp_all [center]

structure Expanded (b : Nat → Nat) where
  bits : Path
  slot : Nat
  finite : ∃ n, ∀ i, n≤i → bits i=false
  fits : ∀ n, Leaves through line bits n → slot<b n

def frame (b : Nat → Nat) : Slice (Expanded b) := fun t x y => through t x.bits y.bits

def embed (p : ∀ i, i+1≤b i) (x : Name) : Expanded b :=
  ⟨x.bits,x.slot,x.finite,fun n d => Nat.lt_of_lt_of_le (slot_lt (a:=x) d) (p n)⟩

noncomputable def project (x : Expanded b) : Name :=
  ⟨x.bits,if _e : ∃ t, x.slot+1<cap x.bits t then x.slot else 0,x.finite,by
    split
    · assumption
    exact ⟨1,first_cap _⟩⟩

theorem projection (p : ∀ i, i+1≤b i) (x : Name) : project (embed p x)=x := by
  cases x with
  | mk bits slot finite fits => simp only [project,embed,dif_pos fits]

theorem expanded_mem (b : Nat → Nat) : Memory (frame b) := Sample.memory prefix_mem Expanded.bits

theorem expanded_binary (b : Nat → Nat) : Binary (frame b) :=
  fun t x y z => binary t (project x) (project y) (project z)

theorem expanded_universal (p : ∀ i, i+1≤b i) :
    ThreeProbe.Universal (frame b) (embed p base) := by
  intro a l e
  obtain ⟨v,z⟩ := universal a l e
  have down : Down U (frame b) project := fun _ _ _ => id
  have up : Up U (frame b) project := fun _ _ y d => ⟨embed p y,d,projection p y⟩
  exact ⟨_,(morph down up v a 0 (embed p base)).mpr (by rw [projection];exact z)⟩

theorem expanded_fibre (p : ∀ i, i+1≤b i) (x : Expanded b)
    (e : Leaves (frame b) (embed p base) x n) : Fibre (frame b) x (b n) := by
  have c : Leaves through line x.bits n := e
  let f (i : Fin (b n)) : Expanded b :=
    ⟨x.bits,i.val,x.finite,fun j d => (leaves_eq prefix_mem c d) ▸ i.isLt⟩
  refine ⟨f,fun _ t => (prefix_mem.eqv t).refl _,
    fun i j r => Fin.ext (congrArg Expanded.slot r),?_⟩
  intro y l
  have v := y.fits n (shares prefix_mem c (Nat.lt_succ_self _) (l (n+1)))
  refine ⟨⟨y.slot,v⟩,?_⟩
  have d : x.bits=y.bits := funext fun i => l (i+1) i (Nat.lt_succ_self _)
  cases x;cases y;simp_all [f]

theorem fibre_lower (m : Memory s) (z : Binary s) (u : ThreeProbe.Universal s h)
    (d : ∀ x, Leaves s h x n → Fibre s x k) : n+1≤k := by
  obtain ⟨f,w,l,j⟩ := every_exit m z u n
  obtain ⟨g,_,_,r⟩ := d _ (w 0)
  have a (i : Fin (n+1)) := r (f i) (l 0 i)
  exact LinearSplit.limit_of_injection (fun i => (a i).choose) fun i k e =>
    j i k ((a i).choose_spec.symm.trans ((congrArg g e).trans (a k).choose_spec))

theorem spectrum (b : Nat → Nat) :
    (∃ (A : Type) (r : Slice A) (x : A), Memory r ∧ Binary r ∧ ThreeProbe.Universal r x ∧
      ∀ n y, Leaves r x y n → Fibre r y (b n)) ↔
    ∀ n, n+1≤b n :=
  ⟨fun ⟨_,_,_,m,z,u,c⟩ n => fibre_lower m z u (c n),
    fun p => ⟨_,_,_,expanded_mem b,expanded_binary b,expanded_universal p,
      fun _ => expanded_fibre p⟩⟩

end Foundations.Tight.Exact
