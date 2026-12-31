import Split
set_option autoImplicit false
namespace Foundations.DomainChange
open Polynomial Polynomial.Rig Guarded Split Classical
noncomputable section
variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
variable {D E : Domain} {X Y Z : Scope} {op : Operator K}

structure Injection (D E : Domain) where
  map : D.val → E.val
  inj : ∀ {a b}, map a = map b → a=b

def send (i : Injection D E) (x : Row D X) : Row E X := fun a => i.map (x a)

theorem cancel (i : Injection D E) {x y : Row D X} (h : send i x=send i y) : x=y :=
  funext fun a => i.inj (congrFun h a)

structure Extension (i : Injection D E) (f : Table D X K) (g : Table E X K) : Prop where
  agrees : ∀ x, g (send i x)=f x
  zero : ∀ y, (∀ x, send i x ≠ y) → g y=0

def Natural (op : Operator K) := ∀ {D E : Domain} (i : Injection D E) {X Y Z : Scope}
    (a : Emb Z X) (b : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (l' : Table E X K) (r' : Table E Y K),
    Extension i l l' → Extension i r r' → Extension i (op.run a b l r) (op.run a b l' r')

theorem mass {f : Table D X K} {g : Table E X K} {i : Injection D E} (h : Extension i f g) :
    total g (rows E X) = total f (rows D X) := by
  have e : g = fun y => total (fun x => if send i x=y then f x else 0) (rows D X) := by
    funext y
    by_cases p : ∃ x, send i x=y
    · obtain ⟨x,rfl⟩ := p
      have same : ∀ u : Row D X, send i u=send i x ↔ u=x :=
        fun u => ⟨cancel i,congrArg (send i)⟩
      simp only [same,h.agrees,row_single]
    · have n : ∀ x, send i x≠y := fun x q => p ⟨x,q⟩
      rw [h.zero y n]
      exact (total_zero _ _ (fun x _ => if_neg (n x))).symm
  rw [e,total_swap]
  apply congrArg (fun v => total v (rows D X))
  funext x
  simpa only [show ∀ y, send i x=y ↔ y=send i x from fun _ => eq_comm] using row_single (send i x) (fun _ => f x)

theorem projection (a : Emb Z X) {f : Table D X K} {g : Table E X K}
    {i : Injection D E} (h : Extension i f g) (z : Row D Z) :
    proj a g (send i z)=proj a f z := by
  apply mass (i:=i)
  constructor
  · intro x
    have e : cut a (send i x)=send i z ↔ cut a x=z :=
      ⟨fun p => cancel i p,congrArg (send i)⟩
    simp only [e,h.agrees]
  · intro y n
    simp only [h.zero y n,ite_self]

theorem standard_natural : Natural (standard (K:=K)) := by
  intro D E i X Y Z a b l r v w h k
  constructor
  · intro x
    change v (send i x)*proj b w (send i (cut a x))=l x*proj b r (cut a x)
    rw [h.agrees,projection b k]
  · intro y n
    change v y*_=0
    rw [h.zero y n,zm]

def sendBit (b : Bool) : Injection pointDomain binaryDomain :=
  ⟨fun _ => b,fun _ => rfl⟩

def blankTest (op : Operator K) :=
  op.run emptyKey (.ident blank) (fun _ => 0) (fun _ => 1) (pt one)

theorem test_any (nat : Natural op) (v : K) :
    op.run emptyKey (.ident blank) (fun _ => 0) (fun _ => v) (pt one)=0 := by
  have h : ∀ b : Bool, Extension (sendBit b)
      (op.run emptyKey (.ident blank) (fun _ => 0) (fun _ => v))
      (op.run emptyKey (.ident blank) (fun _ => 0) (fun _ => v)) := by
    intro b
    apply nat
    · exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    · refine ⟨fun _ => rfl,fun y n => False.elim (n (emptyRow _) ?_)⟩
      exact (only_empty _).trans (only_empty _).symm
  refine ((h false).agrees (pt one)).symm.trans ((h true).zero _ ?_)
  exact fun x e => Bool.noConfusion (congrFun e ())

theorem test_zero (nat : Natural op) : blankTest op=0 := test_any nat 1

/-- Domain independence plus just the saturation clause forces zero-sum freeness.
    No polynomial or positivity hypothesis is used. -/
def Saturates (op : Operator K) :=
  ∀ {D : Domain} {X Y Z : Scope} (a : Emb Z X) (b : Emb Z Y)
    (l : Table D X K) (r : Table D Y K),
    (∀ z, Below (proj b r z) (proj a l z)) → proj a (op.run a b l r)=proj b r

theorem positive (h : Saturates op) (g : Natural op) : Positive K := by
  intro a b z
  have e := h (D:=pointDomain) emptyKey (.ident blank) (fun _ => 0) (fun _ => a)
    (fun w => by rw [proj_pt,proj_pt];exact ⟨b,z⟩)
  have q := congrFun e (pt blank)
  simp only [proj_pt] at q
  exact q.symm.trans (test_any g a)

theorem exact_test (law : Laws op) (pol : PolynomialOp op) : blankTest op=scalar op 0 1 := by
  obtain ⟨s⟩ := necessary law pol
  have h := congrFun (s.forced_total law pol (D:=pointDomain) emptyKey (.ident blank)
    (fun _ => 0) (fun _ => 1)) (pt blank)
  simp only [proj_pt,mz,zm,mo,za] at h
  exact h.trans (s.scalar_unit law pol).symm

theorem natural_iff (law : Laws op) (pol : PolynomialOp op) :
    Natural op ↔ QueryDefinable op := by
  refine ⟨fun n => (definable_iff_scalar_zero law pol).mpr
    ((exact_test law pol).symm.trans (test_zero n)),fun h => ?_⟩
  rw [(definable_iff.mp ⟨law,h⟩).2]
  exact standard_natural

theorem one_test (law : Laws op) (pol : PolynomialOp op) :
    Natural op ↔ blankTest op=0 := by
  rw [natural_iff law pol,definable_iff_scalar_zero law pol,exact_test law pol]

theorem collapse : Laws op ∧ PolynomialOp op ∧ Natural op ↔ LatticeRig K ∧ op=standard := by
  constructor
  · rintro ⟨h,v,g⟩
    exact (polynomial_iff (positive (op:=op) h.p4 g)).mp ⟨h,v⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.laws,QueryDefinable.polynomial (op:=standard (K:=K)) standard_equiexpressive.1,standard_natural⟩
end
end Foundations.DomainChange
