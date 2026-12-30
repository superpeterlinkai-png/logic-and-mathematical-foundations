import Domain

/-! Input arities for polynomial semijoins commuting with injective data maps. -/
set_option autoImplicit false
namespace Foundations.Keyed
open Polynomial Polynomial.Rig Guarded Split DomainChange Classical
noncomputable section

variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
variable {D E : Domain} {X Y Z : Scope} {op : Operator K} {S : Schema}
local instance : Std.Associative (α:=K) (· + ·) := ⟨asAdd⟩
local instance : Std.Commutative (α:=K) (· + ·) := ⟨plus⟩
local instance : Std.Associative (α:=K) (· * ·) := ⟨asMul⟩
local instance : Std.Commutative (α:=K) (· * ·) := ⟨times⟩

/-- Fix both column maps. Data sets and their injections still vary freely. -/
def AtShape (op : Operator K) (i : Emb Z X) (j : Emb Z Y) : Prop :=
  ∀ {D E : Domain} (f : Injection D E) {l : Table D X K} {r : Table D Y K}
    {l' : Table E X K} {r' : Table E Y K},
    Extension f l l' → Extension f r r' →
    Extension f (op.run i j l r) (op.run i j l' r')

def Profile := ∀ {X Y Z : Scope}, Emb Z X → Emb Z Y → Prop

def On (P : Profile) (op : Operator K) : Prop :=
  ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y), P i j → AtShape op i j

def Has (P : Profile) (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] : Prop :=
  ∃ op : Operator K, Laws op ∧ PolynomialOp op ∧ On P op

/-- A polynomial function of one variable, represented on a diagonal. -/
def PolyInverse (K : Type) [Add K] [Mul K] : Prop :=
  ∃ q : K → K → K, Poly q ∧ ∀ x, x*x*q x x=x

theorem compose {p : K → K → K} (hp : Poly p) {d : DB S D K → K} (h : MPoly S D d) :
    MPoly S D (fun t => p (d t) (d t)) := by
  induction hp with
  | coeff c => exact .coeff c
  | left | right => exact h
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v

/-- A singleton is placed at the constant row over b, for an arbitrary arity. -/
def atom (X : Scope) (b : Bool) (a : K) : Table binaryDomain X K :=
  fun x => if x=send (sendBit b) (pt X) then a else 0

theorem atom_ext (b : Bool) (a : K) :
    Extension (sendBit b) (fun _ : Row pointDomain X => a) (atom X b a) := by
  constructor
  · intro x
    exact if_pos (congrArg (send (sendBit b)) (funext fun _ => rfl))
  · intro y n
    exact if_neg (fun h => n (pt X) h.symm)

theorem atom_zero (b c : Bool) :
    Extension (sendBit b) (fun _ : Row pointDomain X => (0:K)) (atom X c 0) := by
  exact ⟨fun _ => ite_self _,fun _ _ => ite_self _⟩

theorem atom_proj (i : Emb Z X) (hz : ¬ Nonempty Z.val) (b : Bool) (a : K) :
    proj i (atom X b a)=fun _ => a := by
  funext z
  have same : ∀ x : Row binaryDomain X, cut i x=z :=
    fun _ => funext (fun t => False.elim (hz ⟨t⟩))
  simp only [proj,same,if_true,atom]
  exact row_single _ (fun _ => a)

def probe (op : Operator K) (i : Emb Z X) (j : Emb Z Y) (a b : K) :=
  op.run i j (atom X false a) (atom Y true b) (send (sendBit true) (pt X))

theorem probe_poly (pol : PolynomialOp op) (i : Emb Z X) (j : Emb Z Y) :
    Poly (probe op i j) := by
  apply (pol i j (send (sendBit true) (pt X))).specialize
    (fun a b => inputs (atom X false a) (atom Y true b))
  intro r x
  cases r
  · change Poly (fun _ b => atom Y true b x)
    unfold atom
    split
    · exact .right
    · exact .coeff 0
  · change Poly (fun a _ => atom X false a x)
    unfold atom
    split
    · exact .left
    · exact .coeff 0

theorem probe_right {i : Emb Z X} {j : Emb Z Y}
    (nat : AtShape op i j) (rules : RingRules op) (b : K) :
    probe op i j 0 b=b := by
  have h := (nat (sendBit true) (atom_zero true false) (atom_ext true b)).agrees (pt X)
  have e := congrFun (rules.totals (D:=pointDomain) i j (fun _ => 0) (fun _ => b)) (pt Z)
  rw [proj_pt,proj_pt] at e
  exact h.trans e

theorem away (hx : Nonempty X.val) (x : Row pointDomain X) :
    send (sendBit false) x ≠ send (sendBit true) (pt X) :=
  fun e => Bool.noConfusion (congrFun e (choice hx))

theorem probe_left {i : Emb Z X} {j : Emb Z Y}
    (hx : Nonempty X.val) (nat : AtShape op i j) (a : K) :
    probe op i j a 0=0 :=
  (nat (sendBit false) (atom_ext false a) (atom_zero false true)).zero _ (away hx)

theorem probe_diagonal (i : Emb Z X) (j : Emb Z Y) (hx : Nonempty X.val)
    (hz : ¬ Nonempty Z.val) (rules : RingRules op) (a : K) :
    probe op i j a a=0 := by
  unfold probe
  rw [rules.preserve i j _ _ ((atom_proj i hz false a).trans (atom_proj j hz true a).symm)]
  exact if_neg (fun h => away hx (pt X) h.symm)

theorem forced_inverse {p : K → K → K} (ring : RingRig K) (h : Poly p)
    (right : ∀ b, p 0 b=b) (left : ∀ a, p a 0=0) (diag : ∀ a, p a a=0) :
    PolyInverse K := by
  obtain ⟨v,neg⟩ := ring 1
  have pol : Poly (fun a b => b+v*p a b) := .add .right (.mul (.coeff v) h)
  obtain ⟨q,hq,e⟩ := factor pol
    (fun b => by rw [right,inverse_mul neg]) (fun a => by rw [left,mz,az])
  refine ⟨q,hq,fun a => ?_⟩
  have f := e a a
  rw [diag,mz,az] at f
  exact f.symm

theorem necessary_inverse {i : Emb Z X} {j : Emb Z Y}
    (hx : Nonempty X.val) (hz : ¬ Nonempty Z.val) (ring : RingRig K)
    (law : Laws op) (pol : PolynomialOp op) (nat : AtShape op i j) : PolyInverse K :=
  let rules := (ring_laws_iff ring).mp law
  forced_inverse ring (probe_poly pol i j) (probe_right nat rules)
    (probe_left hx nat) (probe_diagonal i j hx hz rules)

/-- A nonempty left arity and a zero-column right input already force positivity. -/
theorem necessary_positive {i : Emb Z X} {j : Emb Z Y}
    (hx : Nonempty X.val) (hy : ¬ Nonempty Y.val)
    (sat : Saturates op) (nat : AtShape op i j) : Positive K := by
  intro a b h
  have k : ∀ c, Extension (sendBit c) (fun _ : Row pointDomain Y => a)
      (fun _ : Row binaryDomain Y => a) :=
    fun _ => ⟨fun _ => rfl,fun _ n =>
      False.elim (n (pt Y) (funext fun t => False.elim (hy ⟨t⟩)))⟩
  have pair : ∀ c, Extension (sendBit c)
      (op.run i j (fun _ => 0) (fun _ => a))
      (op.run i j (fun _ => 0) (fun _ => a)) :=
    fun c => nat (sendBit c) ⟨fun _ => rfl,fun _ _ => rfl⟩ (k c)
  have e := congrFun (sat (D:=pointDomain) i j (fun _ => 0) (fun _ => a)
    (fun z => by rw [proj_pt,proj_pt]; exact ⟨b,h⟩)) (pt Z)
  rw [proj_pt,proj_pt] at e
  exact e.symm.trans (((pair true).agrees (pt X)).symm.trans
    ((pair false).zero _ (away hx)))

/-- Read a default data value from a row whenever a column is present. -/
def pick (y : Row D Y) : D.val :=
  if h : Nonempty Y.val then y (choice h) else D.point

def fill (i : Emb Z X) (z : Row D Z) (d : D.val) : Row D X :=
  fun x => if h : ∃ t, i.use t=x then z (choose h) else d

theorem restrict_fill (i : Emb Z X) (z : Row D Z) (d : D.val) :
    cut i (fill i z d)=z := by
  funext t
  have h : ∃ v, i.use v=i.use t := ⟨t,rfl⟩
  dsimp only [cut,fill]
  rw [dif_pos h,i.inj (choose_spec h)]

def route (i : Emb Z X) (j : Emb Z Y) (y : Row D Y) : Row D X :=
  fill i (cut j y) (pick y)

theorem restrict_route (i : Emb Z X) (j : Emb Z Y) (y : Row D Y) :
    cut i (route i j y)=cut j y := restrict_fill i _ _

theorem route_send (i : Emb Z X) (j : Emb Z Y) (source : Nonempty X.val → Nonempty Y.val)
    (f : Injection D E) (y : Row D Y) : route i j (send f y)=send f (route i j y) := by
  funext x
  simp only [route,fill,pick,dif_pos (source ⟨x⟩),send,cut]
  split <;> rfl

/-- The common-key case needs no inverse polynomial. -/
def anchor (i : Emb Z X) (z : Row D Z) : Row D X := route i (.ident Z) z

theorem restrict_anchor (i : Emb Z X) (z : Row D Z) : cut i (anchor i z)=z :=
  restrict_route i (.ident Z) z

def keyedWeights : Weights K where
  value i x := if x=anchor i (cut i x) then 1 else 0
  sum := by
    intro D X Z i z
    have h := row_single (anchor i z) (fun _ => (1:K))
    refine Eq.trans ?_ h
    apply congrArg (fun u => total u (rows D X))
    funext x
    dsimp only
    by_cases e : cut i x=z
    · rw [if_pos e,e]
    · have ne : x≠anchor i z := fun c => e ((congrArg (cut i) c).trans (restrict_anchor i z))
      rw [if_neg e,if_neg ne]

theorem proj_ext (i : Emb Z X) {f : Injection D E} {l : Table D X K} {l' : Table E X K}
    (h : Extension f l l') : Extension f (proj i l) (proj i l') := by
  refine ⟨projection i h,?_⟩
  intro z n
  apply total_zero
  intro x _
  by_cases e : cut i x=z
  · rw [if_pos e]
    apply h.zero
    intro y p
    apply n (cut i y)
    exact (congrArg (cut i) p).trans e
  · exact if_neg e

theorem keyed_natural (s : Parts K) (i : Emb Z X) (j : Emb Z Y)
    (key : Nonempty X.val → Nonempty Z.val) : AtShape (s.weighted keyedWeights) i j := by
  intro D E f l r l' r' h k
  have move : ∀ z : Row D Z, anchor i (send f z)=send f (anchor i z) :=
    route_send i (.ident Z) key f
  constructor
  · intro x
    have e : send f x=anchor i (cut i (send f x)) ↔ x=anchor i (cut i x) := by
      change send f x=anchor i (send f (cut i x)) ↔ _
      rw [move]
      exact ⟨cancel f,congrArg (send f)⟩
    have L : proj i l' (cut i (send f x))=proj i l (cut i x) := projection i h _
    have R : proj j r' (cut i (send f x))=proj j r (cut i x) := projection j k _
    simp only [Parts.weighted,keyedWeights,Parts.balance,h.agrees,L,R,e]
  · intro y n
    dsimp only [Parts.weighted,keyedWeights,Parts.balance]
    rw [h.zero y n,mz,zm,mz,az,za]
    by_cases e : y=anchor i (cut i y)
    · have no : ∀ z, send f z≠cut i y :=
        fun z p => n (anchor i z) ((move z).symm.trans ((congrArg (anchor i) p).trans e.symm))
      rw [(proj_ext i h).zero _ no,(proj_ext j k).zero _ no,mz,mz,az,mz]
    · rw [if_neg e,zm]

/-- Aggregate a right table on the left rows obtained by copying one right column. -/
def relocate (i : Emb Z X) (j : Emb Z Y) (r : Table D Y K) : Table D X K :=
  fun x => total (fun y => if route i j y=x then r y else 0) (rows D Y)

theorem relocate_proj (i : Emb Z X) (j : Emb Z Y) (r : Table D Y K) :
    proj i (relocate i j r)=proj j r := by
  funext z
  simp only [proj,relocate,total_if]
  rw [total_swap]
  apply congrArg (fun g => total g (rows D Y))
  funext y
  have e : ∀ x, (if cut i x=z then (if route i j y=x then r y else 0) else 0) =
      if x=route i j y then (if cut j y=z then r y else 0) else 0 := by
    intro x
    by_cases h : x=route i j y
    · subst x
      simp only [if_true,restrict_route]
    · rw [if_neg h,if_neg (Ne.symm h),ite_self]
  simp only [e]
  exact row_single _ (fun _ => if cut j y=z then r y else 0)

theorem relocate_ext (i : Emb Z X) (j : Emb Z Y)
    (source : Nonempty X.val → Nonempty Y.val) {f : Injection D E}
    {r : Table D Y K} {r' : Table E Y K} (h : Extension f r r') :
    Extension f (relocate i j r) (relocate i j r') := by
  constructor
  · intro x
    apply mass (i:=f)
    constructor
    · intro y
      have e : route i j (send f y)=send f x ↔ route i j y=x := by
        rw [route_send i j source]
        exact ⟨cancel f,congrArg (send f)⟩
      simp only [e,h.agrees]
    · intro y n
      rw [h.zero y n,ite_self]
  · intro x n
    apply total_zero
    intro y _
    by_cases e : route i j y=x
    · rw [if_pos e]
      apply h.zero
      intro u p
      exact n (route i j u) ((route_send i j source f u).symm.trans
        ((congrArg (route i j) p).trans e))
    · exact if_neg e

theorem relocate_poly (i : Emb Z X) (j : Emb Z Y)
    {r : DB S D K → Table D Y K} (h : PolyTable r) :
    PolyTable (fun d => relocate i j (r d)) := by
  intro x
  apply MPoly.sum
  intro y
  by_cases e : route i j y=x
  · simp only [if_pos e]
    exact h y
  · simp only [if_neg e]
    exact .coeff 0

def gap (v : K) (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    Table D Z K := fun z => proj j r z + v*proj i l z

def patch (v : K) (q : K → K → K) : Operator K where
  run i j l r x :=
    let d := gap v i j l r (cut i x)
    l x + (relocate i j r x+v*l x) * (d*q d d)

theorem patch_rules {v : K} (neg : 1+v=0) {q : K → K → K}
    (inv : ∀ x, x*x*q x x=x) : RingRules (patch v q) where
  preserve i j l r same := by
    funext x
    simp only [patch,gap,←same,inverse_mul neg,zm,mz,az]
  totals i j l r := by
    let d := gap v i j l r
    change proj i (fun x => l x+(relocate i j r x+v*l x)*
      (d (cut i x)*q (d (cut i x)) (d (cut i x))))=proj j r
    rw [proj_add,proj_pull i (fun x => relocate i j r x+v*l x)
      (fun z => d z*q (d z) (d z)),proj_add,proj_scale,relocate_proj]
    funext z
    change proj i l z + d z * (d z * q (d z) (d z)) = proj j r z
    rw [←asMul,inv]
    calc
      _ = proj j r z + (proj i l z + v*proj i l z) := by dsimp only [d,gap]; ac_rfl
      _ = _ := by rw [inverse_mul neg,az]

theorem patch_poly (v : K) {q : K → K → K} (hq : Poly q) : PolynomialOp (patch v q) := by
  intro D X Y Z i j x
  have L : PolyTable (fun d : DB (pair X Y) D K => (d true : Table D X K)) :=
    fun t => MPoly.cell (S:=pair X Y) true t
  have R : PolyTable (fun d : DB (pair X Y) D K => (d false : Table D Y K)) :=
    fun t => MPoly.cell (S:=pair X Y) false t
  have d : MPoly (pair X Y) D (fun t : DB (pair X Y) D K =>
      gap v i j (t true) (t false) (cut i x)) :=
    .add (R.project j _) (.mul (.coeff v) (L.project i _))
  exact .add (L x) (.mul (.add (relocate_poly i j R x) (.mul (.coeff v) (L x)))
    (.mul d (compose hq d)))

theorem patch_natural (v : K) (q : K → K → K) (i : Emb Z X) (j : Emb Z Y)
    (source : Nonempty X.val → Nonempty Y.val) : AtShape (patch v q) i j := by
  intro D E f l r l' r' h k
  have move := relocate_ext i j source k
  constructor
  · intro x
    have L : proj i l' (cut i (send f x))=proj i l (cut i x) := projection i h _
    have R : proj j r' (cut i (send f x))=proj j r (cut i x) := projection j k _
    simp only [patch,gap,h.agrees,move.agrees,L,R]
  · intro y n
    simp only [patch,h.zero y n,move.zero y n,mz,az,zm]

/-- Domain naturality passes to each algebraic component. -/
theorem table_ext (a : Component K) {f : Injection D E} {l : Table D X K} {l' : Table E X K}
    (h : Extension f l l') : Extension f (a.table l) (a.table l') := by
  constructor
  · intro x
    exact congrArg a.send (h.agrees x)
  · intro y n
    exact (congrArg a.send (h.zero y n)).trans a.send_zero

theorem under_ext {a : Component K} {f : Injection D E} {l : Table D X (Slice a)}
    {l' : Table E X (Slice a)} (h : Extension f l l') : Extension f (underlying l) (underlying l') :=
  ⟨fun x => congrArg Slice.val (h.agrees x),fun y n => congrArg Slice.val (h.zero y n)⟩

theorem induced_natural (a : Component K) {i : Emb Z X} {j : Emb Z Y} (nat : AtShape op i j) :
    AtShape (a.induced op) i j :=
  fun f _ _ _ _ h k => table_ext a (nat f (under_ext h) (under_ext k))

theorem merged_natural (s : Parts K) {q : Operator (Slice s.right)} {i : Emb Z X} {j : Emb Z Y}
    (nat : AtShape q i j) : AtShape (s.merge q) i j := by
  intro D E f l r l' r' h k
  have n := nat f (table_ext s.right h) (table_ext s.right k)
  constructor
  · intro x
    have R : proj j r' (cut i (send f x))=proj j r (cut i x) := projection j k _
    simp only [Parts.merge,h.agrees,R,n.agrees]
  · intro y p
    simp only [Parts.merge,h.zero y p,n.zero y p,mz,zm]
    exact az _

def shared : Profile := fun {_ _ Z} _ _ => Nonempty Z.val
def positiveArity : Profile := fun {X Y _} _ _ => Nonempty X.val ∧ Nonempty Y.val

theorem ring_iff (ring : RingRig K) : Has positiveArity K ↔ PolyInverse K := by
  constructor
  · rintro ⟨op,law,pol,nat⟩
    exact necessary_inverse (i:=emptyKey) (j:=emptyKey) ⟨()⟩ (fun ⟨x⟩ => nomatch x) ring law pol
      (nat emptyKey emptyKey ⟨⟨()⟩,⟨()⟩⟩)
  · rintro ⟨q,hq,e⟩
    obtain ⟨v,neg⟩ := ring 1
    refine ⟨patch v q,(ring_laws_iff ring).mpr (patch_rules neg e),patch_poly v hq,?_⟩
    intro X Y Z i j ok
    exact patch_natural v q i j (fun _ => ok.2)

theorem shared_iff : Has shared K ↔ ProductForm K := by
  rw [←parts_iff_product]
  constructor
  · rintro ⟨_,law,pol,_⟩
    exact necessary law pol
  · rintro ⟨s⟩
    refine ⟨_,s.weighted_laws keyedWeights,s.weighted_poly keyedWeights,?_⟩
    intro X Y Z i j ok
    exact keyed_natural s i j (fun _ => ok)

theorem positiveArity_iff : Has positiveArity K ↔
    ∃ s : Parts K, PolyInverse (Slice s.right) := by
  constructor
  · rintro ⟨op,law,pol,nat⟩
    obtain ⟨s⟩ := necessary law pol
    refine ⟨s,(ring_iff s.ring).mp ⟨_,s.right.laws law,s.right.polynomial pol,?_⟩⟩
    intro X Y Z i j h
    exact induced_natural s.right (nat i j h)
  · rintro ⟨s,h⟩
    obtain ⟨q,law,pol,nat⟩ := (ring_iff s.ring).mpr h
    refine ⟨_,s.merge_laws ((ring_laws_iff s.ring).mp law),s.merge_poly pol,?_⟩
    intro X Y Z i j ok
    exact merged_natural s (nat i j ok)

/-- Only the left arity matters when both inputs have no columns. -/
def Anchored (P : Profile) : Prop :=
  ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y),
    P i j → Nonempty X.val → Nonempty Z.val

def Supplied (P : Profile) : Prop :=
  ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y),
    P i j → Nonempty X.val → Nonempty Y.val

def RegularParts (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K] : Prop :=
  ∃ s : Parts K, PolyInverse (Slice s.right)

theorem classify_profile (P : Profile) :
    Has P K ↔ (Anchored P ∧ ProductForm K) ∨
      (Supplied P ∧ RegularParts K) ∨ LatticeRig K := by
  constructor
  · rintro ⟨op,law,pol,nat⟩
    obtain ⟨s⟩ := necessary law pol
    by_cases lat : LatticeRig K
    · exact .inr (.inr lat)
    have source : Supplied P := by
      intro X Y Z i j ok hx
      exact byContradiction (fun hy =>
        lat (pol.lattice law (necessary_positive hx hy law.p4 (nat i j ok))))
    by_cases inv : RegularParts K
    · exact .inr (.inl ⟨source,inv⟩)
    refine .inl ⟨?_,parts_iff_product.mp ⟨s⟩⟩
    intro X Y Z i j ok hx
    exact byContradiction (fun hz => inv ⟨s,necessary_inverse hx hz s.ring
      (s.right.laws law) (s.right.polynomial pol) (induced_natural s.right (nat i j ok))⟩)
  · rintro (⟨key,form⟩ | ⟨source,s,q,hq,e⟩ | lat)
    · obtain ⟨s⟩ := parts_iff_product.mpr form
      refine ⟨_,s.weighted_laws keyedWeights,s.weighted_poly keyedWeights,?_⟩
      intro X Y Z i j ok
      exact keyed_natural s i j (key i j ok)
    · refine ⟨_,s.merge_laws (patch_rules s.minus_neg e),s.merge_poly (patch_poly s.minus hq),?_⟩
      intro X Y Z i j ok
      exact merged_natural s (patch_natural s.minus q i j (source i j ok))
    · obtain ⟨law,pol,nat⟩ := collapse.mpr ⟨lat,rfl⟩
      refine ⟨_,law,pol,?_⟩
      intro X Y Z i j _ D E f l r l' r' h k
      exact nat f i j l r l' r' h k

/-- All hypotheses can be restricted to the same family of shapes. -/
structure LocalLaw (op : Operator K) (i : Emb Z X) (j : Emb Z Y) : Prop where
  p1 : ∀ {D} (l : Table D X K) (r : Table D Y K),
    Consistent i j l r → op.run i j l r=l
  p2 : ∀ {D} (l : Table D X K) (r : Table D Y K) x, Below (op.run i j l r x) (l x)
  p3 : ∀ {D} (l : Table D X K) (r : Table D Y K) z,
    Below (proj i (op.run i j l r) z) (proj j r z)
  p4 : ∀ {D} (l : Table D X K) (r : Table D Y K),
    (∀ z, Below (proj j r z) (proj i l z)) → proj i (op.run i j l r)=proj j r
  poly : ∀ {D : Domain} (x : Row D X),
    MPoly (pair X Y) D (fun d => op.run i j (d true) (d false) x)

def Fits (P : Profile) (op : Operator K) : Prop :=
  ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y), P i j → LocalLaw op i j

def Live (P : Profile) := ∃ (X Y Z : Scope) (i : Emb Z X) (j : Emb Z Y), P i j

theorem local_parts {i : Emb Z X} {j : Emb Z Y} (h : LocalLaw op i j) :
    Nonempty (Parts K) := by
  let p := fun a b : K => op.run i j (fun _ => a) (fun _ => b) (pt X)
  have hp : Poly p := by
    apply (h.poly (pt X)).specialize
      (fun a b => inputs (X:=X) (Y:=Y) (fun _ => a) (fun _ => b))
    intro r t
    cases r
    · exact .right
    · exact .left
  have fixed : ∀ a b, Below b a → p a b=b := by
    intro a b e
    have f := congrFun (h.p4 (D:=pointDomain) (fun _ => a) (fun _ => b)
      (fun z => by rw [proj_pt,proj_pt]; exact e)) (pt Z)
    rw [proj_pt,proj_pt] at f
    exact f
  have zero : ∀ b, Below (p 0 b) 0 :=
    fun b => h.p2 (fun _ => 0) (fun _ => b) (pt X)
  obtain ⟨v,hv⟩ := zero 1
  have top := force_top hp fixed hv
  refine ⟨⟨1+v,p 0 1,v,?_,hv,top,force_square hp fixed zero top⟩⟩
  rw [asAdd,plus v,hv,az]

def complete (P : Profile) (op alt : Operator K) : Operator K where
  run i j l r := if P i j then op.run i j l r else alt.run i j l r

theorem completion {P : Profile} (live : Live P) (h : Fits P op) :
    ∃ t : Operator K, Laws t ∧ PolynomialOp t ∧
      ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y), P i j →
        ∀ (l : Table D X K) (r : Table D Y K), t.run i j l r=op.run i j l r := by
  obtain ⟨_,_,_,a,b,w⟩ := live
  obtain ⟨s⟩ := local_parts (h a b w)
  refine ⟨complete P op s.build,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro D X Y Z i j l r c
    dsimp only [complete]
    split
    · next ok => exact (h i j ok).p1 l r c
    · exact s.laws.p1 i j l r c
  · intro D X Y Z i j l r x
    dsimp only [complete]
    split
    · next ok => exact (h i j ok).p2 l r x
    · exact s.laws.p2 i j l r x
  · intro D X Y Z i j l r z
    dsimp only [complete]
    split
    · next ok => exact (h i j ok).p3 l r z
    · exact s.laws.p3 i j l r z
  · intro D X Y Z i j l r c
    dsimp only [complete]
    split
    · next ok => exact (h i j ok).p4 l r c
    · exact s.laws.p4 i j l r c
  · intro D X Y Z i j x
    by_cases ok : P i j
    · simp only [complete,if_pos ok]
      exact (h i j ok).poly x
    · simp only [complete,if_neg ok]
      exact s.polynomial i j x
  · intro D X Y Z i j ok l r
    exact if_pos ok

theorem restricted_iff {P : Profile} (live : Live P) :
    (∃ op : Operator K, Fits P op ∧ On P op) ↔ Has P K := by
  constructor
  · rintro ⟨op,h,n⟩
    obtain ⟨t,law,pol,same⟩ := completion live h
    refine ⟨t,law,pol,?_⟩
    intro X Y Z i j ok D E f l r l' r' u v
    rw [same i j ok,same i j ok]
    exact n i j ok f u v
  · rintro ⟨op,law,pol,n⟩
    refine ⟨op,?_,n⟩
    intro X Y Z i j _
    exact ⟨law.p1 i j,law.p2 i j,law.p3 i j,law.p4 i j,pol i j⟩

/-- The separation already occurs on the allowed two-column/one-column query. -/
def ScalarGuard (op : Operator K) : Prop :=
  ∃ q : Query (pair two one) two, ∀ (D : Domain) (l : Table D two K) (r : Table D one K),
    q.eval (inputs l r) = op.run first (.ident one) l r

theorem scalar_guard_zero (h : ScalarGuard op) : scalar op 0 1=0 := by
  obtain ⟨q,hq⟩ := h
  have e := q.zero_left (fun _ => (0:K)) (fun _ => 1) (fun _ => rfl) (pt two)
  rw [hq] at e
  exact e

theorem scalar_guard_iff (law : Laws op) (pol : PolynomialOp op) :
    ScalarGuard op ↔ Natural op := by
  rw [natural_iff law pol,definable_iff_scalar_zero law pol]
  refine ⟨scalar_guard_zero,fun z => ?_⟩
  obtain ⟨q,hq⟩ := (definable_iff_scalar_zero law pol).mpr z (basic first (.ident one))
  exact ⟨q,fun D l r => hq (inputs l r)⟩

def Separated (P : Profile) (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] : Prop :=
  ∃ op : Operator K, Laws op ∧ PolynomialOp op ∧ On P op ∧
    scalar op 0 1=1 ∧ blankTest op=1 ∧ op≠standard ∧ ¬ ScalarGuard op ∧
    ¬ QueryDefinable op ∧ ¬ Natural op

theorem separates {P : Profile} (ring : RingRig K) (nt : (1:K)≠0)
    (has : Has P K) : Separated P K := by
  obtain ⟨op,law,pol,n⟩ := has
  have sc := law.scalar_fixed 0 1 (ring_below ring _ _)
  have blank := (exact_test law pol).trans sc
  have fail : ¬ Natural op := fun h => nt (blank.symm.trans (test_zero h))
  refine ⟨op,law,pol,n,sc,blank,?_,fun h => fail ((scalar_guard_iff law pol).mp h),
    fun h => fail ((natural_iff law pol).mpr h),fail⟩
  intro e
  rw [e] at fail
  exact fail standard_natural

theorem shared_counterexample (ring : RingRig K) (nt : (1:K)≠0) :
    Separated shared K :=
  separates ring nt (shared_iff.mpr (exists_polynomial_iff.mp (ring_has_polynomial ring)))

theorem bit_counterexample : Separated positiveArity Bit := by
  have r : RingRig Bit := fun x => ⟨x,by cases x <;> decide⟩
  exact separates r (by decide) ((ring_iff r).mpr ⟨_,.coeff 1,fun x => by cases x <;> decide⟩)

/-- The polynomial condition is equivalent to a bounded exponent on the ring factor. -/
def power (x : K) : Nat → K
  | 0 => 1
  | n+1 => x*power x n

def Reduced (K : Type) [Mul K] [OfNat K 0] : Prop := ∀ x : K, x*x=0 → x=0

def Periodic (K : Type) [Mul K] [OfNat K 1] : Prop :=
  ∃ n : Nat, 0<n ∧ ∀ x : K, x*power x n=x

theorem inverse_reduced (h : PolyInverse K) : Reduced K := by
  obtain ⟨_,_,e⟩ := h
  intro x z
  rw [←e x,z,zm]

theorem power_add (x : K) (n m : Nat) : power x (n+m)=power x n*power x m := by
  induction n with
  | zero => rw [Nat.zero_add,power,om]
  | succ n ih => rw [Nat.succ_add,power,ih,power,asMul]

theorem power_mul (x : K) (n m : Nat) : power x (n*m)=power (power x n) m := by
  induction m with
  | zero => rw [Nat.mul_zero,power,power]
  | succ m ih => rw [Nat.mul_succ,Nat.add_comm,power_add,ih,power]

theorem fixed_power {a u : K} (e : a*u=a) (n : Nat) : a*power u n=a := by
  induction n with
  | zero => rw [power,mo]
  | succ n ih => rw [power,←asMul,e,ih]

theorem power_zero (red : Reduced K) {x d : K} (i : Nat) (h : power x i*d=0) : x*d=0 := by
  induction i with
  | zero => rw [power,om] at h; rw [h,mz]
  | succ i ih =>
    cases i with
    | zero => rwa [power,power,mo] at h
    | succ i =>
      apply ih
      apply red
      calc
        _ = (power x (i+2)*d)*(power x i*d) := by simp only [power]; ac_rfl
        _ = _ := by rw [h,zm]

theorem periodic_inverse (h : Periodic K) : PolyInverse K := by
  obtain ⟨n,p,e⟩ := h
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ n =>
    have pol : ∀ m, Poly (fun x _ : K => power x m) := by
      intro m
      induction m with
      | zero => exact .coeff 1
      | succ m ih => exact .mul .left ih
    exact ⟨_,pol n,fun x => by rw [asMul]; exact e x⟩

inductive Degree : Nat → (K → K) → Prop where
  | const (c : K) : Degree 0 (fun _ => c)
  | cons {n : Nat} (c : K) {g : K → K} : Degree n g → Degree (n+1) (fun x => c+x*g x)

variable {n m : Nat} {g p : K → K}

theorem Degree.bump (h : Degree n g) : Degree (n+1) g := by
  induction h with
  | const c =>
    have e : (fun _ : K => c)=(fun x => c+x*0) := by simp only [mz,az]
    rw [e]
    exact .cons c (.const 0)
  | cons c _ ih => exact .cons c ih

theorem Degree.raise (h : Degree n g) (e : n≤m) : Degree m g := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.bump

theorem Degree.scale (c : K) (h : Degree n g) : Degree n (fun x => c*g x) := by
  induction h with
  | const b => exact .const _
  | @cons n b f _ ih =>
    have e : (fun x => c*(b+x*f x))=(fun x => c*b+x*(c*f x)) := by
      funext x; rw [dist]; ac_rfl
    rw [e]
    exact .cons _ ih

theorem Degree.add (h : Degree n g) (k : Degree n p) :
    Degree n (fun x => g x+p x) := by
  induction h generalizing p with
  | const a => cases k; exact .const _
  | @cons n a f _ ih =>
    cases k with
    | @cons _ b r kr =>
      have e : (fun x => a+x*f x+(b+x*r x))=(fun x => a+b+x*(f x+r x)) := by
        funext x; rw [dist]; ac_rfl
      rw [e]
      exact .cons _ (ih kr)

theorem Degree.mul (h : Degree n g) (k : Degree m p) :
    Degree (n+m) (fun x => g x*p x) := by
  induction h with
  | const a => rw [Nat.zero_add]; exact k.scale a
  | @cons n a f _ ih =>
    have e : (fun x => (a+x*f x)*p x)=(fun x => a*p x+(0+x*(f x*p x))) := by
      funext x; rw [za,rd,asMul]
    rw [e,Nat.succ_add]
    exact ((k.scale a).raise (by omega)).add (.cons 0 ih)

theorem diagonal_degree {q : K → K → K} (h : Poly q) :
    ∃ n, Degree n (fun x => q x x) := by
  induction h with
  | coeff c => exact ⟨0,.const c⟩
  | left | right =>
    have e : (fun x : K => x)=(fun x => 0+x*1) := by simp only [mo,za]
    rw [e]
    exact ⟨1,.cons _ (.const 1)⟩
  | add _ _ i j =>
    obtain ⟨n,h⟩ := i
    obtain ⟨m,k⟩ := j
    exact ⟨n+m,(h.raise (by omega)).add (k.raise (by omega))⟩
  | mul _ _ i j =>
    obtain ⟨_,h⟩ := i
    obtain ⟨_,k⟩ := j
    exact ⟨_,h.mul k⟩

variable {v : K}

/-- At degree n+1 the leading term cancels under a dilation by t. -/
theorem dilate (neg : 1+v=0) (t : K) (h : Degree (n+1) g) :
    Degree n (fun y => g (t*y)+v*power t (n+1)*g y) := by
  induction n generalizing g with
  | zero =>
    cases h with
    | @cons _ a f k =>
      cases k with
      | const b =>
        have e : (fun y => a+(t*y)*b+v*power t 1*(a+y*b)) =
            (fun _ => a+v*t*a) := by
          funext y
          calc
            _ = a+v*t*a+((t*y)*b+v*((t*y)*b)) := by rw [power,power,mo,dist]; ac_rfl
            _ = _ := by rw [inverse_mul neg,az]
        rw [e]
        exact .const _
  | succ n ih =>
    cases h with
    | @cons _ a f k =>
      have e : (fun y => a+(t*y)*f (t*y)+v*power t (n+2)*(a+y*f y)) =
          (fun y => a+v*power t (n+2)*a+y*(t*(f (t*y)+v*power t (n+1)*f y))) := by
        funext y
        rw [power,dist,dist t,dist y]
        ac_rfl
      rw [e]
      exact .cons _ ((ih k).scale t)

def period : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*period n

theorem period_pos (n : Nat) : 0<period n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem diff_fixed (neg : 1+v=0) (red : Reduced K)
    (a u : K) (m : Nat)
    (h : (a+v*u*a)*power u m=a+v*u*a) : a*power u m=a := by
  let w := power u m
  have e : ∀ k, (a+v*power u k*a)*w=a+v*power u k*a := by
    intro k
    induction k with
    | zero => rw [power,mo,inverse_mul neg,zm]
    | succ k ih =>
      have d : a+v*power u (k+1)*a=(a+v*u*a)+(a+v*power u k*a)*u := by
        calc
          _ = a+v*power u (k+1)*a+(a*u+v*(a*u)) := by rw [inverse_mul neg,az]
          _ = _ := by rw [power,rd]; ac_rfl
      rw [d,rd,show (a+v*u*a)*w=a+v*u*a from h,
        asMul _ u w,times u w,←asMul,ih]
  have z : a+v*w*a=0 := by
    apply red
    calc
      _ = (a+v*w*a)*a+v*(((a+v*w*a)*w)*a) := by rw [dist]; ac_rfl
      _ = 0 := by rw [show (a+v*w*a)*w=a+v*w*a from e m,inverse_mul neg]
  calc
    _ = a*w+(a+v*w*a) := by rw [z,az]
    _ = a+(a*w+v*(a*w)) := by ac_rfl
    _ = a := by rw [inverse_mul neg,az]

theorem constant_period (neg : 1+v=0) (red : Reduced K) (t : K) (h : Degree n g)
    (kills : ∀ i, t*g (power t i)=0) : t*g 0*power t (period n)=t*g 0 := by
  induction n generalizing g with
  | zero =>
    cases h with
    | const a =>
      have z : t*a=0 := kills 0
      rw [z,zm]
  | succ n ih =>
    have e := ih (dilate neg t h) (fun i => by
      change t*(g (power t (i+1))+v*power t (n+1)*g (power t i))=0
      rw [dist,kills,za,←asMul,times t,asMul,kills,mz])
    rw [mz,dist,show t*(v*power t (n+1)*g 0)=v*power t (n+1)*(t*g 0) by ac_rfl] at e
    rw [period,power_mul]
    apply diff_fixed neg red
    rw [←power_mul,Nat.mul_comm,power_mul]
    exact fixed_power e _

theorem inverse_periodic (ring : RingRig K) (h : PolyInverse K) : Periodic K := by
  have red := inverse_reduced h
  obtain ⟨q,hq,eq⟩ := h
  obtain ⟨v,neg⟩ := ring 1
  have pol : Poly (fun x y => 1+x*(v*q x y)) :=
    .add (.coeff 1) (.mul .left (.mul (.coeff v) hq))
  obtain ⟨n,hn⟩ := diagonal_degree pol
  refine ⟨period n,period_pos n,fun t => ?_⟩
  have e := constant_period neg red t hn (fun i => by
    apply power_zero red i
    let x := power t i
    change x*(1+x*(v*q x x))=0
    calc
      _ = x+v*(x*x*q x x) := by rw [dist,mo]; ac_rfl
      _ = 0 := by rw [eq,inverse_mul neg])
  rwa [zm,az,mo] at e

theorem periodic_iff (ring : RingRig K) : PolyInverse K ↔ Periodic K :=
  ⟨inverse_periodic ring,periodic_inverse⟩

theorem arity_periodic_iff :
    Has positiveArity K ↔ ∃ s : Parts K, Periodic (Slice s.right) := by
  rw [positiveArity_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,inverse_periodic s.ring h⟩,
    fun ⟨s,h⟩ => ⟨s,periodic_inverse h⟩⟩

/-- In a reduced ring, a repeated pair of powers already gives a period starting at x. -/
theorem repeat_power (neg : 1+v=0) (red : Reduced K) {x : K} {i j : Nat}
    (e : power x i=power x (i+j)) : x*power x j=x := by
  have z : power x i*(1+v*power x j)=0 := by
    calc
      _ = power x i+v*(power x i*power x j) := by rw [dist,mo]; ac_rfl
      _ = 0 := by rw [←power_add,←e,inverse_mul neg]
  have h := power_zero (x:=x) red i z
  rw [dist,mo] at h
  calc
    _ = x*power x j+(x+x*(v*power x j)) := by rw [h,az]
    _ = x+(x*power x j+v*(x*power x j)) := by ac_rfl
    _ = x := by rw [inverse_mul neg,az]

theorem finite_periodic (ring : RingRig K) (xs : List K) (finite : ∀ x, x ∈ xs) :
    Periodic K ↔ Reduced K := by
  refine ⟨fun h => inverse_reduced (periodic_inverse h),fun red => ?_⟩
  obtain ⟨v,neg⟩ := ring 1
  have combine (ys : List K) : ∃ n, 0<n ∧ ∀ x ∈ ys, x*power x n=x := by
    induction ys with
    | nil => exact ⟨1,by decide,fun _ e => False.elim (List.not_mem_nil _ e)⟩
    | cons x ys ih =>
      obtain ⟨n,p,h⟩ := ih
      obtain ⟨i,k,e⟩ := Foundations.Symmetry.Positive.collision xs (power x) (fun _ => finite _)
      refine ⟨(k+1)*n,Nat.mul_pos (Nat.zero_lt_succ _) p,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [power_mul]
        exact fixed_power (repeat_power neg red e) n
      · rw [Nat.mul_comm,power_mul]
        exact fixed_power (h y tail) _
  obtain ⟨n,p,h⟩ := combine xs
  exact ⟨n,p,fun x => h x (finite x)⟩

theorem slice_reduced (a : Component K) (red : Reduced K) : Reduced (Slice a) := by
  intro x h
  apply Slice.ext
  exact red x.val (congrArg Slice.val h)

theorem parts_reduced (s : Parts K) (red : Reduced (Slice s.right)) : Reduced K := by
  intro x h
  have e : s.e*x=0 := by rw [←s.square x,asMul,h,mz]
  have u : s.u*x=0 := by
    have z : s.right.send x*s.right.send x=0 := by
      rw [←s.right.send_mul,h,s.right.send_zero]
    exact congrArg Slice.val (red _ z)
  rw [←s.recover x,e,u,az]

theorem finite_arity_iff (xs : List K) (finite : ∀ x, x ∈ xs) :
    Has positiveArity K ↔ ProductForm K ∧ Reduced K := by
  rw [arity_periodic_iff,←parts_iff_product]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨⟨s⟩,parts_reduced s (inverse_reduced (periodic_inverse h))⟩
  · rintro ⟨⟨s⟩,red⟩
    have full : ∀ x, x ∈ xs.map s.right.send :=
      fun x => List.mem_map.mpr ⟨x.val,finite _,s.right.send_under x⟩
    exact ⟨s,(finite_periodic s.ring _ full).mpr (slice_reduced s.right red)⟩

theorem ring_finite_iff (ring : RingRig K) (xs : List K) (finite : ∀ x, x ∈ xs) :
    Has positiveArity K ↔ Reduced K := by
  rw [ring_iff ring,periodic_iff ring,finite_periodic ring xs finite]

theorem no_square_zero (h : Has positiveArity K) : Reduced K := by
  obtain ⟨s,v⟩ := positiveArity_iff.mp h
  exact parts_reduced s (inverse_reduced v)

theorem one_disjoint_shape (i : Emb Z X) (j : Emb Z Y) (hx : Nonempty X.val)
    (hy : Nonempty Y.val) (hz : ¬ Nonempty Z.val) :
    (∃ op : Operator K, Laws op ∧ PolynomialOp op ∧ AtShape op i j) ↔ Has positiveArity K := by
  constructor
  · rintro ⟨op,law,pol,n⟩
    obtain ⟨s⟩ := necessary law pol
    exact positiveArity_iff.mpr ⟨s,necessary_inverse hx hz s.ring (s.right.laws law)
      (s.right.polynomial pol) (induced_natural s.right n)⟩
  · rintro ⟨op,law,pol,n⟩
    exact ⟨op,law,pol,n i j ⟨hx,hy⟩⟩

theorem zero_column_iff (i : Emb Z X) (j : Emb Z Y) (hx : Nonempty X.val)
    (hy : ¬ Nonempty Y.val) (law : Laws op) (pol : PolynomialOp op) :
    AtShape op i j ↔ Natural op := by
  constructor
  · intro nat
    have lat := pol.lattice law (necessary_positive hx hy law.p4 nat)
    rw [pol.standard_eq law lat]
    intro D E f _ _ _ a b l r l' r' h k
    exact standard_natural f a b l r l' r' h k
  · intro nat D E f l r l' r' h k
    exact nat f i j l r l' r' h k

theorem shared_local :
    (∃ op : Operator K, Fits shared op ∧ On shared op) ↔ ProductForm K := by
  rw [restricted_iff (P:=shared) ⟨two,one,one,first,.ident one,⟨()⟩⟩,shared_iff]

theorem arity_local :
    (∃ op : Operator K, Fits positiveArity op ∧ On positiveArity op) ↔
      ∃ s : Parts K, Periodic (Slice s.right) := by
  rw [restricted_iff (P:=positiveArity) ⟨one,one,blank,emptyKey,emptyKey,⟨()⟩,⟨()⟩⟩,
    arity_periodic_iff]

/-- A four-element ring in which the two restricted signatures differ. -/
structure Dual where
  scalar : Bit
  tangent : Bit
  deriving DecidableEq

instance : OfNat Dual 0 := ⟨⟨0,0⟩⟩
instance : OfNat Dual 1 := ⟨⟨1,0⟩⟩
instance : Add Dual := ⟨fun x y => ⟨x.scalar+y.scalar,x.tangent+y.tangent⟩⟩
instance : Mul Dual := ⟨fun x y =>
  ⟨x.scalar*y.scalar,x.scalar*y.tangent+x.tangent*y.scalar⟩⟩

theorem Dual.ext {x y : Dual} (a : x.scalar=y.scalar) (b : x.tangent=y.tangent) : x=y := by
  cases x; cases y; cases a; cases b; rfl

instance : Rig Dual where
  plus x y := Dual.ext (plus x.scalar y.scalar) (plus x.tangent y.tangent)
  times x y := by
    refine Dual.ext (times x.scalar y.scalar) ?_
    change x.scalar*y.tangent+x.tangent*y.scalar=y.scalar*x.tangent+y.tangent*x.scalar
    ac_rfl
  asAdd x y z := Dual.ext (asAdd x.scalar y.scalar z.scalar) (asAdd x.tangent y.tangent z.tangent)
  asMul x y z := by
    refine Dual.ext (asMul x.scalar y.scalar z.scalar) ?_
    change x.scalar*y.scalar*z.tangent+(x.scalar*y.tangent+x.tangent*y.scalar)*z.scalar =
      x.scalar*(y.scalar*z.tangent+y.tangent*z.scalar)+x.tangent*(y.scalar*z.scalar)
    rw [rd,dist]
    ac_rfl
  az x := Dual.ext (az x.scalar) (az x.tangent)
  mo x := by
    refine Dual.ext (mo x.scalar) ?_
    change x.scalar*0+x.tangent*1=x.tangent
    rw [mz,mo,za]
  mz x := by
    refine Dual.ext (mz x.scalar) ?_
    change x.scalar*0+x.tangent*0=0
    rw [mz,mz,az]
  dist x y z := by
    refine Dual.ext (dist x.scalar y.scalar z.scalar) ?_
    change x.scalar*(y.tangent+z.tangent)+x.tangent*(y.scalar+z.scalar) =
      x.scalar*y.tangent+x.tangent*y.scalar+(x.scalar*z.tangent+x.tangent*z.scalar)
    rw [dist,dist]
    ac_rfl

theorem dual_separation : Separated shared Dual ∧ ¬ Has positiveArity Dual := by
  have ring : RingRig Dual := by
    rintro ⟨a,b⟩
    exact ⟨⟨a,b⟩,by cases a <;> cases b <;> decide⟩
  refine ⟨shared_counterexample ring (by decide),fun h => ?_⟩
  exact (by decide : (⟨0,1⟩:Dual)≠0) (no_square_zero h _ (by decide))

/-- A stronger test uses separate injections for separate columns.
    Shared columns must still have the same injection on both sides. -/
abbrev Columns (D E : Domain) (X : Scope) := X.val → Injection D E

def push (f : Columns D E X) (x : Row D X) : Row E X := fun a => (f a).map (x a)

theorem push_cancel (f : Columns D E X) {x y : Row D X} (e : push f x=push f y) : x=y :=
  funext (fun a => (f a).inj (congrFun e a))

structure Transport (f : Columns D E X) (l : Table D X K) (l' : Table E X K) : Prop where
  same : ∀ x, l' (push f x)=l x
  zero : ∀ y, (∀ x, push f x≠y) → l' y=0

def ByColumn (op : Operator K) (i : Emb Z X) (j : Emb Z Y) : Prop :=
  ∀ {D E : Domain} (f : Columns D E X) (g : Columns D E Y),
    (∀ z, f (i.use z)=g (j.use z)) →
    ∀ {l : Table D X K} {r : Table D Y K} {l' : Table E X K} {r' : Table E Y K},
      Transport f l l' → Transport g r r' →
      Transport f (op.run i j l r) (op.run i j l' r')

def Covered (i : Emb Z X) : Prop := ∀ a, ∃ z, i.use z=a

theorem private_positive {i : Emb Z X} {j : Emb Z Y} (sat : Saturates op)
    (test : ByColumn op i j) (a : X.val) (priv : ∀ z, i.use z≠a) : Positive K := by
  intro x y h
  let f : Bool → Columns pointDomain binaryDomain X :=
    fun b t => sendBit (if t=a then b else true)
  let g : Columns pointDomain binaryDomain Y := fun _ => sendBit true
  have out (b : Bool) : Transport (f b)
      (op.run i j (fun _ => 0) (fun _ => x))
      (op.run i j (fun _ => 0) (atom Y true x)) := by
    apply test (f b) g (fun z => by simp only [f,g,if_neg (priv z)])
    · exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    · have e := atom_ext (X:=Y) true x
      exact ⟨e.agrees,e.zero⟩
  have off : ∀ u, push (f false) u≠push (f true) (pt X) := by
    intro u e
    have q := congrFun e a
    simp only [push,f,if_true,sendBit] at q
  have val := congrFun (sat (D:=pointDomain) i j (fun _ => 0) (fun _ => x)
    (fun _ => by rw [proj_pt,proj_pt];exact ⟨y,h⟩)) (pt Z)
  rw [proj_pt,proj_pt] at val
  exact val.symm.trans (((out true).same (pt X)).symm.trans ((out false).zero _ off))

theorem push_mass {f : Columns D E X} {l : Table D X K} {l' : Table E X K}
    (h : Transport f l l') : total l' (rows E X)=total l (rows D X) := by
  have e : l'=fun y => total (fun x => if push f x=y then l x else 0) (rows D X) := by
    funext y
    by_cases p : ∃ x, push f x=y
    · obtain ⟨x,rfl⟩ := p
      have same : ∀ u : Row D X, push f u=push f x ↔ u=x :=
        fun u => ⟨push_cancel f,congrArg (push f)⟩
      simp only [same,h.same,row_single]
    · have n : ∀ x, push f x≠y := fun x q => p ⟨x,q⟩
      rw [h.zero y n]
      exact (total_zero _ _ (fun x _ => if_neg (n x))).symm
  rw [e,total_swap]
  apply congrArg (fun v => total v (rows D X))
  funext x
  simpa only [show ∀ y, push f x=y ↔ y=push f x from fun _ => eq_comm] using
    row_single (push f x) (fun _ => l x)

theorem push_proj (i : Emb Z X) (j : Emb Z Y) {f : Columns D E X} {g : Columns D E Y}
    (eq : ∀ z, f (i.use z)=g (j.use z)) {r : Table D Y K} {r' : Table E Y K}
    (h : Transport g r r') : Transport (fun z => f (i.use z)) (proj j r) (proj j r') := by
  have e : ∀ y, cut j (push g y)=push (fun z => f (i.use z)) (cut j y) := by
    intro y; funext z; simp only [cut,push,eq]
  constructor
  · intro z
    apply push_mass (f:=g)
    constructor
    · intro y
      have same : cut j (push g y)=push (fun z => f (i.use z)) z ↔ cut j y=z := by
        rw [e]
        exact ⟨push_cancel _,congrArg _⟩
      simp only [same,h.same]
    · intro y n
      simp only [h.zero y n,ite_self]
  · intro z n
    apply total_zero
    intro y _
    by_cases hz : cut j y=z
    · rw [if_pos hz]
      apply h.zero
      intro u ueq
      exact n (cut j u) ((e u).symm.trans ((congrArg (cut j) ueq).trans hz))
    · exact if_neg hz

theorem standard_columns (i : Emb Z X) (j : Emb Z Y) :
    ByColumn (standard (K:=K)) i j := by
  intro D E f g eq l r l' r' h k
  constructor
  · intro x
    have e : proj j r' (cut i (push f x))=proj j r (cut i x) := (push_proj i j eq k).same _
    simp only [standard,h.same,e]
  · intro x n
    change l' x*_=0
    rw [h.zero x n,zm]

theorem covered_cancel {i : Emb Z X} (cover : Covered i) {x y : Row D X}
    (e : cut i x=cut i y) : x=y := by
  funext a
  obtain ⟨z,rfl⟩ := cover a
  exact congrFun e z

theorem covered_proj {i : Emb Z X} (cover : Covered i) (l : Table D X K) (x : Row D X) :
    proj i l (cut i x)=l x := by
  have e : ∀ y, cut i y=cut i x ↔ y=x := fun _ => ⟨covered_cancel cover,congrArg _⟩
  simp only [proj,e,row_single]

theorem covered_columns (law : Laws op) (pol : PolynomialOp op) (i : Emb Z X)
    (j : Emb Z Y) (cover : Covered i) : ByColumn op i j := by
  obtain ⟨s⟩ := necessary law pol
  have val {D : Domain} (l : Table D X K) (r : Table D Y K) (x : Row D X) :
      op.run i j l r x=s.e*l x*proj j r (cut i x)+s.u*proj j r (cut i x) := by
    have h := congrFun (s.forced_total law pol i j l r) (cut i x)
    rwa [covered_proj cover,covered_proj cover] at h
  intro D E f g eq l r l' r' h k
  have m := push_proj i j eq k
  constructor
  · intro x
    have e : proj j r' (cut i (push f x))=proj j r (cut i x) := m.same _
    rw [val,val,h.same,e]
  · intro y n
    have off : ∀ z, push (fun a => f (i.use a)) z≠cut i y := by
      intro z e
      apply n (extend i z)
      apply covered_cancel cover
      change push (fun a => f (i.use a)) (cut i (extend i z))=cut i y
      rw [cut_extend,e]
    rw [val,m.zero (cut i y) off,mz,mz,az]

theorem by_column_iff (law : Laws op) (pol : PolynomialOp op) (i : Emb Z X) (j : Emb Z Y) :
    ByColumn op i j ↔ Covered i ∨ Natural op := by
  constructor
  · intro test
    by_cases cover : Covered i
    · exact .inl cover
    right
    have pos : Positive K := by
      apply byContradiction
      intro np
      apply cover
      intro a
      exact byContradiction (fun n =>
        np (private_positive law.p4 test a (fun z e => n ⟨z,e⟩)))
    rw [pol.standard_eq law (pol.lattice law pos)]
    intro D E f _ _ _ a b l r l' r' h k
    exact standard_natural f a b l r l' r' h k
  · rintro (cover | full)
    · exact covered_columns law pol i j cover
    · rw [(collapse.mp ⟨law,pol,full⟩).2]
      exact standard_columns i j

def Independent (P : Profile) (op : Operator K) : Prop :=
  ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y), P i j → ByColumn op i j

theorem independent_iff {P : Profile} (live : Live P) :
    (∃ op : Operator K, Fits P op ∧ Independent P op) ↔
      LatticeRig K ∨ (ProductForm K ∧
        ∀ {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y), P i j → Covered i) := by
  constructor
  · rintro ⟨op,h,n⟩
    obtain ⟨t,law,pol,e⟩ := completion live h
    by_cases lat : LatticeRig K
    · exact .inl lat
    refine .inr ⟨parts_iff_product.mp (necessary law pol),?_⟩
    intro X Y Z i j ok
    have col : ByColumn t i j := by
      intro D E f g eq l r l' r' u v
      rw [e i j ok,e i j ok]
      exact n i j ok f g eq u v
    rcases (by_column_iff law pol i j).mp col with cov | full
    · exact cov
    · exact False.elim (lat (collapse.mp ⟨law,pol,full⟩).1)
  · rintro (lat | ⟨form,cov⟩)
    · obtain ⟨law,pol,_⟩ := collapse.mpr ⟨lat,rfl⟩
      refine ⟨standard,?_,?_⟩
      · intro X Y Z i j _
        exact ⟨law.p1 i j,law.p2 i j,law.p3 i j,law.p4 i j,pol i j⟩
      · intro X Y Z i j _
        exact standard_columns i j
    · obtain ⟨s⟩ := parts_iff_product.mpr form
      refine ⟨s.build,?_,?_⟩
      · intro X Y Z i j _
        exact ⟨s.p1 i j,s.p2 i j,s.p3 i j,s.p4 i j,s.polynomial i j⟩
      · intro X Y Z i j ok
        exact covered_columns s.laws s.polynomial i j (cov i j ok)

end
end Foundations.Keyed

