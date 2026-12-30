import Guarded
import Symmetry

/-! Pointwise polynomial semijoin functions without additive positivity. -/
set_option autoImplicit false
namespace Foundations.Split
open Foundations.Guarded Foundations.Polynomial Foundations.Polynomial.Rig
open Classical
noncomputable section
variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
variable {I : Type} {D : Domain} {X Y Z : Scope} {op : Operator K}

local instance : Std.Associative (α:=K) (· + ·) := ⟨asAdd⟩
local instance : Std.Commutative (α:=K) (· + ·) := ⟨plus⟩
local instance : Std.Associative (α:=K) (· * ·) := ⟨asMul⟩
local instance : Std.Commutative (α:=K) (· * ·) := ⟨times⟩

/-- e is the unit of the lattice factor, u the unit of the ring factor.
    v is a fixed coefficient representing the additive inverse of u. -/
structure Parts (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] where
  e : K
  u : K
  v : K
  split : e+u=1
  inverse : u+v=0
  top : ∀ x, e*x+e=e
  square : ∀ x, e*x*x=e*x

theorem kill {e a b : K} (idem : e+e=e) (neg : a+b=0) : e*a=0 := by
  have h : e*a+e*b=0 := by rw [←dist,neg,mz]
  calc
    _ = e*a+(e*a+e*b) := by rw [h,az]
    _ = 0 := by rw [←asAdd,←rd,idem,h]

theorem lower {e : K} (top : ∀ x, e*x+e=e) (x y : K) :
    e*x*y+e*x=e*x := by
  calc
    _ = (e*y+e)*x := by rw [rd]; ac_rfl
    _ = _ := by rw [top]

/-- The coefficient of the left variable in p(a,1) supplies an additively
    idempotent complementary component. The additive preorder need not be
    antisymmetric. -/
theorem force_top {p : K → K → K} (hp : Poly p)
    (fixed : ∀ a b, Below b a → p a b=b) {v : K} (neg : p 0 1+v=0) :
    ∀ x : K, (1+v)*x+(1+v)=1+v := by
  let e : K := 1+v
  obtain ⟨f,hf,hs⟩ := splitLeft hp
  have val : ∀ a : K, Below 1 a → a*f a 1=e := by
    intro a ha
    have h := fixed a 1 ha
    rw [hs] at h
    calc
      _ = p 0 1+v+a*f a 1 := by rw [neg,za]
      _ = p 0 1+a*f a 1+v := by ac_rfl
      _ = e := by rw [h]
  have f1 : f 1 1=e := (om _).symm.trans (val 1 ⟨0,az _⟩)
  have sub : ∀ x : K, Below (e+x*e) e := by
    intro x
    obtain ⟨t,ht⟩ := upward hf 1 1 x
    rw [f1] at ht
    have s := val (1+x) ⟨x,rfl⟩
    rw [←ht,dist,rd,om] at s
    exact ⟨_,s⟩
  obtain ⟨d,hd⟩ := sub 1
  rw [om] at hd
  let k := e+d
  have ek : e+k=e := (asAdd _ _ _).symm.trans hd
  have kk : k+k=k := by
    calc
      _ = (e+k)+d := by change (e+d)+k = _; ac_rfl
      _ = k := by rw [ek]
  have one : Below 1 k := by
    refine ⟨v+d,?_⟩
    rw [←asAdd]
  have ev := val k one
  have ee : e+e=e := by rw [←ev,←rd,kk]
  intro x
  obtain ⟨c,hc⟩ := sub x
  change e*x + e = e
  calc
    _ = e*x+(e+x*e+c) := by rw [hc]
    _ = (e+e)*x+e+c := by rw [rd e e x]; ac_rfl
    _ = e := by rw [ee,times e x,plus (x*e) e,hc]

/-- On a diagonal the additively invertible constant part disappears after
    multiplication by e. This forces multiplicative idempotence on eK. -/
theorem force_square {p : K → K → K} (hp : Poly p)
    (fixed : ∀ a b, Below b a → p a b=b) (zero : ∀ b, Below (p 0 b) 0)
    {e : K} (top : ∀ x, e*x+e=e) : ∀ x, e*x*x=e*x := by
  have ee := top 1
  rw [mo] at ee
  have z : ∀ a, p a 0=0 := fun a => fixed a 0 ⟨a,za a⟩
  obtain ⟨f,hf,s⟩ := splitLeft hp
  obtain ⟨q,_,t⟩ := splitLeft (flipPoly hf)
  intro x
  have fz := s x 0
  rw [z,z,za] at fz
  obtain ⟨c,hc⟩ := zero x
  have qx : e*x*x*q x x=e*x := by
    have d := fixed x x ⟨0,az _⟩
    rw [s,show f x x=f x 0+x*q x x from t x x,dist,←fz,za] at d
    have h := congrArg (fun a => e*a) d
    change e*(p 0 x+x*(x*q x x))=e*x at h
    rwa [dist,kill ee hc,za,←asMul,←asMul] at h
  have a := lower top x x
  have b : e*x*x*q x x+e*x*x=e*x*x := by
    rw [asMul e x x]
    exact lower top _ _
  rw [qx,plus] at b
  exact b.symm.trans a

theorem necessary (law : Laws op) (poly : PolynomialOp op) : Nonempty (Parts K) := by
  obtain ⟨v,hv⟩ := law.scalar_below 0 1
  have ht := force_top poly.scalar_poly law.scalar_fixed hv
  refine ⟨⟨1+v,scalar op 0 1,v,?_,hv,ht,?_⟩⟩
  · rw [asAdd,plus v,hv,az]
  · exact force_square poly.scalar_poly law.scalar_fixed (law.scalar_below 0) ht

variable (s : Parts K)

theorem Parts.plus_e : s.e+s.e=s.e := by
  have h := s.top 1
  rwa [mo] at h

theorem Parts.eu : s.e*s.u=0 := kill s.plus_e s.inverse
theorem Parts.ev : s.e*s.v=0 := kill s.plus_e ((plus _ _).trans s.inverse)

theorem Parts.recover (x : K) : s.e*x+s.u*x=x := by rw [←rd,s.split,om]

theorem Parts.ee : s.e*s.e=s.e := by
  have h := s.recover s.e
  rwa [times s.u,s.eu,az] at h

theorem Parts.uu : s.u*s.u=s.u := by
  have h := s.recover s.u
  rwa [s.eu,za] at h

theorem Parts.uv : s.u*s.v=s.v := by
  have h := s.recover s.v
  rwa [s.ev,za] at h

theorem Parts.neg (x : K) : s.u*x+s.v*x=0 := by rw [←rd,s.inverse,zm]

theorem Parts.lift_below {x y : K} (h : Below x y) : s.e*x*y=s.e*x := by
  obtain ⟨c,rfl⟩ := h
  rw [dist,s.square,plus]
  exact lower s.top _ _

theorem Parts.lower (a b : K) : Below (s.e*a*b) (s.e*a) :=
  ⟨s.e*a,Foundations.Split.lower s.top a b⟩

/-- Multiplication by an idempotent c projects onto cK. Its internal
    multiplicative unit is c, which can be different from 1 in K. -/
structure Component (K : Type) [Mul K] where
  c : K
  square : c*c=c

structure Slice (a : Component K) where
  val : K
  stable : a.c*val=val

variable {a : Component K}

theorem Slice.ext {x y : Slice a} (h : x.val=y.val) : x=y := by
  cases x; cases y; cases h; rfl

instance : OfNat (Slice a) 0 := ⟨⟨0,mz _⟩⟩
instance : OfNat (Slice a) 1 := ⟨⟨a.c,a.square⟩⟩
instance : Add (Slice a) := ⟨fun x y => ⟨x.val+y.val,by rw [dist,x.stable,y.stable]⟩⟩
instance : Mul (Slice a) := ⟨fun x y => ⟨x.val*y.val,by rw [←asMul,x.stable]⟩⟩
instance : Rig (Slice a) where
  plus x y := Slice.ext (plus x.val y.val)
  times x y := Slice.ext (times x.val y.val)
  asAdd x y z := Slice.ext (asAdd x.val y.val z.val)
  asMul x y z := Slice.ext (asMul x.val y.val z.val)
  az x := Slice.ext (az x.val)
  mo x := Slice.ext ((times x.val a.c).trans x.stable)
  mz x := Slice.ext (mz x.val)
  dist x y z := Slice.ext (dist x.val y.val z.val)

def Component.send (a : Component K) (x : K) : Slice a :=
  ⟨a.c*x, by rw [←asMul,a.square]⟩

theorem Component.send_add (a : Component K) (x y : K) :
    a.send (x+y)=a.send x+a.send y := Slice.ext (dist _ x y)

theorem Component.send_mul (a : Component K) (x y : K) :
    a.send (x*y)=a.send x*a.send y := by
  apply Slice.ext
  change a.c*(x*y)=a.c*x*(a.c*y)
  calc
    _ = a.c*a.c*(x*y) := by rw [a.square]
    _ = _ := by ac_rfl

theorem Component.send_zero (a : Component K) : a.send 0=0 := Slice.ext (mz _)
theorem Component.send_one (a : Component K) : a.send 1=1 := Slice.ext (mo _)

def Parts.left : Component K := ⟨s.e,s.ee⟩
def Parts.right : Component K := ⟨s.u,s.uu⟩

def RingRig (K : Type) [Add K] [OfNat K 0] : Prop := ∀ x : K, ∃ y, x+y=0

theorem Parts.lattice : LatticeRig (Slice s.left) := by
  constructor
  · intro x
    apply Slice.ext
    change x.val+s.e=s.e
    exact (congrArg (· + s.e) x.stable.symm).trans (s.top _)
  · intro x
    apply Slice.ext
    change x.val*x.val=x.val
    exact (congrArg (· * x.val) x.stable.symm).trans ((s.square _).trans x.stable)

theorem Parts.ring : RingRig (Slice s.right) := by
  intro x
  refine ⟨⟨s.v*x.val,show s.u*(s.v*x.val)=_ by rw [←asMul,s.uv]⟩,?_⟩
  apply Slice.ext
  change x.val+s.v*x.val=0
  exact (congrArg (· + s.v*x.val) x.stable.symm).trans (s.neg _)

def Parts.pack (x : K) : Slice s.left × Slice s.right := (s.left.send x,s.right.send x)
def Parts.unpack (x : Slice s.left × Slice s.right) : K := x.1.val+x.2.val

theorem Parts.unpack_pack (x : K) : s.unpack (s.pack x)=x := s.recover x

theorem Parts.pack_unpack (x : Slice s.left × Slice s.right) : s.pack (s.unpack x)=x := by
  have e : s.e*x.1.val=x.1.val := x.1.stable
  have u : s.u*x.2.val=x.2.val := x.2.stable
  have ev : s.e*x.2.val=0 := by
    calc
      _ = s.e*(s.u*x.2.val) := by rw [u]
      _ = 0 := by rw [←asMul,s.eu,zm]
  have uv : s.u*x.1.val=0 := by
    calc
      _ = s.u*(s.e*x.1.val) := by rw [e]
      _ = 0 := by rw [←asMul,times s.u,s.eu,zm]
  apply Prod.ext
  · apply Slice.ext
    change s.e*(x.1.val+x.2.val)=x.1.val
    rw [dist,e,ev,az]
  · apply Slice.ext
    change s.u*(x.1.val+x.2.val)=x.2.val
    rw [dist,u,uv,za]

/-- An isomorphism to a direct product. Maps and both inverse laws are
    explicit so that no external algebra hierarchy is required. -/
structure ProductMap (K A B : Type)
    [Add K] [Mul K] [OfNat K 0] [OfNat K 1]
    [Add A] [Mul A] [OfNat A 0] [OfNat A 1]
    [Add B] [Mul B] [OfNat B 0] [OfNat B 1] where
  pack : K → A × B
  unpack : A × B → K
  left : ∀ x, unpack (pack x) = x
  right : ∀ p, pack (unpack p) = p
  zero : pack 0=(0,0)
  one : pack 1=(1,1)
  add : ∀ x y, pack (x+y)=((pack x).1+(pack y).1,(pack x).2+(pack y).2)
  mul : ∀ x y, pack (x*y)=((pack x).1*(pack y).1,(pack x).2*(pack y).2)

def Parts.iso : ProductMap K (Slice s.left) (Slice s.right) where
  pack := s.pack
  unpack := s.unpack
  left := s.unpack_pack
  right := s.pack_unpack
  zero := Prod.ext s.left.send_zero s.right.send_zero
  one := Prod.ext s.left.send_one s.right.send_one
  add x y := Prod.ext (s.left.send_add x y) (s.right.send_add x y)
  mul x y := Prod.ext (s.left.send_mul x y) (s.right.send_mul x y)

variable {A B : Type} [Add A] [Mul A] [OfNat A 0] [OfNat A 1] [Rig A]
    [Add B] [Mul B] [OfNat B 0] [OfNat B 1] [Rig B]

theorem ProductMap.injective (f : ProductMap K A B) {x y} (h : f.pack x=f.pack y) : x=y :=
  (f.left x).symm.trans ((congrArg f.unpack h).trans (f.left y))

theorem ProductMap.parts (f : ProductMap K A B) (lat : LatticeRig A) (ring : RingRig B) :
    Nonempty (Parts K) := by
  obtain ⟨n,hn⟩ := ring 1
  refine ⟨⟨f.unpack (1,0),f.unpack (0,1),f.unpack (0,n),?_,?_,?_,?_⟩⟩
  · apply f.injective
    simp only [f.add,f.one,f.right,az,za]
  · apply f.injective
    simp only [f.add,f.zero,f.right,az,hn]
  · intro x
    apply f.injective
    simp only [f.add,f.mul,f.right,om,zm,lat.1,az]
  · intro x
    apply f.injective
    simp only [f.mul,f.right,om,zm,lat.2]

/-- Bundle the factor types to quantify over commutative semirings. -/
structure Factor where
  val : Type
  add : Add val
  mul : Mul val
  zero : OfNat val 0
  one : OfNat val 1
  rig : @Rig val add mul zero one

instance (F : Factor) : Add F.val := F.add
instance (F : Factor) : Mul F.val := F.mul
instance (F : Factor) : OfNat F.val 0 := F.zero
instance (F : Factor) : OfNat F.val 1 := F.one
instance (F : Factor) : Rig F.val := F.rig

def Component.factor (a : Component K) : Factor :=
  ⟨Slice a,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

def ProductForm (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] : Prop :=
  ∃ A B : Factor, LatticeRig A.val ∧ RingRig B.val ∧ Nonempty (ProductMap K A.val B.val)

theorem parts_iff_product : Nonempty (Parts K) ↔ ProductForm K := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.left.factor,t.right.factor,t.lattice,t.ring,⟨t.iso⟩⟩
  · rintro ⟨_,_,lat,ring,⟨f⟩⟩
    exact f.parts lat ring

-- Place a correction at one left assignment in each fibre. The choice
-- depends on the data domain and column map, never on annotation support.
def extend (i : Emb Z X) (z : Row D Z) : Row D X :=
  fun x => if h : ∃ t, i.use t=x then z (choose h) else D.point

theorem cut_extend (i : Emb Z X) (z : Row D Z) : cut i (extend i z)=z := by
  funext t
  have h : ∃ v, i.use v=i.use t := ⟨t,rfl⟩
  dsimp only [cut,extend]
  rw [dif_pos h,i.inj (choose_spec h)]

def deposit (i : Emb Z X) (f : Table D Z K) : Table D X K :=
  fun x => if x=extend i (cut i x) then f (cut i x) else 0

theorem proj_deposit (i : Emb Z X) (f : Table D Z K) : proj i (deposit i f)=f := by
  funext z
  have h := row_single (extend i z) (fun x => f (cut i x))
  rw [cut_extend] at h
  rw [←h]
  apply congrArg (fun u => total u (rows D X))
  funext x
  dsimp only [deposit]
  by_cases e : cut i x=z
  · rw [if_pos e,e]
  · have ne : x≠extend i z := by
      intro c
      exact e ((congrArg (cut i) c).trans (cut_extend i z))
    rw [if_neg e,if_neg ne]

theorem proj_scale (i : Emb Z X) (f : Table D X K) (c : K) :
    proj i (fun x => c*f x)=fun z => c*proj i f z := by
  funext z
  rw [proj_fibre,proj_fibre,total_mul]

def Parts.balance (l r : Table D Z K) : Table D Z K := fun z => s.u*r z+s.v*l z

def Parts.build : Operator K where
  run i j l r x :=
    (s.e*l x*proj j r (cut i x) + s.u*l x) +
      deposit i (s.balance (proj i l) (proj j r)) x

theorem Parts.project_build (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    proj i (s.build.run i j l r) =
      fun z => s.e*proj i l z*proj j r z + s.u*proj j r z := by
  dsimp only [build]
  rw [proj_add,proj_add,proj_pull,proj_scale,proj_scale,proj_deposit]
  funext z
  dsimp only [balance]
  calc
    _ = s.e*proj i l z*proj j r z + s.u*proj j r z +
        (s.u*proj i l z+s.v*proj i l z) := by ac_rfl
    _ = _ := by rw [s.neg,az]

theorem Parts.balance_neg (l r : Table D Z K) (z : Row D Z) :
    s.balance l r z+s.balance r l z=0 := by
  calc
    _ = (s.u*l z+s.v*l z)+(s.u*r z+s.v*r z) := by dsimp only [balance]; ac_rfl
    _ = 0 := by rw [s.neg,s.neg,az]

theorem Parts.p1 (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (h : Consistent i j l r) : s.build.run i j l r=l := by
  funext x
  dsimp only [build,deposit,balance]
  rw [←h.inner,s.neg,ite_self,az,s.lift_below (row_below i l x),s.recover]

theorem Parts.p2 (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (x : Row D X) : Below (s.build.run i j l r x) (l x) := by
  let c := deposit i (s.balance (proj i l) (proj j r))
  let d := deposit i (s.balance (proj j r) (proj i l))
  have cd : c x+d x=0 := by
    dsimp only [c,d,deposit]
    by_cases e : x=extend i (cut i x)
    · rw [if_pos e,if_pos e,s.balance_neg]
    · rw [if_neg e,if_neg e,az]
  refine ⟨s.e*l x+d x,?_⟩
  change s.e*l x*proj j r (cut i x)+s.u*l x+c x+(s.e*l x+d x)=l x
  calc
    _ = (s.e*l x*proj j r (cut i x)+s.e*l x)+s.u*l x+(c x+d x) := by ac_rfl
    _ = _ := by rw [cd,az,Foundations.Split.lower s.top,s.recover]

theorem Parts.p3 (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (z : Row D Z) : Below (proj i (s.build.run i j l r) z) (proj j r z) := by
  rw [s.project_build]
  refine ⟨s.e*proj j r z,?_⟩
  change s.e*proj i l z*proj j r z+s.u*proj j r z+s.e*proj j r z=proj j r z
  calc
    _ = (s.e*proj j r z*proj i l z+s.e*proj j r z)+s.u*proj j r z := by ac_rfl
    _ = _ := by rw [Foundations.Split.lower s.top,s.recover]

theorem Parts.p4 (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (h : ∀ z, Below (proj j r z) (proj i l z)) :
    proj i (s.build.run i j l r)=proj j r := by
  rw [s.project_build]
  funext z
  calc
    _ = s.e*proj j r z*proj i l z+s.u*proj j r z := by ac_rfl
    _ = _ := by rw [s.lift_below (h z),s.recover]

theorem Parts.laws : Laws s.build :=
  ⟨s.p1,s.p2,s.p3,s.p4⟩

theorem Parts.polynomial : PolynomialOp s.build := by
  intro D X Y Z i j x
  have left : MPoly (pair X Y) D (fun d : DB (pair X Y) D K => d true x) :=
    MPoly.cell (S:=pair X Y) true x
  have L : MPoly (pair X Y) D
      (fun d : DB (pair X Y) D K => proj i (d true) (cut i x)) :=
    MPoly.project (S:=pair X Y) i (fun d => d true) (fun y => MPoly.cell (S:=pair X Y) true y) _
  have R : MPoly (pair X Y) D
      (fun d : DB (pair X Y) D K => proj j (d false) (cut i x)) :=
    MPoly.project (S:=pair X Y) j (fun d => d false) (fun y => MPoly.cell (S:=pair X Y) false y) _
  dsimp only [build,deposit,balance]
  refine .add (.add (.mul (.mul (.coeff s.e) left) R) (.mul (.coeff s.u) left)) ?_
  by_cases h : x=extend i (cut i x)
  · simp only [if_pos h]
    exact .add (.mul (.coeff s.u) R) (.mul (.coeff s.v) L)
  · simp only [if_neg h]
    exact .coeff 0

theorem exists_polynomial_iff :
    (∃ op : Operator K, Laws op ∧ PolynomialOp op) ↔ ProductForm K := by
  rw [←parts_iff_product]
  exact ⟨fun ⟨_,law,h⟩ => necessary law h,
    fun ⟨t⟩ => ⟨t.build,t.laws,t.polynomial⟩⟩

theorem ring_has_polynomial (h : RingRig K) :
    ∃ op : Operator K, Laws op ∧ PolynomialOp op := by
  obtain ⟨v,e⟩ := h 1
  apply exists_polynomial_iff.mpr
  apply parts_iff_product.mp
  exact ⟨⟨0,1,v,za _,e,fun x => by rw [zm,az],fun x => by rw [zm,zm]⟩⟩

theorem ring_no_query (h : RingRig K) (nt : (1:K)≠0) :
    ¬ ∃ op : Operator K, Laws op ∧ QueryDefinable op := by
  rintro ⟨_,e⟩
  obtain ⟨v,hv⟩ := h 1
  exact nt (LatticeRig.positive (definable_iff.mp e).1 _ _ hv)

-- The correction can also be shared. This will let us ask when a choice
-- can commute with independent permutations of the rows of every fibre.
structure Weights (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K] where
  value : ∀ {D : Domain} {X Z : Scope}, Emb Z X → Table D X K
  sum : ∀ {D : Domain} {X Z : Scope} (i : Emb Z X) (z : Row D Z), proj i (value i) z=1

def Parts.weighted (w : Weights K) : Operator K where
  run i j l r x :=
    (s.e*l x*proj j r (cut i x) + s.u*l x) +
      w.value i x * s.balance (proj i l) (proj j r) (cut i x)

theorem Parts.project_weighted (w : Weights K) (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (r : Table D Y K) :
    proj i ((s.weighted w).run i j l r)=proj i (s.build.run i j l r) := by
  dsimp only [weighted,build]
  simp only [proj_add,proj_pull i (w.value i),proj_deposit,w.sum,om]

theorem Parts.weighted_laws (w : Weights K) : Laws (s.weighted w) where
  p1 i j l r h := by
    funext x
    dsimp only [weighted,balance]
    rw [←h.inner,s.neg,mz,az,s.lift_below (row_below i l x),s.recover]
  p2 i j l r x := by
    let m := s.balance (proj i l) (proj j r) (cut i x)
    let n := s.balance (proj j r) (proj i l) (cut i x)
    refine ⟨s.e*l x+w.value i x*n,?_⟩
    change s.e*l x*proj j r (cut i x)+s.u*l x+w.value i x*m+
      (s.e*l x+w.value i x*n)=l x
    calc
      _ = (s.e*l x*proj j r (cut i x)+s.e*l x)+s.u*l x+
          (w.value i x*m+w.value i x*n) := by ac_rfl
      _ = _ := by rw [←dist,show m+n=0 from s.balance_neg _ _ _,mz,az,
                      Foundations.Split.lower s.top,s.recover]
  p3 i j l r z := by rw [s.project_weighted]; exact s.p3 i j l r z
  p4 i j l r h := by rw [s.project_weighted]; exact s.p4 i j l r h

theorem Parts.weighted_poly (w : Weights K) : PolynomialOp (s.weighted w) := by
  intro D X Y Z i j x
  have left : MPoly (pair X Y) D (fun d : DB (pair X Y) D K => d true x) :=
    MPoly.cell (S:=pair X Y) true x
  have L : MPoly (pair X Y) D
      (fun d : DB (pair X Y) D K => proj i (d true) (cut i x)) :=
    MPoly.project (S:=pair X Y) i (fun d => d true)
      (fun y => MPoly.cell (S:=pair X Y) true y) _
  have R : MPoly (pair X Y) D
      (fun d : DB (pair X Y) D K => proj j (d false) (cut i x)) :=
    MPoly.project (S:=pair X Y) j (fun d => d false)
      (fun y => MPoly.cell (S:=pair X Y) false y) _
  dsimp only [weighted,balance]
  exact .add (.add (.mul (.mul (.coeff s.e) left) R) (.mul (.coeff s.u) left))
    (.mul (.coeff _) (.add (.mul (.coeff s.u) R) (.mul (.coeff s.v) L)))

/-- A permutation may change rows independently in each fibre. -/
structure Perm {D : Domain} (i : Emb Z X) where
  act : Row D X → Row D X
  inv : Row D X → Row D X
  left : ∀ x, inv (act x)=x
  right : ∀ y, act (inv y)=y
  key : ∀ x, cut i (act x)=cut i x

def Perm.ident (D : Domain) (i : Emb Z X) : Perm (D:=D) i :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def Equivariant (op : Operator K) : Prop :=
  ∀ {D : Domain} {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y)
    (p : Perm (D:=D) i) (q : Perm (D:=D) j) (l : Table D X K) (r : Table D Y K) x,
    op.run i j (fun u => l (p.act u)) (fun v => r (q.act v)) x =
      op.run i j l r (p.act x)

theorem Perm.sum {i : Emb Z X} (p : Perm (D:=D) i) (f : Table D X K) :
    total (fun x => f (p.act x)) (rows D X)=total f (rows D X) := by
  let g := fun x y => if y=p.act x then f y else 0
  have row : ∀ x, total (g x) (rows D X)=f (p.act x) := fun x => row_single _ f
  have col : ∀ y, total (fun x => g x y) (rows D X)=f y := by
    intro y
    rw [←row_single (p.inv y) (fun _ => f y)]
    apply congrArg (fun t => total t (rows D X))
    funext x
    dsimp only [g]
    by_cases e : x=p.inv y
    · rw [if_pos e,e,p.right,if_pos rfl]
    · have h : y≠p.act x := fun c => e ((p.left x).symm.trans (congrArg p.inv c.symm))
      rw [if_neg h,if_neg e]
  exact (congrArg (fun t => total t (rows D X)) (funext row)).symm.trans
    ((total_swap g _ _).trans (congrArg (fun t => total t (rows D X)) (funext col)))

theorem Perm.project {i : Emb Z X} (p : Perm (D:=D) i) (f : Table D X K) :
    proj i (fun x => f (p.act x))=proj i f := by
  funext z
  have h := p.sum (fun x => if cut i x=z then f x else 0)
  simp only [p.key] at h
  exact h

theorem Parts.weighted_equivariant (w : Weights K)
    (same : ∀ {D : Domain} {X Z : Scope} (i : Emb Z X) (x y : Row D X),
      cut i x=cut i y → w.value i x=w.value i y) : Equivariant (s.weighted w) := by
  intro D X Y Z i j p q l r x
  dsimp only [weighted]
  rw [p.project,q.project,same i (p.act x) x (p.key x),p.key]

def copies (a : K) : Nat → K
  | 0 => 0
  | n+1 => a+copies a n

def DivisibleOne (K : Type) [Add K] [OfNat K 0] [OfNat K 1] : Prop :=
  ∀ n : Nat, ∃ a : K, copies a (n+1)=1

theorem total_const (a : K) (xs : List I) :
    total (fun _ => a) xs=copies a xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,List.length_cons,copies]

def meanWeight (div : DivisibleOne K) (n : Nat) : K :=
  match n with
  | 0 => 0
  | n+1 => choose (div n)

theorem meanWeight_sum (div : DivisibleOne K) {xs : List I} (ne : ∃ i, i ∈ xs) :
    total (fun _ => meanWeight div xs.length) xs=1 := by
  rw [total_const]
  cases xs with
  | nil => exact False.elim (List.not_mem_nil _ (choose_spec ne))
  | cons i xs => exact choose_spec (div xs.length)

def average (div : DivisibleOne K) : Weights K where
  value i x := meanWeight div (fibre i (cut i x)).length
  sum i z := by
    rw [proj_fibre]
    have h : ∃ x, x ∈ fibre i z := ⟨extend i z,(mem_fibre _ _ _).mpr (cut_extend _ _)⟩
    rw [←meanWeight_sum div h]
    rw [fibre,total_filtered,total_filtered]
    apply congrArg (fun u => total u _)
    funext x
    by_cases e : cut i x=z
    · rw [if_pos e,if_pos e]
      change meanWeight div (fibre i (cut i x)).length = meanWeight div (fibre i z).length
      rw [e]
    · rw [if_neg e,if_neg e]

theorem Parts.average_equivariant (div : DivisibleOne K) :
    Equivariant (s.weighted (average div)) := by
  apply s.weighted_equivariant
  intro D X Z i x y e
  dsimp only [average]
  rw [e]

def swap (x y t : I) := if t=x then y else if t=y then x else t

theorem swap_first (x y : I) : swap x y x=y := if_pos rfl

theorem swap_second (x y : I) : swap x y y=x := by
  by_cases e : y=x
  · subst y; exact swap_first _ _
  · simp only [swap,if_neg e,ite_true]

theorem swap_twice (x y t : I) : swap x y (swap x y t)=t := by
  by_cases e : t=x
  · subst t; rw [swap_first,swap_second]
  by_cases f : t=y
  · subst t; rw [swap_second,swap_first]
  · simp only [swap,if_neg e,if_neg f]

def Perm.exchange {i : Emb Z X} (x y : Row D X) (h : cut i x=cut i y) : Perm (D:=D) i where
  act := swap x y
  inv := swap x y
  left := swap_twice x y
  right := swap_twice x y
  key t := by
    by_cases e : t=x
    · subst t; rw [swap_first]; exact h.symm
    by_cases f : t=y
    · subst t; rw [swap_second]; exact h
    · simp only [swap,if_neg e,if_neg f]

theorem Equivariant.equal_rows (h : Equivariant op) (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (r : Table D Y K) (x y : Row D X)
    (key : cut i x=cut i y) (same : l x=l y) : op.run i j l r x=op.run i j l r y := by
  have e := h i j (Perm.exchange x y key) (Perm.ident D j) l r x
  have fixed : (fun t => l (swap x y t))=l := by
    funext t
    by_cases ht : t=x
    · subst t; rw [swap_first]; exact same.symm
    by_cases hy : t=y
    · subst t; rw [swap_second]; exact same
    · simp only [swap,if_neg ht,if_neg hy]
  change op.run i j (fun t => l (swap x y t)) r x=op.run i j l r (swap x y x) at e
  rwa [fixed,swap_first] at e

def blank : Scope := ⟨Empty,[],fun x => nomatch x⟩
def emptyKey : Emb blank one := ⟨(fun x => nomatch x),(fun {x} => nomatch x)⟩
def emptyRow (D : Domain) : Row D blank := fun x => nomatch x

theorem only_empty (z : Row D blank) : z=emptyRow D := funext (fun x => nomatch x)

def indexes : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (indexes n).map Fin.succ

theorem indexes_all (n : Nat) : ∀ i, i ∈ indexes n := by
  induction n with
  | zero => exact fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih =>
    rintro ⟨i,hi⟩
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ j =>
      let k : Fin n := ⟨j,Nat.lt_of_succ_lt_succ hi⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,ih k,rfl⟩)

def numbered (n : Nat) : Domain := ⟨⟨Fin (n+1),indexes (n+1),indexes_all _⟩,0⟩

theorem indexes_sum (a : K) (n : Nat) (f : Fin n → I)
    (inj : ∀ {x y}, f x=f y → x=y) :
    total (fun _ => a) (distinct ((indexes n).map f))=copies a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [indexes,List.map_cons,List.map_map,distinct]
    have h : f 0 ∉ (indexes n).map (f ∘ Fin.succ) := by
      intro c
      obtain ⟨i,_,hi⟩ := List.mem_map.mp c
      exact Fin.succ_ne_zero i (inj hi)
    rw [if_neg h,total,copies]
    exact congrArg (a+·) (ih _ (fun e => Fin.succ_inj.mp (inj e)))

theorem numbered_sum (a : K) (n : Nat) :
    total (fun _ => a) (rows (numbered n) one)=copies a (n+1) := by
  let f : Fin (n+1) → Row (numbered n) one := fun k j =>
    @ite _ (j=()) (Classical.propDecidable _) k (0 : Fin (n+1))
  have eq : assign (numbered n) one one.all = (indexes (n+1)).map f := by
    change (indexes (n+1)).map f ++ [] = _
    rw [List.append_nil]
  rw [rows,eq]
  apply indexes_sum
  intro x y e
  have h := congrFun e ()
  simpa only [f,ite_true] using h

theorem Equivariant.divisible (h : Equivariant op) (law : Laws op) : DivisibleOne K := by
  intro n
  let D := numbered n
  let l : Table D one K := fun _ => 1
  let r : Table D blank K := fun _ => 1
  let x : Row D one := fun _ => D.point
  let b := op.run emptyKey (.ident blank) l r
  have eq : b=(fun _ => b x) := by
    funext y
    exact h.equal_rows _ _ l r y x ((only_empty _).trans (only_empty _).symm) rfl
  have ge : ∀ t, Below (proj (.ident blank) r t) (proj emptyKey l t) := by
    intro t
    rw [proj_id, show t=cut emptyKey x from (only_empty _).trans (only_empty _).symm]
    exact row_below emptyKey l x
  have sum : proj emptyKey b=r :=
    (law.p4 emptyKey (.ident blank) l r ge).trans (proj_id r)
  have v := congrFun sum (emptyRow D)
  rw [eq,proj] at v
  simp only [if_pos (only_empty _)] at v
  exact ⟨b x,(numbered_sum (b x) n).symm.trans v⟩

theorem exists_equivariant_iff :
    (∃ op : Operator K, Laws op ∧ PolynomialOp op ∧ Equivariant op) ↔
      ProductForm K ∧ DivisibleOne K := by
  constructor
  · rintro ⟨_,law,h,e⟩
    exact ⟨parts_iff_product.mp (necessary law h),e.divisible law⟩
  · rintro ⟨p,d⟩
    obtain ⟨t⟩ := parts_iff_product.mpr p
    exact ⟨_,t.weighted_laws (average d),t.weighted_poly (average d),t.average_equivariant d⟩

theorem copies_add (x : K) (i j : Nat) :
    copies x (i+j)=copies x i+copies x j := by
  induction i with
  | zero => rw [Nat.zero_add,copies,za]
  | succ i ih => rw [Nat.succ_add,copies,ih,copies,asAdd]

theorem copies_scale (x y : K) (n : Nat) :
    copies (x*y) n=x*copies y n := by
  induction n with
  | zero => exact (mz _).symm
  | succ n ih => rw [copies,ih,copies,dist]

theorem divisible_iff_units :
    DivisibleOne K ↔ ∀ n, ∃ a : K, a*copies (1:K) (n+1)=1 := by
  simp only [DivisibleOne,←copies_scale,mo]

theorem Parts.neg_copies (n : Nat) : copies s.u n+copies s.v n=0 := by
  induction n with
  | zero => exact az 0
  | succ n ih =>
    rw [copies,copies]
    calc
      _ = (s.u+s.v)+(copies s.u n+copies s.v n) := by ac_rfl
      _ = 0 := by rw [s.inverse,ih,az]

theorem Parts.no_period (div : DivisibleOne K) (i k : Nat)
    (h : copies s.u i=copies s.u (i+(k+1))) : s.u=0 := by
  rw [copies_add] at h
  have z : copies s.u (k+1)=0 := by
    calc
      _ = copies s.u (k+1)+(copies s.u i+copies s.v i) := by rw [s.neg_copies,az]
      _ = (copies s.u i+copies s.u (k+1))+copies s.v i := by ac_rfl
      _ = 0 := by rw [←h,s.neg_copies]
  obtain ⟨c,hc⟩ := div k
  calc
    _ = s.u*copies c (k+1) := by rw [hc,mo]
    _ = 0 := by rw [←copies_scale,times s.u c,copies_scale,z,mz]

theorem Parts.no_ring_iff : s.u=0 ↔ LatticeRig K := by
  constructor
  · intro h
    have e := s.split
    rw [h,az] at e
    constructor
    · intro x
      have t := s.top x
      rwa [e,om] at t
    · intro x
      have t := s.square x
      rwa [e,om] at t
  · exact fun lat => lat.positive _ _ s.inverse

theorem standard_equivariant : Equivariant (standard (K:=K)) := by
  intro D X Y Z i j p q l r x
  dsimp only [standard]
  rw [q.project,p.key]

theorem finite_equivariant_iff (xs : List K) (finite : ∀ x, x ∈ xs) :
    Laws op ∧ PolynomialOp op ∧ Equivariant op ↔ LatticeRig K ∧ op=standard := by
  constructor
  · rintro ⟨law,poly,eq⟩
    obtain ⟨t⟩ := necessary law poly
    obtain ⟨i,k,h⟩ := Foundations.Symmetry.Positive.collision xs (copies t.u) (fun _ => finite _)
    have lat := t.no_ring_iff.mp (t.no_period (eq.divisible law) i k h)
    exact ⟨lat,poly.standard_eq law lat⟩
  · rintro ⟨lat,rfl⟩
    exact ⟨lat.laws,QueryDefinable.polynomial standard_equiexpressive.1,standard_equivariant⟩

-- Every polynomial operation separates the two factors. A projection
-- respects any additive map preserving 0, by the finite fibre formula.
theorem proj_map (f : A → B) (zero : f 0=0) (add : ∀ x y, f (x+y)=f x+f y)
    (i : Emb Z X) (l : Table D X A) :
    proj i (fun x => f (l x))=fun z => f (proj i l z) := by
  funext z
  rw [proj_fibre,proj_fibre]
  induction fibre i z with
  | nil => exact zero.symm
  | cons x xs ih => rw [total,total,ih,add]

def Component.table (a : Component K) (l : Table D X K) : Table D X (Slice a) :=
  fun x => a.send (l x)

def underlying (l : Table D X (Slice a)) : Table D X K := fun x => (l x).val

def Component.induced (a : Component K) (op : Operator K) : Operator (Slice a) where
  run i j l r := a.table (op.run i j (underlying l) (underlying r))

theorem Component.project (a : Component K) (i : Emb Z X) (l : Table D X K) :
    proj i (a.table l)=a.table (proj i l) :=
  proj_map a.send a.send_zero a.send_add i l

theorem underlying_proj (i : Emb Z X) (l : Table D X (Slice a)) :
    proj i (underlying l)=underlying (proj i l) :=
  proj_map (A:=Slice a) (B:=K) Slice.val rfl (fun _ _ => rfl) i l

theorem Component.send_under (a : Component K) (x : Slice a) : a.send x.val=x :=
  Slice.ext x.stable

theorem Component.retract (a : Component K) (l : Table D X (Slice a)) :
    a.table (underlying l)=l := funext (fun x => a.send_under (l x))

theorem Component.below (a : Component K) {x y : K} (h : Below x y) :
    Below (a.send x) (a.send y) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨a.send c,(a.send_add _ _).symm⟩

theorem underlying_below {x y : Slice a} (h : Below x y) : Below x.val y.val := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c.val,rfl⟩

theorem underlying_consistent {i : Emb Z X} {j : Emb Z Y}
    {l : Table D X (Slice a)} {r : Table D Y (Slice a)} (h : Consistent i j l r) :
    Consistent i j (underlying l) (underlying r) := by
  obtain ⟨w,ww,u,v⟩ := h
  have sum : ∀ {T : Scope} (f : Table D T (Slice a)) (xs : List (Row D T)),
      total (underlying f) xs=(total f xs).val := by
    intro T f xs
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [total,total,ih]; rfl
  refine ⟨fun x y => (w x y).val,fun x y e => congrArg Slice.val (ww x y e),?_,?_⟩
  · exact fun x => (sum (w x) _).trans (congrArg Slice.val (u x))
  · exact fun y => (sum (fun x => w x y) _).trans (congrArg Slice.val (v y))

theorem Component.laws (a : Component K) (law : Laws op) : Laws (a.induced op) where
  p1 i j l r h := by
    dsimp only [induced]
    rw [law.p1 _ _ _ _ (underlying_consistent h),a.retract]
  p2 i j l r x := by
    have h := a.below (law.p2 i j (underlying l) (underlying r) x)
    exact (show a.send (underlying l x)=l x from a.send_under (l x)) ▸ h
  p3 i j l r z := by
    dsimp only [induced]
    rw [a.project]
    have h := a.below (law.p3 i j (underlying l) (underlying r) z)
    rw [underlying_proj j] at h
    exact (show a.send (underlying (proj j r) z)=proj j r z from a.send_under _) ▸ h
  p4 i j l r h := by
    dsimp only [induced]
    rw [a.project,law.p4,underlying_proj,a.retract]
    intro z
    rw [underlying_proj,underlying_proj]
    exact underlying_below (h z)

variable {S : Schema}

theorem Component.polynomial_map (a : Component K) {p : DB S D K → K} (h : MPoly S D p) :
    MPoly S D (fun d : DB S D (Slice a) =>
      a.send (p (fun r t => (d r t).val))) := by
  induction h with
  | coeff c => exact .coeff (a.send c)
  | cell r t =>
    simp only [a.send_under]
    exact .cell r t
  | add _ _ u v =>
    simp only [a.send_add]
    exact .add u v
  | mul _ _ u v =>
    simp only [a.send_mul]
    exact .mul u v

theorem Component.polynomial (a : Component K) (h : PolynomialOp op) :
    PolynomialOp (a.induced op) := by
  intro D X Y Z i j x
  exact a.polynomial_map (h i j x)

theorem Component.respects (a : Component K) {p : DB S D K → K} (h : MPoly S D p)
    (d d' : DB S D K) (e : ∀ r t, a.send (d r t)=a.send (d' r t)) :
    a.send (p d)=a.send (p d') := by
  induction h with
  | coeff => rfl
  | cell r t => exact e r t
  | add _ _ u v => simp only [a.send_add,u,v]
  | mul _ _ u v => simp only [a.send_mul,u,v]

theorem Component.induced_on (a : Component K) (h : PolynomialOp op)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    (a.induced op).run i j (a.table l) (a.table r) = a.table (op.run i j l r) := by
  funext x
  apply a.respects (h i j x)
    (inputs (underlying (a.table l)) (underlying (a.table r))) (inputs l r)
  intro b t
  cases b
  · exact a.send_under (a.send (r t))
  · exact a.send_under (a.send (l t))

theorem Parts.left_standard (law : Laws op) (h : PolynomialOp op) :
    s.left.induced op=standard :=
  PolynomialOp.standard_eq (s.left.polynomial h) (s.left.laws law) s.lattice

theorem Parts.forced_component (law : Laws op) (h : PolynomialOp op)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    s.left.table (op.run i j l r)=s.left.table (standard.run i j l r) := by
  rw [←s.left.induced_on h,s.left_standard law h]
  dsimp only [standard]
  rw [s.left.project]
  funext x
  exact (s.left.send_mul _ _).symm

theorem ring_below (r : RingRig K) (x y : K) : Below x y := by
  obtain ⟨n,hn⟩ := r x
  exact ⟨n+y,by rw [←asAdd,hn,za]⟩

theorem ring_project (r : RingRig K) (law : Laws op) (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (g : Table D Y K) : proj i (op.run i j l g)=proj j g :=
  law.p4 i j l g (fun _ => ring_below r _ _)

theorem Parts.right_total (law : Laws op) (h : PolynomialOp op)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    s.right.table (proj i (op.run i j l r))=s.right.table (proj j r) := by
  rw [←s.right.project,←s.right.induced_on h,ring_project s.ring (s.right.laws law),
      s.right.project]

theorem Parts.forced_total (law : Laws op) (h : PolynomialOp op)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    proj i (op.run i j l r)=fun z => s.e*proj i l z*proj j r z+s.u*proj j r z := by
  funext z
  have L := congrArg (fun f => (f z).val)
    (congrArg (proj i) (s.forced_component law h i j l r))
  rw [s.left.project,s.left.project,standard_proj] at L
  have R := congrArg (fun f => (f z).val) (s.right_total law h i j l r)
  change s.e*proj i (op.run i j l r) z=s.e*(proj i l z*proj j r z) at L
  change s.u*proj i (op.run i j l r) z=s.u*proj j r z at R
  rw [←s.recover (proj i (op.run i j l r) z),L,R,←asMul]

theorem Parts.forced_scalar (law : Laws op) (h : PolynomialOp op) (x y : K) :
    scalar op x y=s.e*x*y+s.u*y := by
  have e := congrFun (s.forced_total law h (D:=pointDomain) first (.ident one)
      (fun _ => x) (fun _ => y)) (pt one)
  simp only [proj_pt] at e
  exact e

-- Over a ring, equal marginals are sufficient for a common witness.
-- Start by placing the entire left table at chosen compatible right rows.
def graph (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (x : Row D X) (y : Row D Y) :=
  if y=extend j (cut i x) then l x else 0

theorem graph_off (i : Emb Z X) (j : Emb Z Y) (l : Table D X K)
    (x : Row D X) (y : Row D Y) (h : cut i x≠cut j y) : graph i j l x y=0 := by
  apply if_neg
  intro e
  exact h ((congrArg (cut j) e).trans (cut_extend _ _)).symm

theorem graph_row (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (x : Row D X) :
    total (graph i j l x) (rows D Y)=l x :=
  row_single (extend j (cut i x)) (fun _ => l x)

theorem graph_col (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (y : Row D Y) :
    total (fun x => graph i j l x y) (rows D X)=deposit j (proj i l) y := by
  unfold deposit proj
  rw [total_if]
  apply congrArg (fun t => total t (rows D X))
  funext x
  unfold graph
  by_cases e : cut i x=cut j y
  · rw [if_pos e,e]
  · have ne : y≠extend j (cut i x) := fun h =>
      e ((congrArg (cut j) h).trans (cut_extend _ _)).symm
    rw [if_neg e,if_neg ne,ite_self]

theorem ring_consistent_iff (ring : RingRig K) (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (r : Table D Y K) : Consistent i j l r ↔ proj i l=proj j r := by
  refine ⟨Consistent.inner,fun h => ?_⟩
  obtain ⟨v,hv⟩ := ring 1
  let a := deposit j (proj i l)
  let b := fun y => r y + v*a y
  have pz : ∀ z, proj j b z=0 := by
    intro z
    dsimp only [b,a]
    rw [proj_add,proj_scale,proj_deposit,h]
    change proj j r z+v*proj j r z=0
    calc
      _ = (1+v)*proj j r z := by rw [rd,om]
      _ = 0 := by rw [hv,zm]
  refine ⟨fun x y => graph i j l x y+graph j i b y x,?_,?_,?_⟩
  · intro x y e
    simp only [graph_off _ _ l x y e,graph_off _ _ b y x (Ne.symm e),az]
  · intro x
    rw [total_add,graph_row,graph_col]
    dsimp only [deposit]
    rw [pz,ite_self,az]
  · intro y
    rw [total_add,graph_col,graph_row]
    change a y+(r y+v*a y)=r y
    calc
      _ = r y+(1+v)*a y := by rw [rd,om]; ac_rfl
      _ = _ := by rw [hv,zm,az]

theorem combined_witness {i : Emb Z X} {j : Emb Z Y}
    {l f : Table D X K} {r g : Table D Y K} (h : Consistent i j l r)
    (k : Consistent i j f g) : Consistent i j (fun x => l x+f x) (fun y => r y+g y) := by
  obtain ⟨u,cu,lu,ru⟩ := h
  obtain ⟨v,cv,lv,rv⟩ := k
  refine ⟨fun x y => u x y+v x y,?_,?_,?_⟩
  · intro x y e; simp only [cu x y e,cv x y e,az]
  · intro x; rw [total_add,lu,lv]
  · intro y; rw [total_add,ru,rv]

theorem Parts.consistent_iff (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    Consistent i j l r ↔ proj i l=proj j r := by
  refine ⟨Consistent.inner,fun h => ?_⟩
  have left := (s.lattice.consistent_iff i j (s.left.table l) (s.left.table r)).mpr
    (by rw [s.left.project,s.left.project,h])
  have right := (ring_consistent_iff s.ring i j (s.right.table l) (s.right.table r)).mpr
    (by rw [s.right.project,s.right.project,h])
  have both := combined_witness (underlying_consistent left) (underlying_consistent right)
  change Consistent i j (fun x => s.e*l x+s.u*l x) (fun y => s.e*r y+s.u*r y) at both
  simpa only [s.recover] using both

structure RingRules (op : Operator K) : Prop where
  preserve : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K),
    proj i l=proj j r → op.run i j l r=l
  totals : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K),
    proj i (op.run i j l r)=proj j r

theorem ring_laws_iff (ring : RingRig K) : Laws op ↔ RingRules op := by
  constructor
  · intro law
    exact ⟨fun i j l r h => law.p1 i j l r ((ring_consistent_iff ring i j l r).mpr h),
      ring_project ring law⟩
  · intro h
    exact ⟨fun i j l r e => h.preserve i j l r e.inner,fun _ _ _ _ _ => ring_below ring _ _,
      fun _ _ _ _ _ => ring_below ring _ _,fun i j l r _ => h.totals i j l r⟩

def Parts.merge (q : Operator (Slice s.right)) : Operator K where
  run i j l r x := s.e*l x*proj j r (cut i x) +
    (q.run i j (s.right.table l) (s.right.table r) x).val

theorem Parts.merge_project {q : Operator (Slice s.right)} (h : RingRules q)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    proj i ((s.merge q).run i j l r)=proj i (s.build.run i j l r) := by
  change proj i (fun x => s.e*l x*proj j r (cut i x)+
    underlying (q.run i j (s.right.table l) (s.right.table r)) x)=_
  rw [proj_add,proj_pull,proj_scale,underlying_proj,h.totals,s.right.project,s.project_build]
  rfl

theorem Parts.merge_laws {q : Operator (Slice s.right)} (h : RingRules q) :
    Laws (s.merge q) where
  p1 i j l r c := by
    have same : proj i (s.right.table l)=proj j (s.right.table r) := by
      rw [s.right.project,s.right.project,c.inner]
    funext x
    dsimp only [merge]
    rw [h.preserve _ _ _ _ same,←c.inner,s.lift_below (row_below i l x)]
    exact s.recover _
  p2 i j l r x := by
    let t := q.run i j (s.right.table l) (s.right.table r) x
    have ht : Below t (s.right.send (l x)) := ring_below s.ring _ _
    obtain ⟨b,hb⟩ := underlying_below ht
    obtain ⟨a,ha⟩ := s.lower (l x) (proj j r (cut i x))
    refine ⟨a+b,?_⟩
    change s.e*l x*proj j r (cut i x)+t.val+(a+b)=l x
    calc
      _ = (s.e*l x*proj j r (cut i x)+a)+(t.val+b) := by ac_rfl
      _ = _ := by rw [ha,hb]; exact s.recover _
  p3 i j l r z := by rw [s.merge_project h]; exact s.p3 i j l r z
  p4 i j l r e := by rw [s.merge_project h]; exact s.p4 i j l r e

theorem Component.polynomial_lift (a : Component K)
    {p : DB S D (Slice a) → Slice a} (h : MPoly S D p) :
    MPoly S D (fun d : DB S D K => (p (fun r => a.table (d r))).val) := by
  induction h with
  | coeff c => exact .coeff c.val
  | cell r t => exact .mul (.coeff a.c) (.cell r t)
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v

theorem Parts.merge_poly {q : Operator (Slice s.right)} (h : PolynomialOp q) :
    PolynomialOp (s.merge q) := by
  intro D X Y Z i j x
  have R : MPoly (pair X Y) D
      (fun d : DB (pair X Y) D K => proj j (d false) (cut i x)) :=
    MPoly.project (S:=pair X Y) j (fun d => d false)
      (fun y => MPoly.cell (S:=pair X Y) false y) _
  exact .add (.mul (.mul (.coeff s.e) (MPoly.cell (S:=pair X Y) true x)) R)
    (s.right.polynomial_lift (h i j x))

theorem Parts.merge_induced (law : Laws op) (h : PolynomialOp op) :
    s.merge (s.right.induced op)=op := by
  have eq : @Operator.run K (s.merge (s.right.induced op)) = @Operator.run K op := by
    funext D X Y Z i j l r x
    have e := congrArg (fun f => (f x).val) (s.forced_component law h i j l r)
    change s.e*op.run i j l r x=s.e*(l x*proj j r (cut i x)) at e
    dsimp only [merge]
    rw [s.right.induced_on h,asMul,←e]
    exact s.recover _
  cases op
  exact congrArg Operator.mk eq

theorem Parts.induced_merge (q : Operator (Slice s.right)) :
    s.right.induced (s.merge q)=q := by
  have eq : @Operator.run (Slice s.right) (s.right.induced (s.merge q)) =
      @Operator.run (Slice s.right) q := by
    funext D X Y Z i j l r x
    dsimp only [Component.induced,merge]
    rw [s.right.retract,s.right.retract]
    apply Slice.ext
    change s.u*(s.e*(l x).val*proj j (underlying r) (cut i x)+(q.run i j l r x).val)=_
    rw [dist,←asMul,←asMul,times s.u s.e,s.eu,zm,zm,za]
    exact (q.run i j l r x).stable
  cases q
  exact congrArg Operator.mk eq

theorem Parts.classify :
    Laws op ∧ PolynomialOp op ↔
      ∃ q : Operator (Slice s.right), RingRules q ∧ PolynomialOp q ∧ s.merge q=op := by
  constructor
  · rintro ⟨law,h⟩
    exact ⟨s.right.induced op,(ring_laws_iff s.ring).mp (s.right.laws law),
           s.right.polynomial h,s.merge_induced law h⟩
  · rintro ⟨q,rules,h,rfl⟩
    exact ⟨s.merge_laws rules,s.merge_poly h⟩

theorem classify_all :
    Laws op ∧ PolynomialOp op ↔
      ∃ (t : Parts K) (q : Operator (Slice t.right)),
        RingRules q ∧ PolynomialOp q ∧ t.merge q=op := by
  constructor
  · rintro ⟨law,h⟩
    obtain ⟨t⟩ := necessary law h
    exact ⟨t,t.classify.mp ⟨law,h⟩⟩
  · rintro ⟨t,h⟩
    exact t.classify.mpr h

-- Explicit parametrization. An arbitrary polynomial family can be adjusted
-- to satisfy both ring laws. Families already satisfying them are fixed.
def pointWeights : Weights K where
  value i := deposit i (fun _ => 1)
  sum i z := congrFun (proj_deposit i (fun _ => (1:K))) z

def align (v : K) (w : Weights K) (i : Emb Z X) (f : Table D X K) (t : Table D Z K) :
    Table D X K := fun x => f x+w.value i x*(t (cut i x)+v*proj i f (cut i x))

theorem inverse_mul {v : K} (neg : 1+v=0) (x : K) : x+v*x=0 := by
  calc
    _ = (1+v)*x := by rw [rd,om]
    _ = 0 := by rw [neg,zm]

theorem align_project {v : K} (neg : 1+v=0) (w : Weights K)
    (i : Emb Z X) (f : Table D X K) (t : Table D Z K) :
    proj i (align v w i f t)=t := by
  let k := fun z => t z+v*proj i f z
  change proj i (fun x => f x+w.value i x*k (cut i x))=t
  rw [proj_add,proj_pull]
  funext z
  simp only [w.sum,om,k]
  calc
    _ = t z+(proj i f z+v*proj i f z) := by ac_rfl
    _ = _ := by rw [inverse_mul neg,az]

theorem align_fixed {v : K} (neg : 1+v=0) (w : Weights K)
    (i : Emb Z X) (f : Table D X K) : align v w i f (proj i f)=f := by
  funext x
  simp only [align,inverse_mul neg,mz,az]

def normalize (v : K) (w : Weights K) (q : Operator K) : Operator K where
  run i j l r := align v w i
    (fun x => q.run i j l r x+(l x+v*q.run i j l (align v w j r (proj i l)) x)) (proj j r)

theorem normalize_rules {v : K} (neg : 1+v=0) (w : Weights K) (q : Operator K) :
    RingRules (normalize v w q) where
  preserve i j l r h := by
    dsimp only [normalize]
    rw [h,align_fixed neg]
    have eq : (fun x => q.run i j l r x+(l x+v*q.run i j l r x))=l := by
      funext x
      calc
        _ = l x+(q.run i j l r x+v*q.run i j l r x) := by ac_rfl
        _ = _ := by rw [inverse_mul neg,az]
    rw [eq,←h,align_fixed neg]
  totals i j l r := align_project neg _ _ _ _

theorem normalize_fixed {v : K} (neg : 1+v=0) (w : Weights K) {q : Operator K}
    (h : RingRules q) : normalize v w q=q := by
  have eq : @Operator.run K (normalize v w q) = @Operator.run K q := by
    funext D X Y Z i j l r
    dsimp only [normalize]
    rw [h.preserve i j l _ (align_project neg _ _ _ _).symm]
    simp only [inverse_mul neg,az]
    rw [←h.totals i j l r,align_fixed neg]
  cases q
  exact congrArg Operator.mk eq

variable {T : Schema}
theorem substitute {p : DB T D K → K} (h : MPoly T D p) (d : DB S D K → DB T D K)
    (hd : ∀ r t, MPoly S D (fun u => d u r t)) : MPoly S D (fun u => p (d u)) := by
  induction h with
  | coeff c => exact .coeff c
  | cell r t => exact hd r t
  | add _ _ m n => exact .add m n
  | mul _ _ m n => exact .mul m n

def PolyTable (f : DB S D K → Table D X K) : Prop :=
  ∀ x, MPoly S D (fun d => f d x)

theorem PolyTable.project {f : DB S D K → Table D X K} (h : PolyTable f) (i : Emb Z X) :
    PolyTable (fun d => proj i (f d)) := MPoly.project i _ h

theorem PolyTable.apply_op {q : Operator K} (h : PolynomialOp q)
    (i : Emb Z X) (j : Emb Z Y) {l : DB S D K → Table D X K} {r : DB S D K → Table D Y K}
    (hl : PolyTable l) (hr : PolyTable r) : PolyTable (fun d => q.run i j (l d) (r d)) := by
  intro x
  apply substitute (h i j x) (fun d => inputs (l d) (r d))
  intro b t
  cases b
  · exact hr t
  · exact hl t

theorem PolyTable.align (v : K) (w : Weights K) (i : Emb Z X)
    {f : DB S D K → Table D X K} {t : DB S D K → Table D Z K}
    (hf : PolyTable f) (ht : PolyTable t) :
    PolyTable (fun d => Foundations.Split.align v w i (f d) (t d)) := by
  intro x
  exact .add (hf x) (.mul (.coeff (w.value i x))
    (.add (ht (cut i x)) (.mul (.coeff v) (hf.project i (cut i x)))))

theorem normalize_poly (v : K) (w : Weights K) {q : Operator K} (h : PolynomialOp q) :
    PolynomialOp (normalize v w q) := by
  intro D X Y Z i j
  let l : DB (pair X Y) D K → Table D X K := fun d => d true
  let r : DB (pair X Y) D K → Table D Y K := fun d => d false
  have hl : PolyTable l := fun t => MPoly.cell (S:=pair X Y) true t
  have hr : PolyTable r := fun t => MPoly.cell (S:=pair X Y) false t
  have p := PolyTable.apply_op h i j hl hr
  have b := PolyTable.apply_op h i j hl (PolyTable.align v w j hr (hl.project i))
  apply PolyTable.align v w i _ (hr.project j)
  intro x
  exact .add (p x) (.add (hl x) (.mul (.coeff v) (b x)))

def Parts.minus : Slice s.right := ⟨s.v,s.uv⟩

theorem Parts.minus_neg : 1+s.minus=0 := Slice.ext s.inverse

theorem Parts.parametrize (w : Weights (Slice s.right)) :
    Laws op ∧ PolynomialOp op ↔ ∃ q : Operator (Slice s.right),
      PolynomialOp q ∧ s.merge (normalize s.minus w q)=op := by
  constructor
  · intro h
    obtain ⟨q,rules,poly,eq⟩ := s.classify.mp h
    exact ⟨q,poly,(congrArg s.merge (normalize_fixed s.minus_neg w rules)).trans eq⟩
  · rintro ⟨q,poly,rfl⟩
    exact ⟨s.merge_laws (normalize_rules s.minus_neg w q),s.merge_poly (normalize_poly _ _ poly)⟩

theorem Component.induced_equivariant (a : Component K) (h : Equivariant op) :
    Equivariant (a.induced op) := by
  intro D X Y Z i j p q l r x
  exact congrArg a.send (h i j p q (underlying l) (underlying r) x)

theorem Parts.merge_equivariant {q : Operator (Slice s.right)} (h : Equivariant q) :
    Equivariant (s.merge q) := by
  intro D X Y Z i j p t l r x
  dsimp only [merge]
  rw [t.project,p.key]
  exact congrArg (fun b => s.e*l (p.act x)*proj j r (cut i x)+b.val)
    (h i j p t (s.right.table l) (s.right.table r) x)

theorem align_average (div : DivisibleOne K) (v : K)
    (i : Emb Z X) (p : Perm (D:=D) i) (l : Table D X K) (t : Table D Z K) :
    align v (average div) i (fun x => l (p.act x)) t =
      fun x => align v (average div) i l t (p.act x) := by
  funext x
  dsimp only [align,average]
  rw [p.project,p.key]

theorem normalize_equivariant (div : DivisibleOne K) (v : K) (h : Equivariant op) :
    Equivariant (normalize v (average div) op) := by
  intro D X Y Z i j p q l r x
  dsimp only [normalize]
  rw [q.project,p.project,align_average div v j q r]
  simp only [h i j p q]
  exact congrFun (align_average div v i p
    (fun t => op.run i j l r t+(l t+v*op.run i j l
      (align v (average div) j r (proj i l)) t)) (proj j r)) x

theorem Component.divisible (a : Component K) (h : DivisibleOne K) :
    DivisibleOne (Slice a) := by
  intro n
  obtain ⟨c,hc⟩ := h n
  have eq : ∀ m, copies (a.send c) m=a.send (copies c m) := by
    intro m
    induction m with
    | zero => exact a.send_zero.symm
    | succ m ih => rw [copies,copies,ih,a.send_add]
  exact ⟨a.send c,(eq _).trans ((congrArg a.send hc).trans a.send_one)⟩

theorem Parts.parametrize_equivariant (d : DivisibleOne K) :
    Laws op ∧ PolynomialOp op ∧ Equivariant op ↔
      ∃ q : Operator (Slice s.right), PolynomialOp q ∧ Equivariant q ∧
        s.merge (normalize s.minus (average (s.right.divisible d)) q)=op := by
  constructor
  · rintro ⟨law,poly,h⟩
    have eq := (ring_laws_iff s.ring).mp (s.right.laws law)
    exact ⟨s.right.induced op,s.right.polynomial poly,s.right.induced_equivariant h,
      (congrArg s.merge (normalize_fixed s.minus_neg _ eq)).trans (s.merge_induced law poly)⟩
  · rintro ⟨q,poly,h,rfl⟩
    exact ⟨s.merge_laws (normalize_rules s.minus_neg _ q),s.merge_poly (normalize_poly _ _ poly),
      s.merge_equivariant (normalize_equivariant _ _ h)⟩

-- The two summands can be recovered intrinsically from the additive monoid.
theorem Parts.left_iff (x : K) : s.e*x=x ↔ x+x=x := by
  constructor
  · intro h
    exact (congrArg (fun t => t+t) h.symm).trans
      ((rd _ _ x).symm.trans ((congrArg (· * x) s.plus_e).trans h))
  · intro h
    have z : s.u*x=0 := (times _ _).trans (kill h s.inverse)
    have t := s.recover x
    rwa [z,az] at t

theorem Parts.right_iff (x : K) : s.u*x=x ↔ ∃ y, x+y=0 := by
  constructor
  · intro h
    exact ⟨s.v*x,(congrArg (· + s.v*x) h.symm).trans (s.neg x)⟩
  · rintro ⟨y,hy⟩
    have t := s.recover x
    rwa [kill s.plus_e hy,za] at t

theorem Parts.unique (t : Parts K) : s=t := by
  have e := ((s.left_iff t.e).mpr t.plus_e).symm.trans
    ((times s.e t.e).trans ((t.left_iff s.e).mpr s.plus_e))
  have u := ((s.right_iff t.u).mpr ⟨_,t.inverse⟩).symm.trans
    ((times s.u t.u).trans ((t.right_iff s.u).mpr ⟨_,s.inverse⟩))
  have v : s.v=t.v := by
    calc
      _ = s.v+(t.u+t.v) := by rw [t.inverse,az]
      _ = t.v := by rw [←asAdd,u,plus s.v,s.inverse,za]
  cases s
  cases t
  dsimp only at e u v
  cases e
  cases u
  cases v
  rfl

theorem Parts.scalar_unit (law : Laws op) (poly : PolynomialOp op) :
    scalar op 0 1=s.u := by
  rw [s.forced_scalar law poly,mz,zm,mo,za]

def PreservesLeftZeros (op : Operator K) : Prop :=
  ∀ {D : Domain} {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (r : Table D Y K) (x : Row D X), l x=0 → op.run i j l r x=0

theorem definable_iff_scalar_zero (law : Laws op) (poly : PolynomialOp op) :
    QueryDefinable op ↔ scalar op 0 1=0 := by
  constructor
  · exact fun h => QueryDefinable.scalar_zero h 1
  · intro z
    obtain ⟨t⟩ := necessary law poly
    have lat := t.no_ring_iff.mp ((t.scalar_unit law poly).symm.trans z)
    intro S X b
    exact (definable_iff.mpr ⟨lat,poly.standard_eq law lat⟩).2 b

theorem definable_iff_left_zeros (law : Laws op) (poly : PolynomialOp op) :
    QueryDefinable op ↔ PreservesLeftZeros op := by
  constructor
  · intro h
    have eq := (definable_iff.mp ⟨law,h⟩).2
    rw [eq]
    intro D X Y Z i j l r x hx
    change l x * proj j r (cut i x)=0
    rw [hx,zm]
  · intro h
    exact (definable_iff_scalar_zero law poly).mpr
      (h first (.ident one) (fun _ => 0) (fun _ => 1) (pt two) rfl)


-- A concrete separation on the field with two elements.
inductive Bit where
  | off
  | on
  deriving DecidableEq

instance : OfNat Bit 0 := ⟨.off⟩
instance : OfNat Bit 1 := ⟨.on⟩
instance : Add Bit := ⟨fun a b => if a=b then .off else .on⟩
instance : Mul Bit := ⟨fun a b => if a=.on then b else .off⟩
instance : Rig Bit where
  plus a b := by cases a <;> cases b <;> decide
  times a b := by cases a <;> cases b <;> decide
  asAdd a b c := by cases a <;> cases b <;> cases c <;> decide
  asMul a b c := by cases a <;> cases b <;> cases c <;> decide
  az a := by cases a <;> decide
  mo a := by cases a <;> decide
  mz a := by cases a <;> decide
  dist a b c := by cases a <;> cases b <;> cases c <;> decide

def bitParts : Parts Bit :=
  ⟨0,1,1,za _,by decide,fun x => by rw [zm,az],fun x => by rw [zm,zm]⟩

theorem bit_separation :
    (Laws bitParts.build ∧ PolynomialOp bitParts.build) ∧
    (¬ ∃ op : Operator Bit, Laws op ∧ QueryDefinable op) ∧
    (¬ ∃ op : Operator Bit, Laws op ∧ Equivariant op) := by
  refine ⟨⟨bitParts.laws,bitParts.polynomial⟩,
    ring_no_query (fun x => ⟨x,by cases x <;> decide⟩) (by decide),?_⟩
  rintro ⟨_,law,h⟩
  obtain ⟨x,hx⟩ := Equivariant.divisible h law 1
  have ne : copies x 2≠1 := by cases x <;> decide
  exact ne hx

def binaryDomain : Domain := ⟨two,true⟩

theorem bit_rows (x : Row binaryDomain one) :
    bitParts.build.run emptyKey (.ident blank) (fun _ => 0) (fun _ => 1) x =
      if x ()=true then 1 else 0 := by
  have h : proj emptyKey (fun _ : Row binaryDomain one => (0:Bit)) (cut emptyKey x)=0 := by
    rw [proj_fibre]
    exact total_zero _ _ (fun _ _ => rfl)
  have k : x=extend emptyKey (cut emptyKey x) ↔ x ()=true := by
    have e : extend emptyKey (cut emptyKey x)=(fun _ => true) := by
      funext t
      dsimp only [extend]
      rw [dif_neg (show ¬∃ y, emptyKey.use y=t from fun ⟨y,_⟩ => nomatch y)]
      rfl
    rw [e]
    exact ⟨fun ex => congrFun ex (),fun hx => funext (fun _ => hx)⟩
  dsimp only [Parts.build,deposit,Parts.balance]
  rw [proj_id,h,mz,zm,mz,az,za,mo,mz,az]
  simp only [k]
  rfl

end
end Foundations.Split
