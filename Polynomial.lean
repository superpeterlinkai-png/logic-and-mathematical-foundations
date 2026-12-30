set_option autoImplicit false
namespace Foundations.Polynomial

class Rig (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] where
  plus : ∀ a b : K, a+b=b+a
  times : ∀ a b : K, a*b=b*a
  asAdd : ∀ a b c : K, a+b+c=a+(b+c)
  asMul : ∀ a b c : K, a*b*c=a*(b*c)
  az : ∀ a : K, a+0=a
  mo : ∀ a : K, a*1=a
  mz : ∀ a : K, a*0=0
  dist : ∀ a b c : K, a*(b+c)=a*b+a*c

open Rig
variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
local instance : Std.Associative (α:=K) (· + ·) := ⟨asAdd⟩
local instance : Std.Commutative (α:=K) (· + ·) := ⟨plus⟩
local instance : Std.Associative (α:=K) (· * ·) := ⟨asMul⟩
local instance : Std.Commutative (α:=K) (· * ·) := ⟨times⟩

theorem za (x : K) : 0+x=x := by rw [plus,az]
theorem om (x : K) : 1*x=x := by rw [times,mo]
theorem zm (x : K) : 0*x=0 := by rw [times,mz]
theorem rd (x y z : K) : (x+y)*z=x*z+y*z := by
  rw [times,dist,times z x,times z y]

inductive Poly : (K → K → K) → Prop where
  | coeff (c : K) : Poly (fun _ _ => c)
  | left : Poly (fun a _ => a)
  | right : Poly (fun _ b => b)
  | add {p q} : Poly p → Poly q → Poly (fun a b => p a b + q a b)
  | mul {p q} : Poly p → Poly q → Poly (fun a b => p a b * q a b)

variable {p : K → K → K}
theorem flipPoly (h : Poly p) : Poly (fun a b => p b a) := by
  induction h with
  | coeff c => exact .coeff c
  | left => exact .right
  | right => exact .left
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

theorem freezePoly (h : Poly p) : Poly (fun _ b => p 0 b) := by
  induction h with
  | coeff c => exact .coeff c
  | left => exact .coeff 0
  | right => exact .right
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

theorem splitLeft (h : Poly p) :
    ∃ q, Poly q ∧ ∀ a b, p a b = p 0 b + a * q a b := by
  induction h with
  | coeff c => exact ⟨_,.coeff 0,fun a _ => by rw [mz,az]⟩
  | left => exact ⟨_,.coeff 1,fun a _ => by rw [mo,za]⟩
  | right => exact ⟨_,.coeff 0,fun a _ => by rw [mz,az]⟩
  | @add p r _ _ i j =>
    obtain ⟨q,hq,e⟩ := i
    obtain ⟨s,hs,f⟩ := j
    refine ⟨_,.add hq hs,?_⟩
    intro a b
    change p a b + r a b = p 0 b + r 0 b + a * (q a b + s a b)
    rw [e a b,f a b,dist]
    ac_rfl
  | @mul p r hp hr i j =>
    obtain ⟨q,hq,e⟩ := i
    obtain ⟨s,hs,f⟩ := j
    refine ⟨_,.add (.mul hq hr) (.mul (freezePoly hp) hs),?_⟩
    intro a b
    change p a b * r a b = p 0 b * r 0 b + a * (q a b * r a b + p 0 b * s a b)
    calc
      _ = p 0 b * r a b + a * q a b * r a b := by rw [e a b,rd]
      _ = p 0 b * (r 0 b + a * s a b) + a * q a b * r a b :=
        congrArg (fun x => p 0 b * x + a * q a b * r a b) (f a b)
      _ = _ := by rw [dist,dist a]; ac_rfl

theorem factor (h : Poly p) (l : ∀ b, p 0 b = 0) (r : ∀ a, p a 0 = 0) :
    ∃ q, Poly q ∧ ∀ a b, p a b = a*b*q a b := by
  obtain ⟨q,hq,e⟩ := splitLeft h
  obtain ⟨s,hs,f⟩ := splitLeft (flipPoly hq)
  refine ⟨_,flipPoly hs,?_⟩
  intro a b
  have z := e a 0
  rw [r,l,za] at z
  change p a b = a*b*s b a
  rw [e a b,l,za,show q a b = q a 0 + b*s b a from f b a,dist,←z,za,asMul]

-- Canonical preorder. No cancellation, positivity or antisymmetry assumed.
def Below (x y : K) := ∃ z, x+z=y

theorem upward (h : Poly p) (a b c : K) :
    Below (p a b) (p (a+c) b) := by
  induction h with
  | coeff | right => exact ⟨0,az _⟩
  | left => exact ⟨c,rfl⟩
  | @add f g _ _ i j =>
    obtain ⟨x,u⟩ := i
    obtain ⟨y,v⟩ := j
    refine ⟨x+y,?_⟩
    change f a b+g a b+(x+y)=f (a+c) b+g (a+c) b
    rw [←u,←v]
    ac_rfl
  | @mul f g _ _ i j =>
    obtain ⟨x,u⟩ := i
    obtain ⟨y,v⟩ := j
    refine ⟨f a b*y+x*g (a+c) b,?_⟩
    change f a b*g a b+(f a b*y+x*g (a+c) b)=f (a+c) b*g (a+c) b
    rw [←asAdd,←dist, v,←rd,u]

-- A vanishing polynomial that returns its second input on comparable pairs.
def Budget (p : K → K → K) : Prop :=
  (∀ b, p 0 b = 0) ∧ ∀ a b, Below b a → p a b = b

theorem rigidity (h : Poly p) (law : Budget p) :
    (∀ a : K, a + 1 = 1) ∧ (∀ a : K, a*a=a) := by
  have z : ∀ a, p a 0=0 := fun a => law.2 a 0 ⟨a,za a⟩
  obtain ⟨q,hq,e⟩ := factor h law.1 z
  have one : q 1 1=1 := by
    have t := law.2 1 1 ⟨0,az _⟩
    rw [e,mo,om] at t
    exact t
  have top : ∀ a : K, Below (1+a) 1 := by
    intro a
    obtain ⟨u,w⟩ := upward hq 1 1 a
    rw [one] at w
    have t := law.2 (1+a) 1 ⟨a,rfl⟩
    rw [e,mo,←w,dist,mo] at t
    exact ⟨_,t⟩
  obtain ⟨d,w⟩ := top 1
  let k : K := 1+d
  have s : 1+k=1 := (asAdd 1 1 d).symm.trans w
  have kk : k+k=k := by
    calc
      _ = (1+k)+d := by change (1+d)+k = _; ac_rfl
      _ = k := by rw [s]
  have pk := law.2 k 1 ⟨d,rfl⟩
  rw [e,mo] at pk
  have id1 : (1:K)+1=1 := by
    calc
      _ = k*q k 1 + k*q k 1 := by rw [pk]
      _ = 1 := by rw [←rd,kk,pk]
  have idem : ∀ x : K, x+x=x := by
    intro x
    have u := congrArg (fun z => x*z) id1
    change x*(1+1)=x*1 at u
    rwa [dist,mo] at u
  have absb : ∀ x y : K, Below x y → x+y=y := by
    rintro x y ⟨c,rfl⟩
    rw [←asAdd,idem]
  have mx : ∀ x : K, x+1=1 := by
    intro x
    obtain ⟨c,t⟩ := top x
    exact absb _ _ ⟨1+c,by rw [←asAdd,plus x 1,t]⟩
  refine ⟨mx,?_⟩
  intro a
  have t := law.2 a a ⟨0,az a⟩
  rw [e] at t
  have m : ∀ x y : K, x*y+x=x := by
    intro x y
    calc
      _ = x*(y+1) := by rw [dist,mo]
      _ = x := by rw [mx,mo]
  exact (m (a*a) (q a a)).symm.trans
    ((congrArg (fun z => z+a*a) t).trans ((plus _ _).trans (m a a)))

theorem converse (top : ∀ a : K, a+1=1) (idem : ∀ a : K, a*a=a) :
    Poly (fun a b : K => a*b) ∧ Budget (fun a b : K => a*b) := by
  refine ⟨.mul .left .right,zm,?_⟩
  rintro a b ⟨c,rfl⟩
  change (b+c)*b=b
  rw [rd,idem,plus b (c*b),times c b]
  calc
    _ = b * (c+1) := by rw [dist,mo]
    _ = b := by rw [top,mo]

-- A row-wise uniqueness proof. I and J contain all rows. The list xs denotes
-- the non-repeated left fibre of i with i displayed as the head, ys the right.
def Sub (a b : K) := a+b=b
theorem subTrans {x y z : K} (h : Sub x y) (k : Sub y z) : Sub x z := by
  unfold Sub at *
  calc
    _ = x+(y+z) := by rw [k]
    _ = z := by rw [←asAdd,h,k]

theorem subAnti {x y : K} (h : Sub x y) (k : Sub y x) : x=y :=
  (Eq.symm k).trans ((plus _ _).trans h)

theorem productLeft (top : ∀ a : K, a+1=1) (x y : K) : Sub (x*y) x := by
  unfold Sub
  calc
    _ = x*(y+1) := by rw [dist,mo]
    _ = x := by rw [top,mo]

theorem greatest (idem : ∀ a : K, a*a=a) {x y z : K}
    (l : Sub z x) (r : Sub z y) : Sub z (x*y) := by
  unfold Sub at *
  have h : z+z*y=z*y := by
    have e := congrArg (fun u => z*u) r
    change z*(z+y)=z*y at e
    rwa [dist,idem] at e
  have k : z*y+x*y=x*y := by rw [←rd,l]
  exact subTrans h k

variable {I J : Type}
def total (v : I → K) : List I → K
  | [] => 0
  | i::xs => v i + total v xs

theorem total_mul (v : I → K) (x : K) (ys : List I) :
    total (fun j => x*v j) ys = x * total v ys := by
  induction ys with
  | nil => exact (mz x).symm
  | cons j ys h => simp only [total,h,dist]

theorem total_zero (v : I → K) (xs : List I) (h : ∀ j ∈ xs, v j = 0) :
    total v xs = 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [total,h j (List.mem_cons_self ..),za]
    exact ih (fun k hk => h k (List.mem_cons_of_mem j hk))

-- P4 is required only for tests with left input supported at i and the
-- right input zero off the corresponding fibre.
theorem unique_row [DecidableEq I] [DecidableEq J]
    (top : ∀ a : K, a+1=1) (idem : ∀ a : K, a*a=a)
    (F : (I → K) → (J → K) → I → K) (i : I) (xs : List I) (ys : List J)
    (fresh : i ∉ xs)
    (mono : ∀ l r l' r', (∀ j, Sub (l j) (l' j)) → (∀ j, Sub (r j) (r' j)) →
      Sub (F l r i) (F l' r' i))
    (p2 : ∀ l r j, Sub (F l r j) (l j))
    (p3 : ∀ l r, Sub (total (F l r) (i::xs)) (total r ys))
    (p4 : ∀ l r, (∀ j, j ≠ i → l j = 0) → (∀ j, j ∉ ys → r j = 0) →
      Sub (total r ys) (l i) → total (F l r) (i::xs) = total r ys)
    (l : I → K) (r : J → K) : F l r i = l i * total r ys := by
  have refl : ∀ x : K, Sub x x := fun x => by
    have e := productLeft top x x
    rwa [idem] at e
  have upper : Sub (F l r i) (total r ys) := by
    apply subTrans _ (p3 l r)
    change F l r i + (F l r i + total (F l r) xs) = _
    rw [←asAdd, show F l r i + F l r i = F l r i from refl _]
    rfl
  apply subAnti (greatest idem (p2 l r i) upper)
  let u := fun j => if j=i then l i else 0
  let v := fun j => if j ∈ ys then l i*r j else 0
  have left : ∀ j, j ≠ i → u j=0 := fun j ne => if_neg ne
  have right : ∀ j, j ∉ ys → v j=0 := fun j ne => if_neg ne
  have eq : total v ys = l i * total r ys := by
    rw [←total_mul]
    suffices ∀ zs : List J, (∀ j ∈ zs, j ∈ ys) →
        total v zs = total (fun j => l i*r j) zs from this ys (fun _ h => h)
    intro zs
    induction zs with
    | nil => exact fun _ => rfl
    | cons j zs ih =>
      intro sub
      rw [total,total,ih (fun k h => sub k (List.mem_cons_of_mem j h))]
      exact congrArg (· + _) (show v j = l i*r j from if_pos (sub j (List.mem_cons_self ..)))
  have empty : total (F u v) xs=0 := by
    apply total_zero
    intro j mem
    have ne : j ≠ i := fun e => fresh (e ▸ mem)
    have h := p2 u v j
    unfold Sub at h
    rwa [left j ne,az] at h
  have e := p4 u v left right (by rw [eq,show u i = l i from if_pos rfl]; exact productLeft top _ _)
  rw [total,empty,az,eq] at e
  rw [←e]
  apply mono
  · intro j
    by_cases c : j=i
    · subst j; rw [show u i=l i from if_pos rfl]; exact refl _
    · rw [left j c]; exact za _
  · intro j
    by_cases c : j ∈ ys
    · rw [show v j=l i*r j from if_pos c,times]; exact productLeft top _ _
    · rw [right j c]; exact za _
end Foundations.Polynomial
