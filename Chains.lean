import Support

/-! Finite Łukasiewicz chains. A support test may occur at any node of a term.
    Numerical levels are distinct from semiring numerals: the unit has level n. -/
set_option autoImplicit false
namespace Foundations.Chains
open Foundations.Polynomial Foundations.Support

structure Chain (n : Nat) where
  val : Nat
  bound : val ≤ n
  deriving DecidableEq

variable {n : Nat}

theorem ext {x y : Chain n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : OfNat (Chain n) 0 := ⟨⟨0, Nat.zero_le n⟩⟩
instance : OfNat (Chain n) 1 := ⟨⟨n, Nat.le_refl n⟩⟩
instance : Add (Chain n) := ⟨fun a b => ⟨max a.val b.val, Nat.max_le.mpr ⟨a.bound,b.bound⟩⟩⟩
instance : Mul (Chain n) := ⟨fun a b =>
  ⟨a.val+b.val-n, by have := a.bound; have := b.bound; omega⟩⟩

@[simp]
theorem zero_val : (0 : Chain n).val = 0 := rfl
@[simp]
theorem one_val : (1 : Chain n).val = n := rfl
@[simp]
theorem add_val (a b : Chain n) : (a+b).val = max a.val b.val := rfl
@[simp]
theorem mul_val (a b : Chain n) : (a*b).val = a.val+b.val-n := rfl

instance chainRig : Rig (Chain n) where
  plus a b := by apply ext; simp only [add_val]; omega
  times a b := by apply ext; simp only [mul_val]; omega
  asAdd a b c := by apply ext; simp only [add_val]; omega
  asMul a b c := by
    have ha := a.bound
    have hc := c.bound
    apply ext
    simp only [mul_val]
    omega
  az a := by apply ext; simp only [add_val, zero_val]; omega
  mo a := by apply ext; simp only [mul_val, one_val]; omega
  mz a := by have := a.bound; apply ext; simp only [mul_val, zero_val]; omega
  dist a b c := by apply ext; simp only [mul_val, add_val]; omega

theorem below_iff (x y : Chain n) : Below x y ↔ x.val ≤ y.val := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [add_val]
    omega
  · intro h
    exact ⟨y, ext (Nat.max_eq_right h)⟩

theorem ordered (n : Nat) : Ordered (Chain n) := by
  intro a b h k
  exact ext (Nat.le_antisymm ((below_iff a b).mp h) ((below_iff b a).mp k))

theorem top (n : Nat) : Top (Chain n) := fun a => ext (Nat.max_eq_right a.bound)

theorem unit_ne (h : 0 < n) : (1 : Chain n) ≠ 0 := by
  intro e
  exact (Nat.ne_of_gt h) (congrArg Chain.val e)

theorem nz (x : Chain n) : x ≠ 0 ↔ 0 < x.val := by
  constructor
  · intro h
    exact Nat.pos_of_ne_zero (fun e => h (ext e))
  · intro h e
    exact (Nat.ne_of_gt h) (congrArg Chain.val e)

def level (n k : Nat) : Chain n := ⟨min k n, by omega⟩
@[simp]
theorem level_val (n k : Nat) : (level n k).val = min k n := rfl

def levels (n : Nat) : Nat → List (Chain n)
  | 0 => [0]
  | k+1 => level n (k+1) :: levels n k

theorem levels_cover (x : Chain n) (k : Nat) (h : x.val ≤ k) : x ∈ levels n k := by
  induction k with
  | zero =>
    have e : x = 0 := ext (by rw [zero_val]; omega)
    rw [e]
    exact List.mem_cons_self ..
  | succ k ih =>
    apply List.mem_cons.mpr
    by_cases hk : x.val ≤ k
    · exact .inr (ih hk)
    · left
      have := x.bound
      apply ext
      rw [level_val]
      omega

theorem square_iff (x : Chain n) : x*x = x ↔ x.val=0 ∨ x.val=n := by
  have := x.bound
  constructor
  · intro h
    have e := congrArg Chain.val h
    rw [mul_val] at e
    omega
  · intro h
    apply ext
    rw [mul_val]
    omega

theorem shape_iff : Shape (Chain n) ↔ n ≤ 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    let x := level n (n-1)
    have hx : x.val=n-1 := by dsimp [x, level]; omega
    rcases h.2 x with e | ⟨e,_⟩
    · have := (square_iff x).mp e
      omega
    · have eq := congrArg Chain.val e
      rw [mul_val,zero_val] at eq
      omega
  · intro hn
    refine ⟨top n, ?_⟩
    intro x
    by_cases h : x.val=0 ∨ x.val=n
    · exact Or.inl ((square_iff x).mpr h)
    · have := x.bound
      right
      constructor
      · apply ext
        rw [mul_val,zero_val]
        omega
      · intro b hb
        rw [below_iff]
        have := (nz b).mp hb
        omega

theorem face_iff :
    (∃ p : Chain n → Chain n → Chain n, Poly p ∧ Face p) ↔ n ≤ 2 := by
  by_cases h : 0 < n
  · exact (classification (ordered n) (unit_ne h)).trans shape_iff
  · refine ⟨fun _ => by omega,fun _ => ⟨_,.left, ?_⟩⟩
    have z : ∀ a : Chain n, a ≠ 0 → False := by
      intro a ha
      have := a.bound
      have := (nz a).mp ha
      omega
    exact ⟨fun a _ ha => (z a ha).elim, fun a _ ha => (z a ha).elim,
      fun a _ ha => (z a ha).elim⟩

/-- Terms use only the two arguments, coefficients, addition, multiplication and
    the unary test for nonzero values. The test may inspect a computed value. -/
inductive Term (n : Nat) where
  | left
  | right
  | coeff (a : Chain n)
  | add (p q : Term n)
  | mul (p q : Term n)
  | supp (p : Term n)

def delta (a : Chain n) : Chain n := if a=0 then 0 else 1

def Term.eval : Term n → Chain n → Chain n → Chain n
  | .left, x, _ => x
  | .right, _, y => y
  | .coeff a, _, _ => a
  | .add p q, x, y => p.eval x y + q.eval x y
  | .mul p q, x, y => p.eval x y * q.eval x y
  | .supp p, x, y => delta (p.eval x y)

/-- Zero-based k labels the threshold k+1. -/
def test (k : Nat) (p : Term n) : Term n :=
  .supp (.mul (.coeff (level n (n-k))) p)

theorem test_eval (k : Nat) (p : Term n) (x y : Chain n) :
    (test k p).eval x y = if k < (p.eval x y).val then 1 else 0 := by
  have e : level n (n-k) * p.eval x y ≠ 0 ↔ k < (p.eval x y).val := by
    rw [nz,mul_val,level_val]
    have := (p.eval x y).bound
    omega
  simp only [test,Term.eval,delta]
  by_cases h : k < (p.eval x y).val
  · rw [if_neg (e.mpr h),if_pos h]
  · have eq := Classical.byContradiction (fun ne => h (e.mp ne))
    rw [if_pos eq,if_neg h]

def step (n k : Nat) : Term n :=
  .mul (.coeff (level n (k+1))) (.mul (test k .left) (test k .right))

theorem step_eval (k : Nat) (x y : Chain n) :
    (step n k).eval x y =
      if k < min x.val y.val then level n (k+1) else 0 := by
  unfold step
  rw [Term.eval,Term.eval,Term.eval,test_eval,test_eval,Term.eval,Term.eval]
  by_cases h : k < x.val
  · by_cases g : k < y.val
    · rw [if_pos h,if_pos g,if_pos (by omega),Rig.mo,Rig.mo]
    · rw [if_pos h,if_neg g,if_neg (by omega),Rig.mz,Rig.mz]
  · rw [if_neg h,if_neg (by omega : ¬ k < min x.val y.val),zm,Rig.mz]

def upto (n : Nat) : Nat → Term n
  | 0 => .coeff 0
  | k+1 => .add (upto n k) (step n k)

theorem upto_val (k : Nat) (x y : Chain n) :
    ((upto n k).eval x y).val = min k (min x.val y.val) := by
  induction k with
  | zero => simp only [upto,Term.eval,zero_val]; omega
  | succ k ih =>
    rw [upto,Term.eval,add_val,ih,step_eval]
    have := x.bound
    split
    · rw [level_val]
      omega
    · rw [zero_val]
      omega

def meet (x y : Chain n) : Chain n :=
  ⟨min x.val y.val, by have := x.bound; omega⟩

def meetTerm (n : Nat) : Term n := upto n n

theorem meet_eval (x y : Chain n) : (meetTerm n).eval x y = meet x y := by
  apply ext
  rw [meetTerm,upto_val]
  have := x.bound
  dsimp only [meet]
  omega

theorem meet_glb (x y z : Chain n) :
    Below z (meet x y) ↔ Below z x ∧ Below z y := by
  simp only [below_iff,meet]
  omega

theorem meet_face (n : Nat) : Face (meet (n:=n)) := by
  constructor
  · intro x y _ _
    rw [below_iff]
    dsimp [meet]
    omega
  · intro x y _ _
    rw [below_iff]
    dsimp [meet]
    omega
  · intro x y _ _ h
    rw [below_iff] at h
    exact ext (Nat.min_eq_right h)

/-- With just 0 and 1 as coefficients, even nested support cannot define meet
    once the chain has an intermediate value. Here 1 denotes the unit. -/
def Endpoints : Term n → Prop
  | .left | .right => True
  | .coeff x => x = 0 ∨ x = 1
  | .add p q | .mul p q => Endpoints p ∧ Endpoints q
  | .supp p => Endpoints p

/-- Values at (a,a), (1,a), (a,1) for a of numerical level one. -/
def Pattern (n s l r : Nat) : Prop :=
  s ≤ l ∧ s ≤ r ∧ (s = 0 ∨ l = n ∨ r = n) ∧ (s ≤ 1 ∨ s = n)

theorem delta_val (x : Chain n) :
    (delta x).val = if x.val = 0 then 0 else n := by
  by_cases h : x=0
  · rw [delta,if_pos h,h,zero_val,if_pos rfl]
  · rw [delta,if_neg h,one_val,if_neg (Nat.ne_of_gt ((nz x).mp h))]

theorem pattern_of_endpoints (hn : 2 ≤ n) (a : Chain n) (ha : a.val=1)
    (t : Term n) (h : Endpoints t) :
    Pattern n (t.eval a a).val (t.eval 1 a).val (t.eval a 1).val := by
  induction t with
  | left | right =>
    simp [Term.eval,one_val,ha,Pattern]
    omega
  | coeff x =>
    change x=0 ∨ x=1 at h
    rcases h with rfl | rfl <;> simp [Term.eval,Pattern]
  | add p q ih jh =>
    have i := ih h.1
    have j := jh h.2
    have bl := (p.eval 1 a).bound
    have br := (p.eval a 1).bound
    have cl := (q.eval 1 a).bound
    have cr := (q.eval a 1).bound
    simp only [Term.eval,add_val,Pattern] at i j ⊢
    omega
  | mul p q ih jh =>
    have i := ih h.1
    have j := jh h.2
    have bl := (p.eval 1 a).bound
    have br := (p.eval a 1).bound
    have cl := (q.eval 1 a).bound
    have cr := (q.eval a 1).bound
    simp only [Term.eval,mul_val,Pattern] at i j ⊢
    omega
  | supp p ih =>
    have i := ih h
    simp only [Term.eval,delta_val,Pattern] at i ⊢
    split <;> split <;> split <;> omega

theorem endpoints_bound {t : Term n} (h : Endpoints t) (law : Face t.eval) : n ≤ 1 := by
  apply Classical.byContradiction
  intro bad
  let a := level n 1
  have ha : a.val=1 := by dsimp [a,level]; omega
  have u : a ≠ 0 := (nz a).mpr (by omega)
  have v : (1 : Chain n) ≠ 0 := unit_ne (by omega)
  have e := law.full a a u u (self a)
  have x := (below_iff _ _).mp (law.right 1 a v u)
  have y := (below_iff _ _).mp (law.left a 1 u v)
  have m := pattern_of_endpoints (by omega) a ha t h
  rw [e,ha] at m
  unfold Pattern at m
  omega

theorem endpoints_iff : (∃ t : Term n, Endpoints t ∧ t.eval = meet) ↔ n ≤ 1 := by
  constructor
  · rintro ⟨t,h,e⟩
    exact endpoints_bound h (e.symm ▸ meet_face n)
  · intro hn
    refine ⟨.mul .left .right,⟨trivial,trivial⟩,?_⟩
    funext x y
    have := x.bound
    have := y.bound
    apply ext
    simp only [Term.eval,mul_val,meet]
    omega

theorem meet_polynomial_iff : Poly (meet (n:=n)) ↔ n ≤ 1 := by
  constructor
  · intro hp
    have h := rigidity hp ⟨fun b => ext (by simp [meet]), by
      intro x y e
      exact ext (Nat.min_eq_right ((below_iff y x).mp e))⟩
    have := (square_iff (level n 1)).mp (h.2 _)
    rw [level_val] at this
    omega
  · intro h
    have e : meet (n:=n) = fun x y => x*y := by
      funext x y
      have := x.bound
      have := y.bound
      apply ext
      rw [mul_val]
      dsimp only [meet]
      omega
    rw [e]
    exact .mul .left .right

/-- Only the two raw inputs may be inspected for nonzero values. -/
inductive Raw : Term n → Prop where
  | left : Raw .left
  | right : Raw .right
  | coeff (a : Chain n) : Raw (.coeff a)
  | add {p q : Term n} : Raw p → Raw q → Raw (.add p q)
  | mul {p q : Term n} : Raw p → Raw q → Raw (.mul p q)
  | suppLeft : Raw (.supp .left)
  | suppRight : Raw (.supp .right)

theorem Raw.polynomial {t : Term n} (ht : Raw t) :
    ∃ p : Chain n → Chain n → Chain n, Poly p ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → t.eval x y = p x y := by
  induction ht with
  | left => exact ⟨_,.left,fun _ _ _ _ => rfl⟩
  | right => exact ⟨_,.right,fun _ _ _ _ => rfl⟩
  | coeff c => exact ⟨_,.coeff c,fun _ _ _ _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨_,a,i⟩ := ih
    obtain ⟨_,b,j⟩ := jh
    exact ⟨_,.add a b,fun x y u v => by
      dsimp only [Term.eval]
      rw [i x y u v,j x y u v]⟩
  | mul _ _ ih jh =>
    obtain ⟨_,a,i⟩ := ih
    obtain ⟨_,b,j⟩ := jh
    exact ⟨_,.mul a b,fun x y u v => by
      dsimp only [Term.eval]
      rw [i x y u v,j x y u v]⟩
  | suppLeft => exact ⟨_,.coeff 1,fun _ _ h _ => if_neg h⟩
  | suppRight => exact ⟨_,.coeff 1,fun _ _ _ h => if_neg h⟩

theorem Raw.face_bound {t : Term n} (ht : Raw t) (law : Face t.eval) : n ≤ 2 := by
  obtain ⟨p,hp,e⟩ := ht.polynomial
  apply face_iff.mp
  refine ⟨p,hp,?_⟩
  constructor
  · intro x y u v
    rw [←e x y u v]
    exact law.left x y u v
  · intro x y u v
    rw [←e x y u v]
    exact law.right x y u v
  · intro x y u v h
    rw [←e x y u v]
    exact law.full x y u v h

def rawTerm (n : Nat) : Term n :=
  .add (.mul .left .right) (.mul (.coeff (level n 1)) (.mul (.supp .left) (.supp .right)))

theorem raw_eval (hn : n ≤ 2) (x y : Chain n) : (rawTerm n).eval x y = meet x y := by
  by_cases u : x=0
  · subst x
    have h : delta (0 : Chain n)=0 := if_pos rfl
    change 0*y + level n 1 * (delta 0 * delta y) = meet 0 y
    rw [h,zm,zm,Rig.mz,Rig.az]
    apply ext
    simp [meet]
  by_cases v : y=0
  · subst y
    have h : delta (0 : Chain n)=0 := if_pos rfl
    change x*0 + level n 1 * (delta x * delta 0) = meet x 0
    rw [h,Rig.mz,Rig.mz,Rig.mz,Rig.az]
    apply ext
    simp [meet]
  simp only [rawTerm,Term.eval,delta,if_neg u,if_neg v,Rig.mo]
  have a := (nz x).mp u
  have b := (nz y).mp v
  have hx := x.bound
  have hy := y.bound
  apply ext
  simp only [add_val,mul_val,level_val,meet]
  omega

theorem raw_iff : (∃ t : Term n, Raw t ∧ t.eval=meet) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨t,h,e⟩
    exact h.face_bound (e.symm ▸ meet_face n)
  · intro hn
    exact ⟨rawTerm n, .add (.mul .left .right)
      (.mul (.coeff _) (.mul .suppLeft .suppRight)), funext fun x => funext (raw_eval hn x)⟩

-- Fibrewise form of the four laws. The list may be empty.
variable {I : Type}

theorem meet_sum (v : I → Chain n) (xs : List I) (b : Chain n) :
    total (fun i => meet (v i) b) xs = meet (total v xs) b := by
  induction xs with
  | nil =>
    apply ext
    simp [meet,total]
  | cons x xs ih =>
    rw [total,total,ih]
    apply ext
    simp only [add_val,meet]
    omega

theorem row_le (v : I → Chain n) (xs : List I) (i : I) (mem : i ∈ xs) :
    (v i).val ≤ (total v xs).val := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [total,add_val]
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := ih m
      omega

theorem fibre_laws (v : I → Chain n) (xs : List I) (b : Chain n) :
    (total v xs=b → ∀ i ∈ xs, (meetTerm n).eval (v i) b=v i) ∧
    (∀ i, Below ((meetTerm n).eval (v i) b) (v i)) ∧
    Below (total (fun i => (meetTerm n).eval (v i) b) xs) b ∧
    (Below b (total v xs) → total (fun i => (meetTerm n).eval (v i) b) xs=b) := by
  simp only [meet_eval,meet_sum,below_iff]
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl i hi
    exact ext (Nat.min_eq_left (row_le v xs i hi))
  · intro i
    dsimp only [meet]
    omega
  · dsimp only [meet]
    omega
  · intro h
    exact ext (Nat.min_eq_right h)

/-- Naming the level just below the unit suffices to express every coefficient. -/
def OneExtra : Term n → Prop
  | .left | .right => True
  | .coeff x => x=1 ∨ x=level n (n-1)
  | .add p q | .mul p q => OneExtra p ∧ OneExtra q
  | .supp p => OneExtra p

def power (n : Nat) : Nat → Term n
  | 0 => .coeff 1
  | k+1 => .mul (.coeff (level n (n-1))) (power n k)

theorem power_val (k : Nat) (x y : Chain n) :
    ((power n k).eval x y).val=n-k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [power,Term.eval,mul_val,level_val,ih]
    omega

theorem power_one_extra (n k : Nat) : OneExtra (power n k) := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => exact ⟨.inr rfl,ih⟩

def reduceCoeffs : Term n → Term n
  | .left => .left
  | .right => .right
  | .coeff c => power n (n-c.val)
  | .add p q => .add (reduceCoeffs p) (reduceCoeffs q)
  | .mul p q => .mul (reduceCoeffs p) (reduceCoeffs q)
  | .supp p => .supp (reduceCoeffs p)

theorem reduced (t : Term n) : OneExtra (reduceCoeffs t) := by
  induction t with
  | left | right => exact trivial
  | coeff c => exact power_one_extra _ _
  | add _ _ i j | mul _ _ i j => exact ⟨i,j⟩
  | supp _ i => exact i

theorem reduce_eval (t : Term n) (x y : Chain n) :
    (reduceCoeffs t).eval x y = t.eval x y := by
  induction t with
  | left | right => rfl
  | coeff c =>
    apply ext
    have := c.bound
    rw [reduceCoeffs,power_val,Term.eval]
    omega
  | add p q i j | mul p q i j => simp only [reduceCoeffs,Term.eval,i,j]
  | supp p i => simp only [reduceCoeffs,Term.eval,i]

theorem one_extra_suffices (n : Nat) : ∃ t : Term n, OneExtra t ∧ t.eval = meet := by
  exact ⟨reduceCoeffs (meetTerm n), reduced _, funext fun x => funext fun y =>
    (reduce_eval (meetTerm n) x y).trans (meet_eval x y)⟩

end Foundations.Chains
