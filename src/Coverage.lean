import Support
import Agency
set_option autoImplicit false
namespace Foundations.Coverage
open Foundations.Polynomial
open Foundations.Polynomial.Rig
open Foundations.Support
variable {K : Type} [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
variable {I J : Type}
local infix:50 " ≼ " => Below

abbrev Matrix (I J K : Type) := I → J → K
abbrev Proc (K : Type) := {I J : Type} → List I → List J → Matrix I J K → Matrix I J K
def mass (xs : List I) (c : Matrix I J K) (j : J) := total (fun i => c i j) xs

-- Weighted D4* on one source joint block and one target moment.
def Covers (xs : List I) (r : Matrix I J K) :=
  ∀ (i : I) (j z : J), r i j ≼ mass xs r z

def Included (r c : Matrix I J K) := ∀ i j, r i j ≼ c i j
def Correct (f : Proc K) : Prop :=
  ∀ {I J : Type} (xs : List I) (ys : List J), (∀ i, i ∈ xs) → (∀ j, j ∈ ys) →
    ∀ c : Matrix I J K, Included (f xs ys c) c ∧ Covers xs (f xs ys c) ∧
      ∀ r, Included r c → Covers xs r → Included r (f xs ys c)

theorem total_le {r c : I → K} (xs : List I) (e : ∀ i, r i ≼ c i) :
    total r xs ≼ total c xs := by
  induction xs with
  | nil => exact self _
  | cons i xs h => exact sumLe (e i) h

theorem total_bound (t : Top K) (xs : List I) {r : I → K} {u : K}
    (e : ∀ i, r i ≼ u) : total r xs ≼ u := by
  induction xs with
  | nil => exact le0 _
  | cons i xs h => exact joinLe t (e i) h

theorem total_part (r : I → K) (xs : List I) (i : I) (h : i ∈ xs) :
    r i ≼ total r xs := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rcases List.mem_cons.mp h with e|m
    · subst i;exact part _ _
    · refine Support.next (ih m) ?_
      rw [total,plus];exact part _ _

theorem flat (o : Ordered K) (t : Top K) (xs : List I) (all : ∀ i, i ∈ xs)
    (r : Matrix I J K) : Covers xs r ↔ ∀ j k, mass xs r j=mass xs r k := by
  constructor
  · intro h j k
    exact o _ _ (total_bound t _ (fun i => h i j k)) (total_bound t _ (fun i => h i k j))
  · intro h i j k
    rw [h k j]
    exact total_part (fun x => r x j) xs i (all i)

section
variable [DecidableEq K] {d : K}
def cap (d : K) (xs : List I) (c : Matrix I J K) : List J → K
  | [] => 1
  | j::js => gate d (mass xs c j) (cap d xs c js)

def trim (d : K) : Proc K :=
  fun xs ys c i j => gate d (c i j) (cap d xs c ys)

theorem bounded (t : Top K) (fl : Floor d) (c : Matrix I J K)
    (xs : List I) (ys : List J) (j : J) (h : j ∈ ys) :
    cap d xs c ys ≼ mass xs c j := by
  induction ys with
  | nil => contradiction
  | cons k ks ih =>
    rw [cap]
    rcases List.mem_cons.mp h with e | m
    · subst j; exact gateLeft t fl _ _
    · rw [gateComm]
      exact Support.next (gateLeft t fl _ _) (ih m)

theorem cap_greatest (o : Ordered K) (t : Top K) (fl : Floor d)
    (c : Matrix I J K) (xs : List I) (ys : List J)
    (x : K) (e : ∀ j, x ≼ mass xs c j) : x ≼ cap d xs c ys := by
  induction ys with
  | nil => exact ⟨1,t _⟩
  | cons k ks ih => exact lowerBound t fl o (e k) ih

theorem trim_mass (o : Ordered K) (t : Top K) (fl : Floor d)
    (c : Matrix I J K) (xs : List I) (ys : List J) (j : J) (mem : j ∈ ys) :
    mass xs (trim d xs ys c) j=cap d xs c ys := by
  unfold mass trim
  rw [projection t o]
  exact gateFull t fl o _ _ (bounded t fl c xs ys j mem)

theorem trim_correct (o : Ordered K) (t : Top K) (fl : Floor d) :
    Correct (trim d) := by
  intro I J xs ys full all c
  refine ⟨fun i j => gateLeft t fl _ _,?_,?_⟩
  · apply (flat o t xs full _).mpr
    intro j k
    rw [trim_mass o t fl _ _ _ j (all j),trim_mass o t fl _ _ _ k (all k)]
  · intro r below cover i j
    refine lowerBound t fl o (below i j) (cap_greatest o t fl _ _ _ _ ?_)
    intro k
    exact Support.next (cover i j k) (total_le xs fun v => below v k)
end

def oneRow (a b : K) : Matrix Unit Bool K := fun _ j => if j then b else a
def probe (f : Proc K) (a b : K) := f [()] [false,true] (oneRow a b) () false

theorem probe_meet (f : Proc K) (h : Correct f) (a b : K) :
    probe f a b ≼ a ∧ probe f a b ≼ b ∧
    ∀ z : K, z ≼ a → z ≼ b → z ≼ probe f a b := by
  obtain ⟨l,cv,mx⟩ := h [()] [false,true] (by simp) (by intro j;cases j <;> simp) (oneRow a b)
  refine ⟨l () false,?_,?_⟩
  · have v := cv () false true
    simp only [mass,total,az] at v
    exact Support.next v (l () true)
  · intro z x y
    apply mx (fun _ _ => z) _ _ () false
    · intro _ j
      cases j
      · exact x
      · exact y
    · intro _ _ _
      simp only [mass,total,az]
      exact self _

-- Restrictions on the scalar shadow of an arbitrary greatest-edge algorithm.
theorem probeFace (o : Ordered K) (f : Proc K) (h : Correct f) :
    Face (probe f) := by
  exact ⟨fun a b _ _ => (probe_meet f h a b).1,fun a b _ _ => (probe_meet f h a b).2.1,
    fun a b _ _ e => o _ _ (probe_meet f h a b).2.1 ((probe_meet f h a b).2.2 b e (self _))⟩

theorem probeBudget (o : Ordered K) (f : Proc K) (h : Correct f) :
    Budget (probe f) :=
  ⟨fun a => o _ _ (probe_meet f h 0 a).1 (le0 _),
   fun a b e => o _ _ (probe_meet f h a b).2.1 ((probe_meet f h a b).2.2 b e (self _))⟩

-- Every coordinate must be polynomial after any polynomial binary substitution.
-- Identity variables in the probe suffice for the converse.
def Algebraic (f : Proc K) :=
  ∀ {I J : Type} (xs : List I) (ys : List J) (c : K → K → Matrix I J K),
    (∀ i j, Poly (fun a b => c a b i j)) →
    ∀ i j, Poly (fun a b => f xs ys (c a b) i j)

def Fixed (c : K → K → Matrix I J K) :=
  ∀ i j a b u v, a ≠ 0 → b ≠ 0 → u ≠ 0 → v ≠ 0 →
    (c a b i j = 0 ↔ c u v i j = 0)

def Matches (p : K → K → K) :=
  ∃ q, Poly q ∧ ∀ a b, a ≠ 0 → b ≠ 0 → p a b=q a b

def Piecewise (f : Proc K) :=
  ∀ {I J : Type} (xs : List I) (ys : List J) (c : K → K → Matrix I J K),
    (∀ i j, Poly (fun a b => c a b i j)) → Fixed c →
    ∀ i j, Matches (fun a b => f xs ys (c a b) i j)

theorem variableRows : ∀ i j, Poly (fun a b : K => oneRow a b i j) := by
  intro i j
  cases j
  · exact .left
  · exact .right

theorem pureNec (o : Ordered K) (f : Proc K) (h : Correct f) (p : Algebraic f) :
    Top K ∧ ∀ a : K, a*a=a :=
  rigidity (p [()] [false,true] oneRow variableRows () false) (probeBudget o f h)

theorem faceNec (o : Ordered K) (unit : (1:K) ≠ 0) (f : Proc K)
    (h : Correct f) (p : Piecewise f) : Shape K := by
  have fixed : Fixed (oneRow (K:=K)) := by
    intro i j a b u v na nb nu nv
    cases j <;> simp [oneRow,na,nb,nu,nv]
  obtain ⟨q,hq,e⟩ := p [()] [false,true] oneRow variableRows fixed () false
  have d : ∀ a b : K, a ≠ 0 → b ≠ 0 → probe f a b=q a b := e
  have g := probeFace o f h
  apply necessary o unit hq
  exact ⟨fun a b na nb => d a b na nb ▸ g.left a b na nb,
    fun a b na nb => d a b na nb ▸ g.right a b na nb,
    fun a b na nb le => (d a b na nb).symm.trans (g.full a b na nb le)⟩
section
variable [DecidableEq K]
theorem zeroGate (a b : K) : gate 0 a b=a*b := by
  by_cases x : a=0
  · rw [x,zm]; simp [gate]
  by_cases y : b=0
  · rw [y,mz]; simp [gate]
  · simp [gate,x,y,az]

variable {g h : K → K → K}

theorem massPoly (c : K → K → Matrix I J K) (q : ∀ i j, Poly (fun a b => c a b i j))
    (xs : List I) (j : J) : Poly (fun a b => mass xs (c a b) j) := by
  induction xs with
  | nil => exact .coeff 0
  | cons i xs ih => exact .add (q i j) ih

theorem trimPure : Algebraic (trim (0:K)) := by
  intro I J xs ys c q i j
  simp only [trim,zeroGate]
  apply Poly.mul (q i j)
  induction ys with
  | nil => exact .coeff 1
  | cons z zs ih =>
    simp only [cap,zeroGate]
    exact .mul (massPoly c q xs z) ih

def Status (g : K → K → K) : Prop :=
  ∀ a b u v, a ≠ 0 → b ≠ 0 → u ≠ 0 → v ≠ 0 → (g a b=0 ↔ g u v=0)
def Regular (g : K → K → K) := Matches g ∧ Status g

theorem regConst (c : K) : Regular (fun _ _ => c) :=
  ⟨⟨_,.coeff c,fun _ _ _ _ => rfl⟩,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem sumZero (o : Ordered K) (a b : K) : a+b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro e
    exact ⟨o a 0 (e ▸ part a b) (le0 _),o b 0 (((plus b a).trans e) ▸ part b a) (le0 _)⟩
  · rintro ⟨rfl,rfl⟩; exact za _

theorem regAdd (o : Ordered K) (u : Regular g) (v : Regular h) :
    Regular (fun a b => g a b+h a b) := by
  obtain ⟨⟨_,gp,e⟩,sg⟩ := u
  obtain ⟨⟨_,hp,f⟩,sh⟩ := v
  refine ⟨⟨_,.add gp hp,fun a b x y => by simp only [e a b x y,f a b x y]⟩,?_⟩
  intro a b r s na nb nr ns
  rw [sumZero o,sumZero o,sg a b r s na nb nr ns,sh a b r s na nb nr ns]

theorem gateZero (o : Ordered K) {d : K} (nz : d ≠ 0) (a b : K) :
    gate d a b=0 ↔ a=0 ∨ b=0 := by
  by_cases x : a=0
  · simp [gate,x]
  by_cases y : b=0
  · simp [gate,y]
  · simp [gate,x,y,sumZero o,nz]

theorem regGate (o : Ordered K) (unit : (1:K) ≠ 0) {d : K} (nz : d ≠ 0)
    (u : Regular g) (v : Regular h) : Regular (fun a b => gate d (g a b) (h a b)) := by
  obtain ⟨⟨_,gp,e⟩,sg⟩ := u
  obtain ⟨⟨_,hp,f⟩,sh⟩ := v
  constructor
  · by_cases bad : g 1 1=0 ∨ h 1 1=0
    · refine ⟨_,.coeff 0,?_⟩
      intro a b x y
      rw [gateZero o nz,sg a b 1 1 x y unit unit,sh a b 1 1 x y unit unit]
      exact bad
    · refine ⟨_,.add (.mul gp hp) (.coeff d),?_⟩
      intro a b x y
      have l : g a b ≠ 0 := fun m => bad (.inl ((sg a b 1 1 x y unit unit).mp m))
      have r : h a b ≠ 0 := fun m => bad (.inr ((sh a b 1 1 x y unit unit).mp m))
      simp only [gate,l,r,if_false]
      rw [e a b x y,f a b x y]
  · intro a b r s na nb nr ns
    rw [gateZero o nz,gateZero o nz,sg a b r s na nb nr ns,sh a b r s na nb nr ns]

theorem piece (o : Ordered K) (unit : (1:K) ≠ 0) (d : K) : Piecewise (trim d) := by
  intro I J xs ys c q fixed i j
  by_cases nz : d=0
  · subst d
    exact ⟨_,trimPure xs ys c q i j, fun _ _ _ _ => rfl⟩
  have input : ∀ i j, Regular (fun a b => c a b i j) :=
    fun r s => ⟨⟨_,q r s,fun _ _ _ _ => rfl⟩,fixed r s⟩
  have massReg : ∀ j, Regular (fun a b => mass xs (c a b) j) := by
    intro z
    induction xs with
    | nil => exact regConst 0
    | cons k ks ih => exact regAdd o (input k z) ih
  have capReg : Regular (fun a b => cap d xs (c a b) ys) := by
    induction ys with
    | nil => exact regConst 1
    | cons z zs ih => exact regGate o unit nz (massReg z) ih
  exact (regGate o unit nz (input i j) capReg).1

theorem pure_iff (o : Ordered K) :
    (∃ f : Proc K, Correct f ∧ Algebraic f) ↔ (Top K ∧ ∀ a : K, a*a=a) := by
  constructor
  · rintro ⟨f,h,p⟩;exact pureNec o f h p
  · rintro ⟨t,e⟩
    exact ⟨trim 0,trim_correct o t ⟨fun _ _ => le0 _,fun a => .inl (e a)⟩,trimPure⟩

theorem support_iff (o : Ordered K) (unit : (1:K) ≠ 0) :
    (∃ f : Proc K, Correct f ∧ Piecewise f) ↔ Shape K := by
  constructor
  · rintro ⟨f,h,p⟩; exact faceNec o unit f h p
  · intro s
    obtain ⟨d,fl⟩ := floorExists s
    exact ⟨trim d,trim_correct o s.1 fl,piece o unit d⟩

theorem semijoin_iff_coverage (o : Ordered K) (unit : (1:K) ≠ 0) :
    (∃ p : K → K → K, Poly p ∧ Face p) ↔ (∃ f : Proc K, Correct f ∧ Piecewise f) :=
  (classification o unit).trans (support_iff o unit).symm

end
-- Recover the original (unweighted) DTDS operation at each prime threshold.
section
variable [DecidableEq K] {d t : K}
structure Prime (t : K) : Prop where
  proper : t ≠ 0
  split : ∀ a b : K, t ≼ a+b → t ≼ a ∨ t ≼ b

theorem cutTotal (o : Ordered K) (p : Prime t) (xs : List I) (r : I → K) :
    t ≼ total r xs ↔ ∃ i ∈ xs, t ≼ r i := by
  constructor
  · induction xs with
    | nil => exact fun h => False.elim (p.proper (o _ _ h (le0 _)))
    | cons x xs ih =>
      intro e
      rcases p.split _ _ e with l | g
      · exact ⟨x,List.mem_cons_self ..,l⟩
      · obtain ⟨i,h,v⟩ := ih g
        exact ⟨i,List.mem_cons_of_mem _ h,v⟩
  · rintro ⟨i,h,g⟩
    exact Support.next g (total_part r xs i h)

theorem cutTrim (o : Ordered K) (top : Top K) (fl : Floor d) (p : Prime t)
    (xs : List I) (ys : List J) (all : ∀ j, j ∈ ys) (c : Matrix I J K) (i : I) (j : J) :
    t ≼ trim d xs ys c i j ↔ t ≼ c i j ∧ ∀ z, ∃ w ∈ xs, t ≼ c w z := by
  constructor
  · intro e
    have q : t ≼ cap d xs c ys := by
      apply Support.next e
      unfold trim
      rw [gateComm]
      exact gateLeft top fl _ _
    exact ⟨Support.next e (gateLeft top fl _ _),fun z => (cutTotal o p xs _).mp
      (Support.next q (bounded top fl c xs ys z (all z)))⟩
  · rintro ⟨l,g⟩
    exact lowerBound top fl o l (cap_greatest o top fl _ _ _ _ fun z =>
      (cutTotal o p xs _).mpr (g z))

theorem cut_D4 {S : Type} (o : Ordered K) (top : Top K) (fl : Floor d) (p : Prime t)
    (c : Agency.Cells S) (r : S → S → K) (x y : S) (xs ys : List S)
    (row : ∀ w, w ∈ xs ↔ c.joint x w) (col : ∀ z, z ∈ ys ↔ c.same y z) :
    t ≼ trim d xs ys r x y ↔ c.MaxEdge (fun a b => t ≼ r a b) x y := by
  constructor
  · intro e
    have q : t ≼ cap d xs r ys := by
      apply Support.next e
      unfold trim
      rw [gateComm]
      exact gateLeft top fl _ _
    refine ⟨Support.next e (gateLeft top fl _ _),?_⟩
    intro z h
    obtain ⟨w,m,v⟩ := (cutTotal o p xs (fun i => r i z)).mp
      (Support.next q (bounded top fl r xs ys z ((col z).mpr h)))
    exact ⟨w,(row w).mp m,v⟩
  · rintro ⟨l,g⟩
    apply lowerBound top fl o l
    suffices ∀ zs : List S, (∀ z ∈ zs, c.same y z) → t ≼ cap d xs r zs from
      this ys (fun z m => (col z).mp m)
    intro zs
    induction zs with
    | nil => exact fun _ => ⟨1,top _⟩
    | cons z zs ih =>
      intro good
      obtain ⟨w,j,v⟩ := g z (good z (List.mem_cons_self ..))
      exact lowerBound top fl o ((cutTotal o p xs (fun i => r i z)).mpr
        ⟨w,(row w).mpr j,v⟩) (ih fun a e => good a (List.mem_cons_of_mem z e))

end
end Foundations.Coverage
