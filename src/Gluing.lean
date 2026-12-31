/- Local consistency, running intersection, and ordered multiset semijoins. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Foundations.Gluing

variable {V A : Type}

/-- Values outside the declared scope are immaterial. -/
structure Patch (V A : Type) where
  uses : V → Bool
  ok : (V → A) → Prop
  respect : ∀ x y, (∀ i, uses i = true → x i = y i) → ok x → ok y

variable {r p q : Patch V A} {xs : List (Patch V A)} {x y : V → A}

def On (p : Patch V A) (x y : V → A) :=
  ∀ i, p.uses i = true → x i = y i

def Fits (p q : Patch V A) (x y : V → A) :=
  ∀ i, p.uses i = true → q.uses i = true → x i = y i

def MatchRow (p q : Patch V A) (x : V → A) :=
  ∃ y, q.ok y ∧ Fits p q x y

def Supports (p q : Patch V A) := ∀ x, p.ok x → MatchRow p q x
def Compatible (p q : Patch V A) := Supports p q ∧ Supports q p
def Joint (xs : List (Patch V A)) (x : V → A) := ∀ p, p ∈ xs → p.ok x
def Lossless (xs : List (Patch V A)) :=
  ∀ p, p ∈ xs → ∀ x, p.ok x → ∃ z, Joint xs z ∧ On p x z

/-- The old parent p contains every variable shared by q and the old family. -/
def Covers (xs : List (Patch V A)) (p q : Patch V A) :=
  ∀ r, r ∈ xs → ∀ i, r.uses i = true → q.uses i = true → p.uses i = true

inductive Plan (edge : Patch V A → Patch V A → Prop) : List (Patch V A) → Prop
  | root (p) : Plan edge [p]
  | add {xs p q} : Plan edge xs → p ∈ xs → Covers xs p q → edge p q → Plan edge (q :: xs)

def splice (q : Patch V A) (x y : V → A) : V → A :=
  fun i => if q.uses i then y i else x i

theorem attach (old : Joint xs x) (new : q.ok y) (cov : Covers xs p q)
    (eq : Fits p q x y) :
    Joint (q :: xs) (splice q x y) ∧ On q y (splice q x y) ∧
      ∀ r, r ∈ xs → On r x (splice q x y) := by
  have hn : On q y (splice q x y) := by
    intro i hi
    simp [splice,hi]
  have ho : ∀ r, r ∈ xs → On r x (splice q x y) := by
    intro r hr i hi
    cases hv : q.uses i with
    | false => simp [splice,hv]
    | true => simpa [splice,hv] using eq i (cov r hr i hi hv) hv
  refine ⟨?_,hn,ho⟩
  intro r hr
  rcases List.mem_cons.mp hr with e | h
  · subst r
    exact q.respect _ _ hn new
  · exact r.respect _ _ (ho r h) (old r h)

/-- Bidirectional matching on the chosen tree edges suffices for every
    individual local row to occur in the join. No enumeration of A is used. -/
theorem lossless (h : Plan Compatible xs) : Lossless xs := by
  induction h with
  | root p =>
    intro r hr x hx
    have e : r = p := by simpa using hr
    subst r
    exact ⟨x,by intro t ht; have ht' : t = p := by simpa using ht
                subst t; exact hx,fun _ _ => rfl⟩
  | @add xs p q _ hp cov link ih =>
    intro r hr x hx
    rcases List.mem_cons.mp hr with e | mem
    · subst r
      obtain ⟨y,hy,agree⟩ := link.2 x hx
      obtain ⟨z,hz,keep⟩ := ih p hp y hy
      have fit : Fits p q z x :=
        fun i pi qi => ((agree i qi pi).trans (keep i pi)).symm
      have a := attach hz hx cov fit
      exact ⟨_,a.1,a.2.1⟩
    · obtain ⟨z,hz,keep⟩ := ih r mem x hx
      obtain ⟨y,hy,agree⟩ := link.1 z (hz p hp)
      have a := attach hz hy cov agree
      exact ⟨_,a.1,fun i hi => (keep i hi).trans (a.2.2 r mem i hi)⟩

theorem allPairs (h : Lossless xs) (hp : p ∈ xs) (hq : q ∈ xs) : Supports p q := by
  intro x hx
  obtain ⟨z,hz,eq⟩ := h p hp x hx
  exact ⟨z,hz q hq,fun i hi _ => eq i hi⟩

/-- The shape hypothesis says nothing about the predicates on rows. -/
theorem treeTest (shape : Plan (fun _ _ => True) xs) :
    Lossless xs ↔ ∀ p, p ∈ xs → ∀ q, q ∈ xs → Supports p q := by
  refine ⟨fun h _ hp _ hq => allPairs h hp hq,?_⟩
  intro pairs
  apply lossless
  induction shape with
  | root p => exact .root p
  | @add xs p q _ hp cov _ ih =>
    have tail : ∀ r, r ∈ xs → r ∈ q :: xs := fun _ h => List.mem_cons_of_mem _ h
    have head : q ∈ q :: xs := List.mem_cons_self _ _
    exact .add (ih (fun a ha b hb => pairs a (tail a ha) b (tail b hb))) hp cov
      ⟨pairs p (tail p hp) q head, pairs q head p (tail p hp)⟩

/-- Two semijoins at a central row, without assuming that all rows survive. -/
def Survives (r p q : Patch V A) (x : V → A) :=
  r.ok x ∧ MatchRow r p x ∧ MatchRow r q x

def Separates (r p q : Patch V A) :=
  ∀ i, p.uses i = true → q.uses i = true → r.uses i = true

theorem centralRow (sep : Separates r p q) (x : V → A) :
    Survives r p q x ↔ ∃ z, Joint [q,p,r] z ∧ On r x z := by
  constructor
  · rintro ⟨hr,⟨y,hy,ey⟩,⟨w,hw,ew⟩⟩
    have start : Joint [r] x := by
      intro s hs
      have e : s = r := by simpa using hs
      subst s
      exact hr
    have cov : Covers [r] r p := by
      intro s hs i hi _
      have e : s = r := by simpa using hs
      subst s
      exact hi
    have a := attach start hy cov ey
    have keep := a.2.2 r (by simp)
    have cov' : Covers [p,r] r q := by
      intro s hs i hi qi
      rcases List.mem_cons.mp hs with e | h
      · subst s
        exact sep i hi qi
      · have e : s = r := by simpa using h
        subst s
        exact hi
    have b := attach a.1 hw cov' (fun i ri qi => (keep i ri).symm.trans (ew i ri qi))
    exact ⟨_,b.1,fun i hi => (keep i hi).trans (b.2.2 r (by simp) i hi)⟩
  · rintro ⟨z,hz,eq⟩
    exact ⟨r.respect _ _ (fun i hi => (eq i hi).symm) (hz r (by simp)),
      ⟨z,hz p (by simp),fun i hi _ => eq i hi⟩,
      ⟨z,hz q (by simp),fun i hi _ => eq i hi⟩⟩

namespace Separator

/-- Every triple of Boolean relations with the prescribed scopes. -/
def Universal (r p q : V → Bool) :=
  ∀ R P Q : Patch V Bool, R.uses = r → P.uses = p → Q.uses = q →
    ∀ x, Survives R P Q x → ∃ z, Joint [Q,P,R] z ∧ On R x z

def constantOn (s : V → Bool) (v : Bool) : Patch V Bool where
  uses := s
  ok x := ∀ i, s i = true → x i = v
  respect := fun _ _ h hx i hi => (h i hi).symm.trans (hx i hi)

/-- A coordinate shared only by the outer relations can be assigned
    opposite bits while keeping both matches with the centre. -/
theorem exactScope (r p q : V → Bool) :
    Universal r p q ↔ ∀ i, p i = true → q i = true → r i = true := by
  constructor
  · intro h i hp hq
    cases hi : r i with
    | true => rfl
    | false =>
      let R : Patch V Bool := ⟨r,fun _ => True,fun _ _ _ h => h⟩
      let Q : Patch V Bool := {
        uses := q
        ok := fun x => x i = true
        respect := fun _ _ e hx => (e i hq).symm.trans hx }
      let x : V → Bool := fun _ => false
      let y : V → Bool := fun j => !r j
      have passes : Survives R (constantOn p false) Q x := by
        refine ⟨trivial,⟨x,fun _ _ => rfl,fun _ _ _ => rfl⟩,⟨y,?_,?_⟩⟩
        · change (!r i) = true
          rw [hi]
          rfl
        · intro j hj _
          change r j = true at hj
          change false = !r j
          rw [hj]
          rfl
      obtain ⟨z,hz,_⟩ := h R (constantOn p false) Q rfl rfl rfl x passes
      have f : z i = false := hz (constantOn p false) (by simp) i hp
      have t : z i = true := hz Q (by simp)
      exact False.elim (Bool.false_ne_true (f.symm.trans t))
  · intro h R P Q hr hp hq x hs
    exact (centralRow (r := R) (p := P) (q := Q) (by
      unfold Separates
      rw [hr,hp,hq]
      exact h) x).mp hs

end Separator

namespace Triangle
inductive Vertex where
  | a | b | c
  deriving DecidableEq
open Vertex

def rule (v : Vertex) (x : Vertex → Bool) : Prop :=
  match v with
  | a => x b = x c
  | b => x a ≠ x c
  | c => x a = x b

def edge (v : Vertex) : Patch Vertex Bool where
  uses i := i != v
  ok := rule v
  respect := by
    intro x y h hx
    cases v with
    | a => exact (h b rfl).symm.trans (hx.trans (h c rfl))
    | b => exact fun e => hx ((h a rfl).trans (e.trans (h c rfl).symm))
    | c => exact (h a rfl).symm.trans (hx.trans (h b rfl))

def opposite (u : Bool) : Vertex → Bool
  | a => u
  | _ => !u

theorem anti (u : Bool) : (edge b).ok (opposite u) := by
  cases u <;> exact Bool.noConfusion

theorem directed (u v : Vertex) : Supports (edge u) (edge v) := by
  intro x h
  cases u <;> cases v
  · exact ⟨x,h,fun _ _ _ => rfl⟩
  · refine ⟨opposite (!x c),anti _,?_⟩
    intro i hi hj
    cases i <;> first | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj) | simp [opposite]
  · refine ⟨fun _ => x b,rfl,?_⟩
    intro i hi hj
    cases i <;> first | rfl | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj)
  · refine ⟨fun _ => x c,rfl,?_⟩
    intro i hi hj
    cases i <;> first | rfl | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj)
  · exact ⟨x,h,fun _ _ _ => rfl⟩
  · refine ⟨fun _ => x a,rfl,?_⟩
    intro i hi hj
    cases i <;> first | rfl | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj)
  · refine ⟨fun _ => x b,rfl,?_⟩
    intro i hi hj
    cases i <;> first | rfl | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj)
  · refine ⟨opposite (x a),anti _,?_⟩
    intro i hi hj
    cases i <;> first | rfl | exact False.elim (Bool.false_ne_true hi) | exact False.elim (Bool.false_ne_true hj)
  · exact ⟨x,h,fun _ _ _ => rfl⟩

theorem cycle :
    (∀ u v, Compatible (edge u) (edge v)) ∧
    (∃ x, Survives (edge b) (edge a) (edge c) x) ∧
    ¬ ∃ z, Joint [edge c,edge a,edge b] z := by
  refine ⟨fun u v => ⟨directed u v,directed v u⟩,
    ⟨_,anti true,directed b a _ (anti true),directed b c _ (anti true)⟩,?_⟩
  rintro ⟨z,h⟩
  have hab : z a = z b := h (edge c) (by simp)
  have hbc : z b = z c := h (edge a) (by simp)
  exact h (edge b) (by simp) (hab.trans hbc)

end Triangle

namespace OrderedBag

/-- One fibre of a projection. Only indices below n count. -/
def mass (rows : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mass rows i + rows i

/-- Pointwise formula, using only the original weights of earlier rows. -/
def quota (rows : Nat → Nat) (budget i : Nat) : Nat :=
  min (rows i) (budget - mass rows i)

theorem telescope (rows : Nat → Nat) (budget n : Nat) :
    mass (quota rows budget) n = min (mass rows n) budget := by
  induction n with
  | zero => simp [mass]
  | succ i ih =>
    rw [mass,ih,mass,quota]
    omega

theorem prefixBound (rows : Nat → Nat) (i n : Nat) (hi : i < n) :
    mass rows i + rows i ≤ mass rows n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mass]
    by_cases h : i = n
    · subst i
      exact Nat.le_refl _
    · have := ih (by omega)
      omega

/-- The four conditions of Kolaitis (2026), Definition 1, for one
    ordered fibre. Equal projected counts suffice in the first clause. -/
theorem fourConditions (rows : Nat → Nat) (budget n : Nat) :
    (mass rows n = budget → ∀ i, i < n → quota rows budget i = rows i) ∧
    (∀ i, i < n → quota rows budget i ≤ rows i) ∧
    mass (quota rows budget) n ≤ budget ∧
    (budget ≤ mass rows n → mass (quota rows budget) n = budget) := by
  rw [telescope]
  refine ⟨?_,?_,by omega,by omega⟩
  · intro h i hi
    have := prefixBound rows i n hi
    unfold quota
    omega
  · intro i _
    unfold quota
    omega

theorem massExt (a b : Nat → Nat) (n : Nat) (h : ∀ i, i < n → a i = b i) :
    mass a n = mass b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass,mass,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- The arguments are the list length, the indexed weights, the budget,
    and the position. Only positions below the length have meaning. -/
abbrev Cut := Nat → (Nat → Nat) → Nat → Nat → Nat

def PrefixStable (f : Cut) :=
  ∀ n m r t b i, i < n → i < m → (∀ j, j ≤ i → r j = t j) →
    f n r b i = f m t b i

def Bounded (f : Cut) := ∀ n r b i, i < n → f n r b i ≤ r i
def Fills (f : Cut) := ∀ n r b, b ≤ mass r n → mass (f n r b) n = b

def orderedCut : Cut := fun _ => quota

theorem cutLaws : PrefixStable orderedCut ∧ Bounded orderedCut ∧ Fills orderedCut := by
  refine ⟨?_,fun n r b => (fourConditions r b n).2.1,
    fun n r b => (fourConditions r b n).2.2.2⟩
  intro n m r t b i _ _ h
  unfold orderedCut quota
  rw [h i (Nat.le_refl i),massExt r t i (fun j hj => h j (by omega))]

/-- Appending exactly the missing weight forces every shorter prefix to
    be kept in full. This uses neither monotonicity nor a tie-breaking rule. -/
theorem forcedPrefix {f : Cut} (stable : PrefixStable f) (bound : Bounded f)
    (fill : Fills f) (n : Nat) (r : Nat → Nat) (b m : Nat) (hm : m ≤ n) :
    mass (f n r b) m = min (mass r m) b := by
  by_cases enough : b ≤ mass r m
  · have e := massExt (f n r b) (f m r b) m
      (fun i hi => stable n m r r b i (by omega) hi (fun _ _ => rfl))
    rw [e,fill m r b enough]
    omega
  · let t := fun j => if j < m then r j else b - mass r m
    have agrees : ∀ j, j < m → r j = t j := by
      intro j hj
      simp [t,hj]
    have total : mass t (m+1) = b := by
      rw [mass,← massExt r t m agrees]
      have last : t m = b - mass r m := by simp [t]
      omega
    have e := massExt (f n r b) (f (m+1) t b) m
      (fun i hi => stable n (m+1) r t b i (by omega) (by omega)
        (fun j hj => agrees j (by omega)))
    have lower := fill (m+1) t b (by omega)
    rw [mass] at lower
    have cap := bound (m+1) t b m (by omega)
    have last : t m = b - mass r m := by simp [t]
    have upper : ∀ k, k ≤ n → mass (f n r b) k ≤ mass r k := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.le_refl _
      | succ k ih =>
        intro hk
        rw [mass,mass]
        exact Nat.add_le_add (ih (by omega)) (bound n r b k (by omega))
    have := upper m hm
    omega

theorem uniquePrefixCut {f : Cut} (stable : PrefixStable f) (bound : Bounded f)
    (fill : Fills f) (n : Nat) (r : Nat → Nat) (b i : Nat) (hi : i < n) :
    f n r b i = quota r b i := by
  have agree : ∀ m, m ≤ n → mass (f n r b) m = mass (quota r b) m :=
    fun m hm => (forcedPrefix stable bound fill n r b m hm).trans (telescope r b m).symm
  have h := agree (i+1) hi
  rw [mass,mass,agree i (by omega)] at h
  exact Nat.add_left_cancel h

/-- A second operation, equal to zero when the budget exceeds the
    entire input. Its output on the first position can depend on the tail. -/
def discardShort : Cut := fun n r b i => if b ≤ mass r n then quota r b i else 0

theorem unstableCut :
    (∀ n r b, mass r n = b → ∀ i, i < n → discardShort n r b i = r i) ∧
    Bounded discardShort ∧ (∀ n r b, mass (discardShort n r b) n ≤ b) ∧
    Fills discardShort ∧ ¬ PrefixStable discardShort := by
  have full : ∀ n r b, b ≤ mass r n → mass (discardShort n r b) n = b := by
    intro n r b h
    rw [massExt (discardShort n r b) (quota r b) n (fun _ _ => if_pos h)]
    exact (fourConditions r b n).2.2.2 h
  refine ⟨?_,?_,?_,full,?_⟩
  · intro n r b h i hi
    exact (if_pos (Nat.le_of_eq h.symm)).trans ((fourConditions r b n).1 h i hi)
  · intro n r b i hi
    unfold discardShort
    split
    · exact (fourConditions r b n).2.1 i hi
    · exact Nat.zero_le _
  · intro n r b
    by_cases h : b ≤ mass r n
    · exact Nat.le_of_eq (full n r b h)
    · have hz : ∀ k, mass (fun _ => 0) k = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ _ ih => exact ih
      rw [massExt (discardShort n r b) (fun _ => 0) n (fun _ _ => if_neg h),hz]
      exact Nat.zero_le _
  · intro h
    have e : (0 : Nat) = 1 :=
      h 1 2 (fun _ => 1) (fun _ => 1) 2 0 (by decide) (by decide) (fun _ _ => rfl)
    cases e

theorem massAdd (a b : Nat → Nat) (n : Nat) :
    mass (fun i => a i + b i) n = mass a n + mass b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass,ih,mass,mass]
    omega

theorem swapSum (w : Nat → Nat → Nat) (n m : Nat) :
    mass (fun i => mass (w i) m) n = mass (fun j => mass (fun i => w i j) n) m := by
  induction m with
  | zero =>
    have hz : ∀ k, mass (fun _ => 0) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ _ ih => exact ih
    exact hz n
  | succ m ih =>
    change mass (fun i => mass (w i) m + w i m) n = _
    rw [massAdd,ih]
    rfl

variable {K : Type}

/-- The keys are the common attribute values. Each side lists distinct
    extensions in a fixed order. Entries beyond its length are ignored. -/
structure Bag (K : Type) where
  size : K → Nat
  count : K → Nat → Nat

def total (r : Bag K) (k : K) := mass (r.count k) (r.size k)
def semi (r t : Bag K) : Bag K :=
  ⟨r.size,fun k => quota (r.count k) (total t k)⟩

def Consistent (r t : Bag K) :=
  ∃ w : K → Nat → Nat → Nat,
    (∀ k i, i < r.size k → mass (w k i) (t.size k) = r.count k i) ∧
    (∀ k j, j < t.size k → mass (fun i => w k i j) (r.size k) = t.count k j)

theorem sameTotal {r t : Bag K} (h : Consistent r t) (k : K) : total r k = total t k := by
  obtain ⟨w,hr,ht⟩ := h
  exact (massExt _ _ _ (hr k)).symm.trans ((swapSum (w k) _ _).trans (massExt _ _ _ (ht k)))

theorem orderedSemijoin (r t : Bag K) :
    (Consistent r t → ∀ k i, i < r.size k → (semi r t).count k i = r.count k i) ∧
    (∀ k i, i < r.size k → (semi r t).count k i ≤ r.count k i) ∧
    (∀ k, total (semi r t) k ≤ total t k) ∧
    ((∀ k, total t k ≤ total r k) → ∀ k, total (semi r t) k = total t k) := by
  have facts := fun k => fourConditions (r.count k) (total t k) (r.size k)
  exact ⟨fun h k => (facts k).1 (sameTotal h k),fun k => (facts k).2.1,
    fun k => (facts k).2.2.1,fun h k => (facts k).2.2.2 (h k)⟩

/-- Length of the intersection of two half-open intervals of ranks. -/
def overlap (r t : Nat → Nat) (i j : Nat) : Nat :=
  min (mass r (i+1)) (mass t (j+1)) - max (mass r i) (mass t j)

theorem transpose (r t : Nat → Nat) (i j : Nat) :
    overlap r t i j = overlap t r j i := by
  unfold overlap
  omega

theorem rowProjection (r t : Nat → Nat) (i m : Nat) :
    mass (overlap r t i) m = quota r (mass t m) i := by
  induction m with
  | zero => simp [quota,mass]
  | succ m ih =>
    rw [mass,ih]
    unfold overlap quota
    have hr : mass r (i+1) = mass r i + r i := rfl
    have ht : mass t (m+1) = mass t m + t m := rfl
    omega

theorem colProjection (r t : Nat → Nat) (j n : Nat) :
    mass (fun i => overlap r t i j) n = quota t (mass r n) j :=
  (massExt _ (overlap t r j) n (fun i _ => transpose r t i j)).trans (rowProjection t r j n)

theorem prefixRectangle (r t : Nat → Nat) (n m : Nat) :
    mass (fun i => mass (overlap r t i) m) n = min (mass r n) (mass t m) :=
  (massExt _ _ n (fun i _ => rowProjection r t i m)).trans (telescope r (mass t m) n)

/-- Attaining the upper bound simultaneously on all initial rectangles
    determines each entry, even if the input totals are unequal. -/
theorem uniqueRectangle (r t : Nat → Nat) (w : Nat → Nat → Nat) (n m : Nat)
    (saturated : ∀ a, a ≤ n → ∀ b, b ≤ m →
      mass (fun i => mass (w i) b) a = min (mass r a) (mass t b))
    (i j : Nat) (hi : i < n) (hj : j < m) : w i j = overlap r t i j := by
  have row : ∀ b, b ≤ m → mass (w i) b = mass (overlap r t i) b := by
    intro b hb
    have h : ∀ a, a ≤ n → mass (fun k => mass (w k) b) a =
        mass (fun k => mass (overlap r t k) b) a :=
      fun a ha => (saturated a ha b hb).trans (prefixRectangle r t a b).symm
    have e := h (i+1) hi
    rw [mass,mass,h i (by omega)] at e
    exact Nat.add_left_cancel e
  have e := row (j+1) hj
  rw [mass,mass,row j (by omega)] at e
  exact Nat.add_left_cancel e

/-- The same matrix realizes both cuts even if the totals differ. -/
theorem mutualCuts (r t : Bag K) : Consistent (semi r t) (semi t r) :=
  ⟨fun k => overlap (r.count k) (t.count k),
    fun _ i _ => rowProjection _ _ i _,fun _ j _ => colProjection _ _ j _⟩

theorem consistentIff (r t : Bag K) :
    Consistent r t ↔ ∀ k, total r k = total t k := by
  refine ⟨fun h => sameTotal h,?_⟩
  intro h
  obtain ⟨w,hr,ht⟩ := mutualCuts r t
  exact ⟨w,fun k i hi => (hr k i hi).trans
      ((fourConditions _ _ _).1 (h k) i hi),
    fun k j hj => (ht k j hj).trans
      ((fourConditions _ _ _).1 (h k).symm j hj)⟩

/-- Repeating the operation with two budgets retains exactly their minimum. -/
theorem composeQuota (r : Nat → Nat) (b c i : Nat) :
    quota (quota r b) c i = quota r (min b c) i := by
  unfold quota
  have h := telescope r b i
  unfold quota at h
  omega

/-- Two indistinguishable unit rows and a budget of one. A swap-invariant
    result cannot have the projected count demanded by condition P4. -/
theorem symmetryObstruction :
    ¬ ∃ out : Nat → Nat, out 0 = out 1 ∧
      (1 ≤ mass (fun _ => 1) 2 → mass out 2 = 1) := by
  rintro ⟨out,h,fill⟩
  have total := fill (by decide)
  simp [mass] at total
  omega

end OrderedBag
end Foundations.Gluing
