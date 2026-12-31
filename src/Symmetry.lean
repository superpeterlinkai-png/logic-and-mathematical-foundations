/- Symmetric allocation over positive commutative monoids.
   All summaries are functions of the input multiplicities alone. -/
set_option autoImplicit false
namespace Foundations.Symmetry

structure Positive (K : Type) where
  zero : K
  add : K → K → K
  zero_add : ∀ x, add zero x = x
  comm : ∀ x y, add x y = add y x
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  positive : ∀ x y, add x y = zero → x = zero

namespace Positive

variable {K : Type} (M : Positive K)

def Below (a b : K) : Prop := ∃ c, M.add a c = b

theorem rightZero (x : K) : M.add x M.zero = x := by
  rw [M.comm, M.zero_add]

theorem refl (x : K) : M.Below x x := ⟨M.zero, M.rightZero x⟩

theorem bottom (x : K) : M.Below M.zero x := ⟨x, M.zero_add x⟩

def copies : Nat → K → K
  | 0, _ => M.zero
  | n + 1, x => M.add x (copies n x)

def Production : Prop :=
  ∀ a x y, M.Below a (M.add x y) →
  ∃ d e, M.Below d x ∧ M.Below e y ∧ M.add d e = a

def Division : Prop :=
  ∀ n x b, M.Below b (M.copies (n+1) x) →
  ∃ d, M.Below d x ∧ M.copies (n+1) d = b

def total : List K → (K → K) → K
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (total xs f)

theorem swap (x y : K) (xs : List K) :
    M.total (x :: y :: xs) = M.total (y :: x :: xs) := by
  funext f
  simp only [total]
  rw [← M.assoc, M.comm (f x), M.assoc]

theorem swapAfter (l : List K) (x y : K) (xs : List K) :
    M.total (l ++ (x :: y :: xs)) = M.total (l ++ (y :: x :: xs)) := by
  induction l with
  | nil => exact M.swap x y xs
  | cons z l ih =>
    funext f
    simp only [List.cons_append, total]
    exact congrArg (M.add (f z)) (congrFun ih f)

theorem repeated (n : Nat) (x : K) (f : K → K) :
    M.total (List.replicate n x) f = M.copies n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate, total, copies, ih]

theorem sameOn (xs : List K) (f g : K → K)
    (h : ∀ x, x ∈ xs → f x = g x) : M.total xs f = M.total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem gather (x : K) (xs : List K) :
    ∃ n ys, List.length ys ≤ xs.length ∧ x ∉ ys ∧
      ∀ f, M.total xs f = M.add (M.copies n (f x)) (M.total ys f) := by
  induction xs with
  | nil => exact ⟨0, [], Nat.le_refl 0, by simp, fun _ => (M.zero_add _).symm⟩
  | cons y xs ih =>
    obtain ⟨n,ys,hle,hne,t⟩ := ih
    by_cases h : y = x
    · subst y
      refine ⟨n+1, ys, by simp; omega, hne, fun f => ?_⟩
      simp only [total, copies, t, M.assoc]
    · refine ⟨n, y :: ys, by simpa using hle, ?_, fun f => ?_⟩
      · simp [Ne.symm h, hne]
      · simp only [total, t]
        rw [← M.assoc, M.comm (f y), M.assoc]

def Realizes (s : (K → K) → K) (b : K) (f : K → K) : Prop :=
  (∀ x, M.Below (f x) x) ∧ s f = b

theorem solve (split : M.Production) (divide : M.Division)
    (n : Nat) (xs : List K) (hn : xs.length ≤ n) (b : K)
    (h : M.Below b (M.total xs id)) :
    ∃ f, M.Realizes (M.total xs) b f := by
  induction n generalizing xs b with
  | zero =>
    cases xs with
    | nil =>
      obtain ⟨z,hz⟩ := h
      exact ⟨id, M.refl, (M.positive b z hz).symm⟩
    | cons _ _ => simp at hn
  | succ n ih =>
    cases xs with
    | nil =>
      obtain ⟨z,hz⟩ := h
      exact ⟨id, M.refl, (M.positive b z hz).symm⟩
    | cons x xs =>
      obtain ⟨k,ys,hlen,hne,t⟩ := M.gather x xs
      have eq (f : K → K) : M.total (x :: xs) f =
          M.add (M.copies (k+1) (f x)) (M.total ys f) := by
        simp only [total, copies, t, M.assoc]
      rw [eq] at h
      obtain ⟨u,v,hu,hv,hs⟩ := split _ _ _ h
      obtain ⟨d,hd,he⟩ := divide k x u hu
      obtain ⟨g,hg,ht⟩ := ih ys (by simp at hn; omega) v hv
      letI := Classical.typeDecidableEq K
      let f := fun y => if y = x then d else g y
      refine ⟨f, ?_, ?_⟩
      · intro y
        by_cases hy : y = x
        · subst y; simpa [f] using hd
        · simpa [f, hy] using hg y
      · have hh : M.total ys f = M.total ys g := by
          apply M.sameOn
          intro y hy
          have ne : y ≠ x := fun e => hne (e ▸ hy)
          simp [f, ne]
        rw [eq, hh, ht, show f x = d by simp [f], he, hs]

def Laws (s : (K → K) → K) (b : K) (f : K → K) : Prop :=
  (s id = b → f = id) ∧ (∀ x, M.Below (f x) x) ∧
  M.Below (s f) b ∧ (M.Below b (s id) → s f = b)

def Symmetric : Prop :=
  ∃ F : ((K → K) → K) → K → K → K,
    ∀ xs b, M.Laws (M.total xs) b (F (M.total xs) b)

theorem zeroTotal (xs : List K) :
    M.total xs (fun _ => M.zero) = M.zero := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [total, ih, M.zero_add]

theorem characterize : M.Symmetric ↔ M.Production ∧ M.Division := by
  constructor
  · rintro ⟨F,hF⟩
    constructor
    · intro b x y hb
      let f := F (M.total [x,y]) b
      obtain ⟨_,h,_,p⟩ := hF [x,y] b
      refine ⟨f x, f y, h x, h y, ?_⟩
      have ht : M.Below b (M.total [x,y] id) := by
        simpa only [total, id_eq, rightZero] using hb
      simpa only [total, rightZero, f] using p ht
    · intro n x b hb
      let xs := List.replicate (n+1) x
      obtain ⟨_,h,_,p⟩ := hF xs b
      have ht : M.Below b (M.total xs id) := by
        rw [repeated]; exact hb
      refine ⟨_, h x, ?_⟩
      exact (M.repeated (n+1) x _).symm.trans (p ht)
  · rintro ⟨split,divide⟩
    letI := Classical.propDecidable
    have ex (s : (K → K) → K) (b : K) :
        ∃ f, (∃ xs, s = M.total xs) → M.Laws s b f := by
      by_cases rep : ∃ xs, s = M.total xs
      · obtain ⟨xs,rfl⟩ := rep
        by_cases eq : M.total xs id = b
        · exact ⟨id, fun _ => ⟨fun _ => rfl, M.refl, eq ▸ M.refl _, fun _ => eq⟩⟩
        by_cases ok : M.Below b (M.total xs id)
        · obtain ⟨f,h,e⟩ := M.solve split divide _ xs (Nat.le_refl _) b ok
          exact ⟨f, fun _ => ⟨fun h' => (eq h').elim, h, by rw [e]; exact M.refl _,
            fun _ => e⟩⟩
        · exact ⟨fun _ => M.zero, fun _ => ⟨fun h' => (eq h').elim, M.bottom,
            by rw [zeroTotal]; exact M.bottom _, fun p => (ok p).elim⟩⟩
      · exact ⟨id, fun h => (rep h).elim⟩
    exact ⟨fun s b => Classical.choose (ex s b),
      fun xs b => Classical.choose_spec (ex _ b) ⟨xs,rfl⟩⟩


def Idempotent : Prop := ∀ x, M.add x x = x

theorem addCopies (x : K) (n m : Nat) :
    M.copies (n+m) x = M.add (M.copies n x) (M.copies m x) := by
  induction n with
  | zero => simp [copies, M.zero_add]
  | succ n ih => rw [Nat.succ_add, copies, ih, copies, M.assoc]

theorem mulCopies (x : K) (n m : Nat) :
    M.copies (n*m) x = M.copies n (M.copies m x) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, addCopies, ih, copies]

theorem stableCopies (x : K) (h : M.add x x = x) (n : Nat) :
    M.copies (n+1) x = x := by
  induction n with
  | zero => exact M.rightZero x
  | succ n ih => rw [copies, ih, h]

theorem collision (cover : List K) (f : Nat → K) (h : ∀ n, f n ∈ cover) :
    ∃ i k, f i = f (i + (k+1)) := by
  induction cover generalizing f with
  | nil => have := h 0; simp at this
  | cons x xs ih =>
    by_cases p : ∃ i, f i = x
    · obtain ⟨i,hi⟩ := p
      by_cases q : ∃ k, f (i + (k+1)) = x
      · obtain ⟨k,hk⟩ := q; exact ⟨i,k,hi.trans hk.symm⟩
      have inTail (n : Nat) : f (i + (n+1)) ∈ xs := by
        exact (List.mem_cons.mp (h _)).resolve_left (fun e => q ⟨n,e⟩)
      obtain ⟨j,k,hj⟩ := ih _ inTail
      refine ⟨i + (j+1), k, ?_⟩
      rw [show i + (j+1) + (k+1) = i + (j+(k+1)+1) by omega]
      exact hj
    · exact ih f fun i => (List.mem_cons.mp (h i)).resolve_left (fun e => p ⟨i,e⟩)

theorem idempotentMultiple (cover : List K) (finite : ∀ x, x ∈ cover) (x : K) :
    ∃ p, 0 < p ∧ M.add (M.copies p x) (M.copies p x) = M.copies p x := by
  obtain ⟨i,k,hi⟩ := collision cover (fun n => M.copies n x) (fun _ => finite _)
  have period (j : Nat) (hj : i ≤ j) :
      M.copies (j + (k+1)) x = M.copies j x := by
    rw [show j + (k+1) = (i + (k+1)) + (j-i) by omega, addCopies, ← hi,
        ← addCopies, Nat.add_sub_of_le hj]
  have extend (j : Nat) (hj : i ≤ j) (l : Nat) :
      M.copies (j + l*(k+1)) x = M.copies j x := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, period _ (Nat.le_trans hj (Nat.le_add_right _ _)), ih]
  let p := (i+1)*(k+1)
  have large : i+1 ≤ p := by dsimp [p]; rw [Nat.mul_succ]; exact Nat.le_add_left _ _
  refine ⟨p, by omega, ?_⟩
  rw [← addCopies]
  exact extend p (by omega) (i+1)

theorem commonMultiple (cover : List K) (finite : ∀ x, x ∈ cover) (xs : List K) :
    ∃ p, 0 < p ∧ ∀ x, x ∈ xs →
      M.add (M.copies p x) (M.copies p x) = M.copies p x := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,e⟩ := M.idempotentMultiple cover finite a
    refine ⟨p*q, Nat.mul_pos hp hq, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · cases p with
      | zero => omega
      | succ n => rw [mulCopies, M.stableCopies _ e n]; exact e
    · cases q with
      | zero => omega
      | succ n =>
        rw [Nat.mul_comm, mulCopies, M.stableCopies _ (h x hx) n]; exact h x hx

theorem finiteDivision (cover : List K) (finite : ∀ x, x ∈ cover) :
    M.Division ↔ M.Idempotent := by
  constructor
  · intro divide x
    obtain ⟨p,hp,h⟩ := M.commonMultiple cover finite cover
    cases p with
    | zero => omega
    | succ n =>
      obtain ⟨d,_,hd⟩ := divide n x x ⟨M.copies n x,rfl⟩
      rw [← hd]; exact h d (finite d)
  · intro idem n x b hb
    rw [M.stableCopies x (idem x)] at hb
    exact ⟨b,hb,M.stableCopies b (idem b) n⟩

theorem finiteCharacterize (cover : List K) (finite : ∀ x, x ∈ cover) :
    M.Symmetric ↔ M.Production ∧ M.Idempotent := by
  rw [characterize, finiteDivision _ cover finite]

end Positive

def bags : Positive Nat :=
  ⟨0, Nat.add, Nat.zero_add, Nat.add_comm, Nat.add_assoc, by
    intro x y h; change x + y = 0 at h; omega⟩

theorem bagObstruction : ¬ bags.Symmetric := by
  intro h
  obtain ⟨d,_,e⟩ := (bags.characterize.mp h).2 1 1 1 ⟨1,rfl⟩
  change d + (d + 0) = 1 at e
  omega


/- The chain [0,m], with max as addition. All constants in a program
   must belong to that chain. Inputs are restricted by the theorems. -/
namespace Chain

def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

def probe (a b : Nat) := if b ≤ a then b else 0

def cell (A a b : Nat) := min a (probe A b)

def semi (xs : List Nat) (b : Nat) : List Nat :=
  xs.map (fun a => cell (peak xs) a b)

theorem projected (xs : List Nat) (A b : Nat) :
    peak (xs.map (fun a => cell A a b)) = min (peak xs) (probe A b) := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    simp only [List.map, peak, ih]
    unfold cell
    omega

theorem entry (xs : List Nat) (a : Nat) (h : a ∈ xs) : a ≤ peak xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem retain (xs : List Nat) (A : Nat) (h : peak xs ≤ A) :
    xs.map (fun a => cell A a A) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [peak] at h
    rw [List.map, ih (by omega)]
    simp [cell, probe, Nat.min_eq_left (show x ≤ A by omega)]

theorem fourLaws (xs : List Nat) (b : Nat) :
    (peak xs = b → semi xs b = xs) ∧
    (∀ a, cell (peak xs) a b ≤ a) ∧
    peak (semi xs b) ≤ b ∧
    (b ≤ peak xs → peak (semi xs b) = b) := by
  unfold semi
  rw [projected]
  constructor
  · intro e
    subst b
    exact retain xs _ (Nat.le_refl _)
  · refine ⟨fun a => Nat.min_le_left _ _, ?_, ?_⟩
    · unfold probe; split <;> omega
    · intro h; rw [probe, if_pos h, Nat.min_eq_right h]

theorem singleton (a b : Nat) : cell a a b = probe a b := by
  unfold cell probe
  split <;> omega

theorem broadcast (m a b : Nat) (h : b ≤ m) (ha : a = m) : cell m a b = b := by
  subst a; rw [singleton, probe, if_pos h]

abbrev Binary := Nat → Nat → Nat

inductive Builds (m : Nat) (op : Binary) : Binary → Prop where
  | left : Builds m op (fun a _ => a)
  | right : Builds m op (fun _ b => b)
  | lit {k : Nat} (hk : k ≤ m) : Builds m op (fun _ _ => k)
  | union {f g : Binary} (hf : Builds m op f) (hg : Builds m op g) :
      Builds m op (fun a b => max (f a b) (g a b))
  | semiOp {f g : Binary} (hf : Builds m op f) (hg : Builds m op g) :
      Builds m op (fun a b => op (f a b) (g a b))

def Expresses (m : Nat) (op f : Binary) : Prop :=
  ∃ g, Builds m op g ∧ ∀ a b, a ≤ m → b ≤ m → g a b = f a b

def Downward (m : Nat) (f : Binary) : Prop :=
  ∀ a b, a ≤ m → b ≤ m → f a b ≤ min a b

def Monotone (m : Nat) (f : Binary) : Prop :=
  ∀ a b x y, a ≤ x → b ≤ y → x ≤ m → y ≤ m → f a b ≤ f x y

def Absorbs (m : Nat) (f : Binary) : Prop :=
  ∀ a, a ≤ m → f 0 a = 0 ∧ f a 0 = 0

def UnitAt (m e : Nat) (f : Binary) : Prop :=
  e ≤ m ∧ ∀ a, a ≤ m → f a e = a ∧ f e a = a

variable {m : Nat} {op f g : Binary}

theorem toMin (p : Builds m probe f) (q : Builds m probe g) :
    Builds m probe (fun a b => min (f a b) (g a b)) := by
  have h (x y : Nat) : min x y = max (probe x y) (probe y x) := by
    unfold probe; split <;> split <;> omega
  simp only [h]
  exact .union (.semiOp p q) (.semiOp q p)

theorem liftCell {t : Binary} (p : Builds m probe t) (q : Builds m probe f)
    (r : Builds m probe g) :
    Builds m probe (fun a b => cell (t a b) (f a b) (g a b)) :=
  toMin q (.semiOp p r)

def Related (k x y : Nat) := x = y ∨ (x ≤ k ∧ y ≤ k)

theorem invariant (p : Builds m probe g) (k a b x y : Nat)
    (h : Related k a x) (e : Related k b y) : Related k (g a b) (g x y) := by
  induction p with
  | left => exact h
  | right => exact e
  | lit _ => exact .inl rfl
  | union _ _ ih jh => simp only [Related] at *; omega
  | semiOp _ _ ih jh => simp only [Related] at *; unfold probe; split <;> split <;> omega

theorem necessary (h : Expresses m probe f) (z : Absorbs m f) : Downward m f := by
  obtain ⟨g,p,e⟩ := h
  intro a b ha hb
  have l := invariant p a a b 0 b (.inr ⟨Nat.le_refl _, Nat.zero_le _⟩) (.inl rfl)
  have r := invariant p b a b a 0 (.inl rfl) (.inr ⟨Nat.le_refl _, Nat.zero_le _⟩)
  rw [e a b ha hb, e 0 b (Nat.zero_le _) hb, (z _ hb).1] at l
  rw [e a b ha hb, e a 0 ha (Nat.zero_le _), (z _ ha).2] at r
  unfold Related at l r
  omega

def upto (t : Nat → Nat) : Nat → Nat
  | 0 => t 0
  | n+1 => max (upto t n) (t (n+1))

theorem uptoLe (t : Nat → Nat) (n b : Nat) :
    upto t n ≤ b ↔ ∀ i, i ≤ n → t i ≤ b := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    rw [upto, Nat.max_le, ih]
    constructor
    · rintro ⟨a,c⟩ i hi
      by_cases e : i = n+1
      · subst i; exact c
      · exact a i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h _ (Nat.le_refl _)⟩

theorem leUpto (t : Nat → Nat) (n i : Nat) (hi : i ≤ n) :
    t i ≤ upto t n := (uptoLe t n _).mp (Nat.le_refl _) i hi

theorem buildUpto (t : Nat → Binary) (n : Nat)
    (h : ∀ i, i ≤ n → Builds m op (t i)) :
    Builds m op (fun a b => upto (fun i => t i a b) n) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih => exact .union (ih (fun i hi => h i (by omega))) (h (n+1) (Nat.le_refl _))

def threshold (f : Binary) (i j : Nat) : Binary := fun a b =>
  probe (probe (probe a i) (f i j)) (probe (probe b j) (f i j))

def table (m : Nat) (f : Binary) : Binary := fun a b =>
  upto (fun i => upto (fun j => threshold f i j a b) m) m

theorem thresholdEq (f : Binary) (i j a b : Nat) (h : f i j ≤ min i j) :
    threshold f i j a b = if i ≤ a ∧ j ≤ b then f i j else 0 := by
  unfold threshold probe
  repeat' first | omega | split

theorem buildTable (h : Downward m f) : Builds m probe (table m f) := by
  apply buildUpto (fun i a b => upto (fun j => threshold f i j a b) m)
  intro i hi
  apply buildUpto (threshold f i)
  intro j hj
  have hx := h i j hi hj
  have hc : f i j ≤ m := by omega
  exact .semiOp (.semiOp (.semiOp .left (.lit hi)) (.lit hc))
                (.semiOp (.semiOp .right (.lit hj)) (.lit hc))

theorem tabulates (h : Downward m f) (mon : Monotone m f)
    (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) : table m f a b = f a b := by
  unfold table
  apply Nat.le_antisymm
  · apply (uptoLe _ _ _).mpr
    intro i hi
    apply (uptoLe _ _ _).mpr
    intro j hj
    rw [thresholdEq _ _ _ _ _ (h i j hi hj)]
    split
    · next e => exact mon _ _ _ _ e.1 e.2 ha hb
    · exact Nat.zero_le _
  · have r := leUpto (fun i => upto (fun j => threshold f i j a b) m) m a ha
    have s := leUpto (fun j => threshold f a j a b) m b hb
    change threshold f a b a b ≤ _ at s
    rw [thresholdEq _ _ _ _ _ (h a b ha hb), if_pos ⟨Nat.le_refl _, Nat.le_refl _⟩] at s
    exact Nat.le_trans s r

theorem expressibleIff (z : Absorbs m f) (mon : Monotone m f) :
    Expresses m probe f ↔ Downward m f :=
  ⟨fun h => necessary h z, fun h => ⟨table m f, buildTable h, tabulates h mon⟩⟩

theorem unitIff (z : Absorbs m f) (mon : Monotone m f)
    {e : Nat} (u : UnitAt m e f) : Expresses m probe f ↔ e = m := by
  rw [expressibleIff z mon]
  constructor
  · intro h
    have ht := h m e (Nat.le_refl _) u.1
    rw [(u.2 _ (Nat.le_refl _)).1] at ht
    have := u.1; omega
  · intro eq a b ha hb
    subst e
    have l := mon a b a m (Nat.le_refl _) hb ha (Nat.le_refl _)
    have r := mon a b m b ha (Nat.le_refl _) (Nat.le_refl _) hb
    rw [(u.2 a ha).1] at l
    rw [(u.2 b hb).2] at r
    omega


/- Universal restrictions use only the scalar consequences of P1--P4. -/
def Admissible (op : Binary) : Prop :=
  ∀ a b, (a = b → op a b = a) ∧ op a b ≤ a ∧ op a b ≤ b ∧
    (b ≤ a → op a b = b)

theorem probeAdmissible : Admissible probe := by
  intro a b; unfold probe; split <;> omega

theorem minAdmissible : Admissible min := by
  intro a b; omega

theorem topInvariant (s : Admissible op) (p : Builds m op g)
    (a b x y : Nat) (ha : a ≤ m) (hb : b ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (ax : a = m ↔ x = m) (by' : b = m ↔ y = m) :
    g a b ≤ m ∧ g x y ≤ m ∧ (g a b = m ↔ g x y = m) := by
  induction p with
  | left => exact ⟨ha,hx,ax⟩
  | right => exact ⟨hb,hy,by'⟩
  | lit h => exact ⟨h,h,Iff.rfl⟩
  | union _ _ ih jh => dsimp only; omega
  | @semiOp u v _ _ ih jh =>
    dsimp only
    have r := s (u a b) (v a b)
    have t := s (u x y) (v x y)
    have hr := r.1
    have ht := t.1
    by_cases e : u a b = v a b <;> by_cases d : u x y = v x y
    · have := hr e; have := ht d; omega
    · have := hr e; omega
    · have := ht d; omega
    · omega

theorem someIff (z : Absorbs m f) (mon : Monotone m f)
    {e : Nat} (u : UnitAt m e f) :
    (∃ s, Admissible s ∧ Expresses m s f) ↔ e = m := by
  constructor
  · rintro ⟨s,hs,g,p,eq⟩
    by_cases em : e = m
    · exact em
    · have ne : 0 ≠ m := by have := u.1; omega
      have h := (topInvariant hs p e m 0 m u.1 (Nat.le_refl _) (Nat.zero_le _)
        (Nat.le_refl _) (by omega) Iff.rfl).2.2
      rw [eq e m u.1 (Nat.le_refl _), eq 0 m (Nat.zero_le _) (Nat.le_refl _),
          (u.2 _ (Nat.le_refl _)).2, (z _ (Nat.le_refl _)).1] at h
      exact (ne (h.mp rfl)).elim
  · exact fun h => ⟨probe,probeAdmissible,(unitIff z mon u).mpr h⟩

theorem latticeBound (p : Builds m min g) (a b : Nat) :
    min (min a b) (g m m) ≤ g a b := by
  induction p with
  | left | right | lit _ => dsimp only; omega
  | union _ _ ih jh | semiOp _ _ ih jh => dsimp only; omega

theorem minFromAny (s : Admissible op) : Builds m op min := by
  have eq : (min : Binary) = fun a b => max (op a b) (op b a) := by
    funext a b
    have h := s a b
    have t := s b a
    rcases Nat.le_total a b with l | l
    · rw [t.2.2.2 l]; omega
    · rw [h.2.2.2 l]; omega
  rw [eq]
  exact .union (.semiOp .left .right) (.semiOp .right .left)

theorem allIff (z : Absorbs m f) (mon : Monotone m f)
    {e : Nat} (u : UnitAt m e f) :
    (∀ s, Admissible s → Expresses m s f) ↔
      ∀ a b, a ≤ m → b ≤ m → f a b = min a b := by
  constructor
  · intro h a b ha hb
    have em := (someIff z mon u).mp ⟨probe,probeAdmissible,h _ probeAdmissible⟩
    subst e
    have bound := (expressibleIff z mon).mp (h _ probeAdmissible) a b ha hb
    obtain ⟨g,p,eq⟩ := h _ minAdmissible
    have t := latticeBound p a b
    rw [eq _ _ ha hb, eq _ _ (Nat.le_refl _) (Nat.le_refl _),
        (u.2 _ (Nat.le_refl _)).1] at t
    omega
  · exact fun h _ hs => ⟨min, minFromAny hs, fun a b ha hb => (h a b ha hb).symm⟩

def lukas (m : Nat) : Binary := fun a b => a + b - m

theorem lukasLaws (m : Nat) : Absorbs m (lukas m) ∧ Monotone m (lukas m) ∧
    UnitAt m m (lukas m) ∧
    ∀ a b c, a ≤ m → b ≤ m → c ≤ m →
      lukas m a b ≤ m ∧ lukas m a b = lukas m b a ∧
      lukas m (lukas m a b) c = lukas m a (lukas m b c) ∧
      lukas m a (max b c) = max (lukas m a b) (lukas m a c) := by
  unfold Absorbs Monotone UnitAt lukas
  exact ⟨fun _ _ => by omega, fun _ _ _ _ _ _ _ _ => by omega,
    ⟨Nat.le_refl _,fun _ _ => by omega⟩,fun _ _ _ _ _ _ => by omega⟩

theorem separates (m : Nat) (h : 2 ≤ m) :
    Expresses m probe (lukas m) ∧ ¬ Expresses m min (lukas m) := by
  obtain ⟨z,mon,u,_⟩ := lukasLaws m
  refine ⟨(unitIff z mon u).mpr rfl, ?_⟩
  rintro ⟨g,p,eq⟩
  have t := latticeBound p 1 1
  rw [eq 1 1 (by omega) (by omega), eq m m (Nat.le_refl _) (Nat.le_refl _)] at t
  unfold lukas at t
  omega

end Chain


/- Join-semilattices. On a finite distributive lattice the scalar operations
   below are restrictions of genuine semijoin functions. -/
structure JoinData (K : Type) where
  zero : K
  le : K → K → Prop
  join : K → K → K
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  bottom : ∀ a, le zero a
  left : ∀ a b, le a (join a b)
  right : ∀ a b, le b (join a b)
  least : ∀ {a b c}, le a c → le b c → le (join a b) c
  cover : List K
  finite : ∀ x, x ∈ cover

namespace JoinData

open Classical
variable {K : Type} (L : JoinData K)
abbrev Bin (K : Type) := K → K → K

inductive Builds (s : Bin K) : Bin K → Prop where
  | first : Builds s (fun x _ => x)
  | second : Builds s (fun _ y => y)
  | lit (c : K) : Builds s (fun _ _ => c)
  | plus {f g : Bin K} (p : Builds s f) (q : Builds s g) :
      Builds s (fun x y => L.join (f x y) (g x y))
  | test {f g : Bin K} (p : Builds s f) (q : Builds s g) :
      Builds s (fun x y => s (f x y) (g x y))

def Admissible (s : Bin K) : Prop :=
  ∀ a b, L.le (s a b) a ∧ L.le (s a b) b ∧ (L.le b a → s a b = b)

noncomputable def probe (a b : K) := if L.le b a then b else L.zero

theorem probeOK : L.Admissible L.probe := by
  intro a b
  unfold probe
  split
  · next h => exact ⟨h, L.refl _, fun _ => rfl⟩
  · next h => exact ⟨L.bottom _, L.bottom _, fun e => (h e).elim⟩

def Cut (z : K) : Prop := ∀ x, L.le x z ∨ L.le z x
def Related (z x y : K) : Prop := x = y ∨ L.le x z ∧ L.le y z
def Ideals (f : Bin K) : Prop :=
  ∀ z, L.Cut z → ∀ x y, L.le x z ∨ L.le y z → L.le (f x y) z
def Monotone (f : Bin K) : Prop :=
  ∀ {a b x y}, L.le a x → L.le b y → L.le (f a b) (f x y)
def Absorbs (f : Bin K) : Prop :=
  ∀ a, f a L.zero = L.zero ∧ f L.zero a = L.zero

variable {z x y a b : K} {s f : Bin K}

theorem plusRel (c : L.Cut z) (h : L.Related z x a) (e : L.Related z y b) :
    L.Related z (L.join x y) (L.join a b) := by
  rcases h with rfl | ⟨hx,ha⟩ <;> rcases e with rfl | ⟨hy,hb⟩
  · exact .inl rfl
  · rcases c x with h | h
    · exact .inr ⟨L.least h hy,L.least h hb⟩
    · exact .inl ((L.antisymm (L.least (L.refl _) (L.trans hy h)) (L.left _ _)).trans
        (L.antisymm (L.least (L.refl _) (L.trans hb h)) (L.left _ _)).symm)
  · rcases c y with h | h
    · exact .inr ⟨L.least hx h,L.least ha h⟩
    · exact .inl ((L.antisymm (L.least (L.trans hx h) (L.refl _)) (L.right _ _)).trans
        (L.antisymm (L.least (L.trans ha h) (L.refl _)) (L.right _ _)).symm)
  · exact .inr ⟨L.least hx hy,L.least ha hb⟩

theorem invariant (c : L.Cut z) (ok : L.Admissible s) (p : L.Builds s f)
    (h : L.Related z x a) (e : L.Related z y b) :
    L.Related z (f x y) (f a b) := by
  induction p with
  | first => exact h
  | second => exact e
  | lit _ => exact .inl rfl
  | plus _ _ ih jh => exact L.plusRel c ih jh
  | @test u v _ _ ih jh =>
    have l := ok (u x y) (v x y)
    have r := ok (u a b) (v a b)
    rcases ih with i | ⟨i,j⟩
    · rcases jh with t | ⟨t,w⟩
      · exact Or.inl (by dsimp only; rw [i,t])
      · exact Or.inr ⟨L.trans l.2.1 t,L.trans r.2.1 w⟩
    · exact Or.inr ⟨L.trans l.1 i,L.trans r.1 j⟩

theorem necessary (ok : L.Admissible s) (p : L.Builds s f) (h : L.Absorbs f) :
    L.Ideals f := by
  intro z c x y d
  have r : L.Related z (f x y) L.zero := by
    rcases d with dx | dy
    · have t := L.invariant c ok p (a := L.zero) (b := y) (x := x) (y := y)
        (.inr ⟨dx,L.bottom _⟩) (.inl rfl)
      rw [(h y).2] at t; exact t
    · have t := L.invariant c ok p (a := x) (b := L.zero) (x := x) (y := y)
        (.inl rfl) (.inr ⟨dy,L.bottom _⟩)
      rw [(h x).1] at t; exact t
  rcases r with e | t
  · rw [e]; exact L.bottom _
  · exact t.1

noncomputable def signal (H : K → K → Prop) (d : K) : Bin K :=
  fun x y => if H x y then d else L.zero

theorem merge {H : K → K → Prop}
    (p : L.Builds L.probe (L.signal H x)) (q : L.Builds L.probe (L.signal H y)) :
    L.Builds L.probe (L.signal H (L.join x y)) := by
  have e : L.signal H (L.join x y) =
      fun i j => L.join (L.signal H x i j) (L.signal H y i j) := by
    funext i j
    unfold signal; split
    · rfl
    · exact L.antisymm (L.bottom _) (L.least (L.refl _) (L.refl _))
  rw [e]; exact .plus p q

theorem maximumSignal (H : K → K → Prop) (xs : List K) :
    ∃ d, L.Builds L.probe (L.signal H d) ∧
      ∀ a, a ∈ xs → L.Builds L.probe (L.signal H a) → L.le a d := by
  induction xs with
  | nil =>
    refine ⟨L.zero, ?_, by simp⟩
    have e : L.signal H L.zero = fun _ _ => L.zero := by funext i j; simp [signal]
    rw [e]; exact .lit _
  | cons a xs ih =>
    obtain ⟨d,p,h⟩ := ih
    by_cases q : L.Builds L.probe (L.signal H a)
    · refine ⟨L.join a d,L.merge q p, ?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl | t
      · exact L.left _ _
      · exact L.trans (h _ t pb) (L.right _ _)
    · refine ⟨d,p, ?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl | t
      · exact (q pb).elim
      · exact h _ t pb

theorem promote {H : K → K → Prop} {d : K} (p : L.Builds L.probe (L.signal H d))
    (t : K) (h : ¬ L.le d t) :
    L.Builds L.probe (L.signal H (L.join d t)) := by
  have e : L.signal H (L.join d t) =
      fun i j => L.probe (L.join (L.signal H d i j) t) (L.join d t) := by
    funext i j
    unfold signal probe
    by_cases u : H i j
    · simp only [if_pos u,if_pos (L.refl _)]
    · have no : ¬ L.le (L.join d t) (L.join L.zero t) :=
        fun b => h (L.trans (L.left _ _) (L.trans b (L.least (L.bottom _) (L.refl _))))
      simp only [if_neg u,if_neg no]
  rw [e]; exact .test (.plus p (.lit t)) (.lit _)

theorem boost {H : K → K → Prop} {d c : K} (p : L.Builds L.probe (L.signal H d))
    (h : ∀ z, L.Cut z → L.le d z → L.le c z) :
    L.Builds L.probe (L.signal H c) := by
  obtain ⟨u,q,t⟩ := L.maximumSignal H L.cover
  have cut : L.Cut u := by
    intro v
    by_cases e : L.le u v
    · exact .inr e
    · exact .inl (L.trans (L.right _ _) (t _ (L.finite _) (L.promote q v e)))
  have b := h u cut (t _ (L.finite _) p)
  have e : L.signal H c = fun i j => L.probe (L.signal H u i j) c := by
    funext i j
    unfold signal probe
    by_cases v : H i j
    · simp only [if_pos v,if_pos b]
    · simp only [if_neg v]; split
      · next w => exact L.antisymm (L.bottom _) w
      · rfl
  rw [e]; exact .test q (.lit _)

theorem threshold (h : L.Ideals f) (i j : K) :
    L.Builds L.probe (L.signal (fun x y => L.le i x ∧ L.le j y) (f i j)) := by
  have p : L.Builds L.probe (L.signal (fun x _ => L.le i x) i) :=
    .test .first (.lit i)
  have q : L.Builds L.probe (L.signal (fun _ y => L.le j y) j) :=
    .test .second (.lit j)
  have r := L.boost p (c := f i j) (fun z c t => h z c i j (.inl t))
  have t := L.boost q (c := f i j) (fun z c u => h z c i j (.inr u))
  have e : L.signal (fun x y => L.le i x ∧ L.le j y) (f i j) =
      fun x y => L.probe (L.signal (fun a _ => L.le i a) (f i j) x y)
        (L.signal (fun _ b => L.le j b) (f i j) x y) := by
    funext x y
    by_cases u : L.le i x <;> by_cases v : L.le j y <;>
      simp [signal,probe,u,v,L.refl,L.bottom]
    split
    · next w => exact L.antisymm (L.bottom _) w
    · rfl
  rw [e]; exact .test r t


theorem finiteJoin (t : K → Bin K) (h : ∀ i, L.Builds s (t i)) (xs : List K) :
    ∃ g, L.Builds s g ∧ ∀ x y,
      (∀ i, i ∈ xs → L.le (t i x y) (g x y)) ∧
      (∀ u, (∀ i, i ∈ xs → L.le (t i x y) u) → L.le (g x y) u) := by
  induction xs with
  | nil => exact ⟨_,.lit L.zero,fun _ _ => ⟨by simp, fun _ _ => L.bottom _⟩⟩
  | cons i xs ih =>
    obtain ⟨g,p,e⟩ := ih
    refine ⟨_,.plus (h i) p, fun x y => ⟨?_,?_⟩⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | t
      · exact L.left _ _
      · exact L.trans ((e x y).1 _ t) (L.right _ _)
    · intro u a
      exact L.least (a _ (by simp)) ((e x y).2 _ (fun j hj => a j (by simp [hj])))

theorem sufficient (h : L.Ideals f) (mon : L.Monotone f) : L.Builds L.probe f := by
  let t := fun i j => L.signal (fun x y => L.le i x ∧ L.le j y) (f i j)
  have rows (i : K) := L.finiteJoin (t i) (L.threshold h i) L.cover
  let r := fun i => Classical.choose (rows i)
  have p (i : K) : L.Builds L.probe (r i) := (Classical.choose_spec (rows i)).1
  obtain ⟨g,pg,tg⟩ := L.finiteJoin r p L.cover
  have e : g = f := by
    funext x y
    apply L.antisymm
    · apply (tg x y).2
      intro i _
      apply ((Classical.choose_spec (rows i)).2 x y).2
      intro j _
      simp only [t,signal]
      split
      · next w => exact mon w.1 w.2
      · exact L.bottom _
    · have lo := ((Classical.choose_spec (rows x)).2 x y).1 y (L.finite _)
      have w : t x y x y = f x y := if_pos ⟨L.refl _, L.refl _⟩
      rw [w] at lo
      exact L.trans lo ((tg x y).1 x (L.finite _))
  exact e ▸ pg

theorem someIff (mon : L.Monotone f) (abs : L.Absorbs f) :
    (∃ s, L.Admissible s ∧ L.Builds s f) ↔ L.Ideals f := by
  constructor
  · rintro ⟨s,ok,p⟩; exact L.necessary ok p abs
  · exact fun h => ⟨L.probe,L.probeOK,L.sufficient h mon⟩

def Meet (m : Bin K) : Prop :=
  ∀ a b, L.le (m a b) a ∧ L.le (m a b) b ∧
    ∀ c, L.le c a → L.le c b → L.le c (m a b)

theorem meetFromAny (ok : L.Admissible s) (meet : L.Meet f) : L.Builds s f := by
  let t : K → Bin K := fun c a b => s (s a c) (s b c)
  have p (c : K) : L.Builds s (t c) := .test (.test .first (.lit c)) (.test .second (.lit c))
  obtain ⟨g,pg,tg⟩ := L.finiteJoin t p L.cover
  have e : g = f := by
    funext x y
    apply L.antisymm
    · apply (tg x y).2
      intro i _
      exact (meet x y).2.2 _ (L.trans (ok _ _).1 (ok _ _).1)
        (L.trans (ok _ _).2.1 (ok _ _).1)
    · have r := (tg x y).1 (f x y) (L.finite _)
      simp only [t] at r
      rw [(ok _ _).2.2 (meet x y).1, (ok _ _).2.2 (meet x y).2.1,
          (ok _ _).2.2 (L.refl _)] at r
      exact r
  exact e ▸ pg

end JoinData
end Foundations.Symmetry

