import Tape
set_option autoImplicit false
namespace Foundations.TurnOrder.Challenge.Tape
open Expr
variable {A B : Type} {r : Nat}

def lit (p : Expr B) (b : Bool) : Expr B := if b then p else .neg p

def condE (p q z : Expr B) : Expr B :=
  .both (.neg (.both p (.neg q))) (.neg (.both (.neg p) (.neg z)))

def constE (a : B) (b : Bool) : Expr B := lit (.neg (.both (.atom a) (.neg (.atom a)))) b

theorem lit_eval (v : B → Prop) (p : Expr B) (b : Bool) :
    (lit p b).eval v ↔ (p.eval v ↔ b = true) := by
  cases b <;> simp [lit,eval]

theorem const_eval (v : B → Prop) (a : B) (b : Bool) : (constE a b).eval v ↔ b = true := by
  simp [constE,lit_eval,eval]

theorem cond_eval (v : B → Prop) (p q z : Expr B) :
    (condE p q z).eval v ↔ (p.eval v → q.eval v) ∧ (¬p.eval v → z.eval v) := by
  simp [condE,eval]

theorem cond_yes (v : B → Prop) (p q z : Expr B) (h : p.eval v) :
    (condE p q z).eval v ↔ q.eval v := by simp [cond_eval,h]

theorem cond_no (v : B → Prop) (p q z : Expr B) (h : ¬p.eval v) :
    (condE p q z).eval v ↔ z.eval v := by simp [cond_eval,h]

theorem lit_size (p : Expr B) (b : Bool) : (lit p b).weight ≤ p.weight + 1 := by
  cases b <;> simp [lit,weight] <;> omega

theorem const_size (a : B) (b : Bool) : (constE a b).weight ≤ 6 :=
  lit_size _ _

theorem cond_size (p q z : Expr B) :
    (condE p q z).weight = 2*p.weight + q.weight + z.weight + 8 := by
  simp only [condE,weight]
  omega

/- The first set bit names a value in a finite table. All bit vectors
    decode, including those with no set bits or with several. -/
open Classical in
noncomputable def readTable (d : A) : (xs : List A) → (Fin xs.length → Prop) → A
  | [], _ => d
  | a::xs, v => if v ⟨0,Nat.zero_lt_succ _⟩ then a else readTable d xs (fun i => v i.succ)

theorem read_code (d : A) {a : A} {xs : List A} (h : a ∈ xs) :
    readTable d xs (fun i => xs.get i = a) = a := by
  induction xs with
  | nil => cases h
  | cons b xs ih =>
    rw [readTable]
    split
    · rename_i e
      exact e
    · rename_i n
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm n))

def table (d : A) (f : A → Expr B) : (xs : List A) → (Fin xs.length → B) → Expr B
  | [], _ => f d
  | a::xs, idx => condE (.atom (idx ⟨0,Nat.zero_lt_succ _⟩)) (f a) (table d f xs (fun i => idx i.succ))

theorem table_eval (v : B → Prop) (d : A) (f : A → Expr B) (xs : List A)
    (idx : Fin xs.length → B) :
    (table d f xs idx).eval v ↔ (f (readTable d xs (fun i => v (idx i)))).eval v := by
  induction xs with
  | nil => exact Iff.rfl
  | cons a xs ih =>
    rw [table,readTable]
    by_cases e : v (idx ⟨0,Nat.zero_lt_succ _⟩)
    · rw [if_pos e]
      exact cond_yes _ _ _ _ e
    · rw [if_neg e]
      exact (cond_no v (.atom (idx ⟨0,Nat.zero_lt_succ _⟩)) (f a) _ e).trans (ih _)

def budget (n c : Nat) := c + n*(c+10)

theorem table_size (d : A) (f : A → Expr B) (xs : List A) (idx : Fin xs.length → B)
    {c : Nat} (h : ∀ a, (f a).weight ≤ c) :
    (table d f xs idx).weight ≤ budget xs.length c := by
  unfold budget
  induction xs with
  | nil => simpa [table] using h d
  | cons a xs ih =>
    rw [table,cond_size,weight,List.length_cons,Nat.succ_mul xs.length]
    have b := ih (fun i => idx i.succ)
    have z := h a
    omega

def digit (i : Nat) : Nat → Bool
  | 0 => i%2 == 1
  | b+1 => digit (i/2) b

theorem digit_iff (i b : Nat) : digit i b = true ↔ Binary.bit i b := by
  induction b generalizing i with
  | zero => simp [digit,Binary.bit]
  | succ _ ih => exact ih _

def addr (a : Nat → B) (i : Nat) : Nat → Expr B
  | 0 => constE (a 0) true
  | b+1 => .both (addr a i b) (lit (.atom (a b)) (digit i b))

theorem addr_eval (v : B → Prop) (a : Nat → B) (j i : Nat)
    (h : ∀ b, b < r → (v (a b) ↔ Binary.bit j b)) :
    (addr a i r).eval v ↔ j % 2^r = i % 2^r := by
  rw [← Binary.same_iff]
  induction r with
  | zero => simp [addr,const_eval,Nat.not_lt_zero]
  | succ r ih =>
    rw [addr,eval,lit_eval,eval,digit_iff,h _ (Nat.lt_succ_self _),
      ih (fun b l => h b (Nat.lt_succ_of_lt l))]
    constructor
    · rintro ⟨p,q⟩ b l
      by_cases e : b = r
      · exact e.symm ▸ q
      · exact p b (by omega)
    · intro p
      exact ⟨fun b l => p b (Nat.lt_succ_of_lt l),p _ (Nat.lt_succ_self _)⟩

theorem addr_size (a : Nat → B) (i r : Nat) : (addr a i r).weight ≤ 6+3*r := by
  induction r with
  | zero => exact const_size _ _
  | succ r ih =>
    rw [addr,weight]
    have e := lit_size (.atom (a r)) (digit i r)
    rw [weight] at e
    omega


def ones (a : Nat → B) : Nat → Expr B
  | 0 => constE (a 0) true
  | b+1 => .both (ones a b) (.atom (a b))

theorem ones_eval (v : B → Prop) (a : Nat → B) (j : Nat)
    (h : ∀ b, b < r → (v (a b) ↔ Binary.bit j b)) :
    (ones a r).eval v ↔ j % 2^r + 1 = 2^r := by
  rw [← Binary.carry_iff]
  unfold Binary.carry
  induction r with
  | zero => simp [ones,const_eval,Nat.not_lt_zero]
  | succ r ih =>
    rw [ones,eval,eval,h _ (Nat.lt_succ_self _),ih (fun b l => h b (Nat.lt_succ_of_lt l))]
    constructor
    · rintro ⟨p,q⟩ b l
      by_cases e : b = r
      · exact e.symm ▸ q
      · exact p b (by omega)
    · intro p
      exact ⟨fun b l => p b (Nat.lt_succ_of_lt l),p _ (Nat.lt_succ_self _)⟩

theorem ones_size (a : Nat → B) (r : Nat) : (ones a r).weight ≤ 6+2*r := by
  induction r with
  | zero => exact const_size _ _
  | succ r ih =>
    rw [ones,weight,weight]
    omega

/-- Address tests run over the input word. Blank cells share a single tail. -/
def word (a : Nat → B) (r : Nat) (blank : A) (f : A → Expr B) :
    Nat → List A → Expr B
  | _, [] => f blank
  | n, x::xs => condE (addr a n r) (f x) (word a r blank f (n+1) xs)

theorem word_eval (v : B → Prop) (a : Nat → B) (blank : A) (f : A → Expr B)
    (n j : Nat) (xs : List A)
    (h : ∀ b, b < r → (v (a b) ↔ Binary.bit j b)) (lo : n ≤ j) (hi : j < 2^r) :
    (word a r blank f n xs).eval v ↔ (f ((xs.get? (j-n)).getD blank)).eval v := by
  induction xs generalizing n with
  | nil => simp [word]
  | cons x xs ih =>
    have p := addr_eval v a j n h
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show n < 2^r by omega)] at p
    rw [word]
    by_cases e : j = n
    · rw [cond_yes _ _ _ _ (p.mpr e),e,Nat.sub_self]
      exact Iff.rfl
    · rw [cond_no _ _ _ _ (fun z => e (p.mp z)),ih (n+1) (by omega),
        show j-n = (j-(n+1))+1 by omega]
      exact Iff.rfl

theorem word_size (a : Nat → B) (r : Nat) (blank : A) (f : A → Expr B)
    (n : Nat) (xs : List A) {c : Nat} (h : ∀ b, (f b).weight ≤ c) :
    (word a r blank f n xs).weight ≤ c + xs.length*(c+20+6*r) := by
  induction xs generalizing n with
  | nil => simpa [word] using h blank
  | cons x xs ih =>
    rw [word,cond_size,List.length_cons,Nat.succ_mul xs.length]
    have l := addr_size a n r
    have p := ih (n+1)
    have b := h x
    omega

end Foundations.TurnOrder.Challenge.Tape
