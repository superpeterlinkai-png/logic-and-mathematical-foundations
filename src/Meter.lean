import Tableau
set_option autoImplicit false
namespace Foundations.Meter
abbrev Run (A : Type) := A × Nat
abbrev Bit := Run Bool
variable {A B : Type}

def seq (u : Run A) (k : A → Run B) : Run B :=
  let v := k u.1
  (v.1,u.2 + v.2 + 1)

def both (a b : Bit) : Bit := (a.1 && b.1,a.2 + b.2 + 1)
def either (a b : Bit) : Bit := (a.1 || b.1,a.2 + b.2 + 1)
def inv (a : Bit) : Bit := (!a.1,a.2+1)

def someB (p : A → Bit) : List A → Bit
  | [] => (false,1)
  | x::xs => either (p x) (someB p xs)

def allB (p : A → Bit) : List A → Bit
  | [] => (true,1)
  | x::xs => both (p x) (allB p xs)

def keep (p : A → Bit) : List A → Run (List A)
  | [] => ([],1)
  | x::xs =>
    let r := p x
    let v := keep p xs
    (if r.1 then x::v.1 else v.1,r.2+v.2+1)

def repeatN (init : Run A) (step : A → Run A) : Nat → Run A
  | 0 => init
  | n+1 => seq (repeatN init step n) step

theorem some_iff (p : A → Bit) (xs : List A) :
    (someB p xs).1 = true ↔ ∃ x ∈ xs, (p x).1 = true := by
  induction xs with
  | nil => simp [someB]
  | cons x xs ih =>
    rw [someB,either,Bool.or_eq_true,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨y,m,r⟩)
      · exact ⟨x,.inl rfl,h⟩
      · exact ⟨y,.inr m,r⟩
    · rintro ⟨y,e|m,r⟩
      · subst y;exact .inl r
      · exact .inr ⟨y,m,r⟩

theorem all_iff (p : A → Bit) (xs : List A) :
    (allB p xs).1 = true ↔ ∀ x ∈ xs, (p x).1 = true := by
  induction xs with
  | nil => simp [allB]
  | cons x xs ih => simp [allB,both,ih]

theorem keep_iff (p : A → Bit) (xs : List A) (z : A) :
    z ∈ (keep p xs).1 ↔ z ∈ xs ∧ (p z).1 = true := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    simp only [keep]
    by_cases e : (p x).1 = true
    · rw [if_pos e,List.mem_cons,ih,List.mem_cons]
      exact ⟨fun v => v.elim (fun h => ⟨.inl h,h ▸ e⟩) (fun h => ⟨.inr h.1,h.2⟩),
        fun v => v.1.elim Or.inl (fun h => .inr ⟨h,v.2⟩)⟩
    · rw [if_neg e,ih,List.mem_cons]
      exact ⟨fun v => ⟨.inr v.1,v.2⟩,fun v =>
        ⟨v.1.resolve_left (fun h => e (h ▸ v.2)),v.2⟩⟩

theorem keep_length (p : A → Bit) (xs : List A) :
    (keep p xs).1.length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [keep,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

theorem scans (p : A → Bit) (xs : List A) (b : Nat) (h : ∀ x, (p x).2 ≤ b) :
    (someB p xs).2 ≤ 1 + xs.length*(b+1) ∧ (allB p xs).2 = (someB p xs).2 ∧
    (keep p xs).2 = (someB p xs).2 := by
  induction xs with
  | nil => simp [someB,allB,keep]
  | cons x xs ih =>
    have hx := h x
    simp only [someB,allB,keep,both,either,List.length_cons,Nat.succ_mul]
    omega

def Fits (n k : Nat) (v : Run A) := v.2 ≤ n^k

variable {n k j : Nat}
theorem widen {u : Run A} (h : 2 ≤ n) (l : k ≤ j) (e : Fits n k u) : Fits n j u :=
  Nat.le_trans e (Nat.pow_le_pow_right (by omega) l)

theorem pair_le {a b : Nat} (h : 2 ≤ n) (p : a ≤ n^k) (q : b ≤ n^k) :
    a+b+1 ≤ n^(k+2) := by
  have z : 0 < n^k := Nat.pow_pos (by omega)
  have v : n^k*2 ≤ n^(k+1) := by rw [Nat.pow_succ];exact Nat.mul_le_mul_left _ h
  have w : n^(k+1)*2 ≤ n^(k+2) := by rw [Nat.pow_succ _ (k+1)];exact Nat.mul_le_mul_left _ h
  omega

theorem seq_le {u : Run A} {p : A → Run B} (h : 2 ≤ n)
    (e : Fits n k u) (b : Fits n k (p u.1)) : Fits n (k+2) (seq u p) :=
  pair_le h e b

theorem both_le {a b : Bit} (h : 2 ≤ n) (p : Fits n k a) (q : Fits n k b) :
    Fits n (k+2) (both a b) := pair_le h p q

theorem either_le {a b : Bit} (h : 2 ≤ n) (p : Fits n k a) (q : Fits n k b) :
    Fits n (k+2) (either a b) := pair_le h p q

theorem inv_le {a : Bit} (h : 2 ≤ n) (p : Fits n k a) :
    Fits n (k+2) (inv a) := pair_le (b:=0) h p (Nat.zero_le _)

theorem loop {l b : Nat} (h : 2 ≤ n) (s : l ≤ n) (e : b ≤ n^k) :
    1+l*(b+1) ≤ n^(k+3) := by
  have z : 0 < n^k := Nat.pow_pos (by omega)
  have p : n^k*2 ≤ n^(k+1) := by rw [Nat.pow_succ];exact Nat.mul_le_mul_left _ h
  have a : l*(b+1) ≤ n^(k+2) := by
    rw [Nat.pow_succ _ (k+1),Nat.mul_comm l]
    exact Nat.mul_le_mul (by omega) s
  have d : 0 < n^(k+2) := Nat.pow_pos (by omega)
  have v : n^(k+2)*2 ≤ n^(k+3) := by rw [Nat.pow_succ _ (k+2)];exact Nat.mul_le_mul_left _ h
  omega

theorem scan_le {xs : List A} {p : A → Bit} (h : 2 ≤ n)
    (s : xs.length ≤ n) (q : ∀ x, Fits n k (p x)) :
    Fits n (k+3) (someB p xs) ∧ Fits n (k+3) (allB p xs) ∧ Fits n (k+3) (keep p xs) := by
  obtain ⟨l,b,e⟩ := scans p xs (n^k) q
  unfold Fits
  rw [e,b]
  have w := Nat.le_trans l (loop h s (Nat.le_refl _))
  exact ⟨w,w,w⟩

theorem repeat_le {init : Run A} {step : A → Run A} (h : 2 ≤ n)
    (s : j ≤ n) (P : A → Prop) (base : P init.1) (small : Fits n k init)
    (next : ∀ x, P x → P (step x).1 ∧ Fits n k (step x)) :
    P (repeatN init step j).1 ∧ Fits n (k+4) (repeatN init step j) := by
  have aux : ∀ m, P (repeatN init step m).1 ∧
      (repeatN init step m).2 ≤ n^k + m*(n^k+1) := by
    intro m
    induction m with
    | zero => exact ⟨base,by simpa [repeatN] using (show init.2 ≤ n^k from small)⟩
    | succ m ih =>
      obtain ⟨p,e⟩ := next _ ih.1
      refine ⟨p,?_⟩
      unfold Fits at e
      simp only [repeatN,seq,Nat.succ_mul]
      omega
  have b := loop h s (Nat.le_refl (n^k))
  have z : n^k ≤ n^(k+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have d : n^(k+3)*2 ≤ n^(k+4) := by rw [Nat.pow_succ _ (k+3)];exact Nat.mul_le_mul_left _ h
  exact ⟨(aux j).1,Nat.le_trans (aux j).2 (by omega)⟩

end Foundations.Meter
