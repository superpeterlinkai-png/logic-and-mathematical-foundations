import TurnOrder
set_option autoImplicit false

namespace Foundations.TurnOrder
open TraceGame Encoding
variable {k m : Nat}

namespace Challenge

/-- A strict controller must reach f and pass the g test on every
    nonempty prefix up through that success. -/
def Checked (f g : Finite k m) :=
  ∃ τ : Stream m → Stream k, Strict τ ∧
    ∀ e, ∃ n, read (τ e) e n f 0 ∧ ∀ i, i ≤ n → read (τ e) e i g 0

def lift : Finite k m → Finite k (m+1)
  | .play a => .play a
  | .reply a => .reply a.succ
  | .neg a => .neg (lift a)
  | .conj a b => .conj (lift a) (lift b)
  | .next a => .next (lift a)
  | .untilF a b => .untilF (lift a) (lift b)

def data (u : Stream (m+1)) : Stream m := fun i j => u i j.succ
def mark (e : Stream m) (c : Nat → Prop) : Stream (m+1) :=
  fun i => Fin.cases (motive := fun _ => Prop) (c i) (e i)

theorem data_mark (e : Stream m) (c : Nat → Prop) : data (mark e c) = e := by
  funext i j
  simp only [data,mark,Fin.cases_succ]

theorem lift_iff (a : Finite k m) (y : Stream k) (u : Stream (m+1)) (n i : Nat) :
    read y u n (lift a) i ↔ read y (data u) n a i := by
  induction a generalizing i <;> simp_all only [lift,TraceGame.read,data]

def flag : Finite k (m+1) := .reply 0
def noFlag : Finite k (m+1) :=
  .neg (.untilF (.neg (.conj flag (.neg flag))) flag)
def firstFlag : Finite k (m+1) :=
  .untilF (.neg flag) (.conj flag (.neg (gate flag)))

def test (f g : Finite k m) : Finite k (m+1) :=
  .neg (.conj (.neg (.conj noFlag (lift f))) (.neg (.conj firstFlag (lift g))))

theorem no_iff (y : Stream k) (u : Stream (m+1)) (n : Nat) :
    read y u n noFlag 0 ↔ ∀ i, i ≤ n → ¬u i 0 := by
  simp [noFlag,flag,TraceGame.read]

theorem first_iff (y : Stream k) (u : Stream (m+1)) (n : Nat) :
    read y u n firstFlag 0 ↔ u n 0 ∧ ∀ i, i < n → ¬u i 0 := by
  constructor
  · rintro ⟨i,_,le,⟨p,q⟩,r⟩
    have eq := Nat.le_antisymm le (Nat.le_of_not_gt fun h => q ((read_gate ..).mpr h))
    subst i
    exact ⟨p,fun t => r t (Nat.zero_le _)⟩
  · rintro ⟨p,q⟩
    exact ⟨n,Nat.zero_le _,Nat.le_refl _,⟨p,fun h => Nat.lt_irrefl _ ((read_gate ..).mp h)⟩,
      fun t _ => q t⟩

theorem test_iff (f g : Finite k m) (y : Stream k) (u : Stream (m+1)) (n : Nat) :
    read y u n (test f g) 0 ↔
    ((∀ i, i ≤ n → ¬u i 0) ∧ read y (data u) n f 0) ∨
    ((u n 0 ∧ ∀ i, i < n → ¬u i 0) ∧ read y (data u) n g 0) := by
  rw [← no_iff y,← first_iff y,← lift_iff,← lift_iff]
  constructor
  · intro p
    by_cases h : read y u n (.conj noFlag (lift f)) 0
    · exact .inl h
    · exact .inr (Classical.byContradiction fun q => p ⟨h,q⟩)
  · intro p q
    exact p.elim q.1 q.2

theorem past_mark {e w : Stream m} {i : Nat} {c d : Nat → Prop}
    (h : Past e w i) (p : ∀ n, n < i → (c n ↔ d n)) : Past (mark e c) (mark w d) i := by
  intro n l j
  cases j using Fin.cases with
  | zero => simpa only [mark,Fin.cases_zero] using p n l
  | succ j => simpa only [mark,Fin.cases_succ] using h n l j

theorem certify (f g : Finite k m) : Checked f g ↔ Realizable (test f g) := by
  constructor
  · rintro ⟨τ,s,win⟩
    refine ⟨fun u => τ (data u),?_,?_⟩
    · intro u w i h
      exact s _ _ i fun n l j => h n l j.succ
    intro u
    obtain ⟨n,p,q⟩ := win (data u)
    by_cases raised : ∃ i, i ≤ n ∧ u i 0
    · obtain ⟨i,⟨b,c⟩,first⟩ := Play.first_hit raised
      exact ⟨i,(test_iff ..).mpr (.inr ⟨⟨c,fun j l h => Nat.not_le_of_gt l
        (first j ⟨Nat.le_trans (Nat.le_of_lt l) b,h⟩)⟩,q i b⟩)⟩
    · exact ⟨n,(test_iff ..).mpr (.inl ⟨fun i b h => raised ⟨i,b,h⟩,p⟩)⟩
  · rintro ⟨σ,s,win⟩
    let off := fun _ : Nat => False
    let τ := fun e => σ (mark e off)
    refine ⟨τ,fun e w i h => s _ _ i (past_mark h fun _ _ => Iff.rfl),?_⟩
    intro e
    have reaches : ∃ n, read (τ e) e n f 0 := by
      obtain ⟨n,p⟩ := win (mark e off)
      have r := (test_iff ..).mp p
      simp only [data_mark,mark,Fin.cases_zero,off] at r
      exact ⟨n,r.elim And.right (fun h => h.1.1.elim)⟩
    obtain ⟨n,goalN,first⟩ := Play.first_hit reaches
    refine ⟨n,goalN,?_⟩
    intro i b
    let on := fun t => t = i
    obtain ⟨r,q⟩ := win (mark e on)
    have checked := (test_iff ..).mp q
    rw [data_mark] at checked
    have same : Agree (σ (mark e on)) (τ e) i := by
      intro t ht
      apply s
      apply past_mark (fun _ _ _ => Iff.rfl)
      intro j l
      exact iff_false_intro (Nat.ne_of_lt (Nat.lt_of_lt_of_le l ht))
    have now : mark e on i 0 := by simp [mark,on]
    cases checked with
    | inl early =>
      have l : r < i := Nat.lt_of_not_ge fun h => early.1 i h now
      have a : Agree (σ (mark e on)) (τ e) r :=
        fun t h => same _ (Nat.le_trans h (Nat.le_of_lt l))
      have p := (read_prefix a (u := e) (w := e) (fun _ _ _ => Iff.rfl)
        f 0 (Nat.zero_le _)).mp early.2
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le l b) (first r p))
    | inr hit =>
      have eq : r = i := by simpa only [mark,Fin.cases_zero,on] using hit.1.1
      subst r
      exact (read_prefix same (u := e) (w := e) (fun _ _ _ => Iff.rfl)
        g 0 (Nat.zero_le _)).mp hit.2

theorem lift_size (f : Finite k m) : size (lift f) = size f := by
  induction f <;> simp only [lift,size, *]

theorem test_size (f g : Finite k m) : size (test f g) = size f + size g + 26 := by
  simp only [test,firstFlag,noFlag,flag,gate,size,size_leaf,lift_size]
  omega


namespace Binary

def bit (n : Nat) : Nat → Prop
  | 0 => n % 2 = 1
  | j+1 => bit (n / 2) j

def carry (n j : Nat) : Prop := ∀ t, t < j → bit n t

theorem zero (j : Nat) : ¬bit 0 j := by
  induction j with
  | zero => simp [bit]
  | succ j h => simpa only [bit,Nat.zero_div] using h

theorem carry_succ (n j : Nat) :
    carry n (j+1) ↔ n%2 = 1 ∧ carry (n/2) j := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _),fun t l => h (t+1) (Nat.succ_lt_succ l)⟩
  · rintro ⟨h,a⟩ t l
    cases t with
    | zero => exact h
    | succ t => exact a t (Nat.lt_of_succ_lt_succ l)

theorem increment (n j : Nat) : bit (n+1) j ↔ ¬(bit n j ↔ carry n j) := by
  induction j generalizing n with
  | zero =>
    have c : carry n 0 := fun _ l => False.elim (Nat.not_lt_zero _ l)
    simp only [bit,c,iff_true]
    omega
  | succ j ih =>
    rw [bit,bit,carry_succ]
    by_cases odd : n%2 = 1
    · rw [show (n+1)/2 = n/2+1 from by omega,ih,and_iff_right odd]
    · rw [show (n+1)/2 = n/2 from by omega]
      simp [odd]

theorem same_succ (n t j : Nat) :
    (∀ a, a < j+1 → (bit n a ↔ bit t a)) ↔
    ((n%2 = 1 ↔ t%2 = 1) ∧ ∀ a, a < j → (bit (n/2) a ↔ bit (t/2) a)) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _),fun a l => h (a+1) (Nat.succ_lt_succ l)⟩
  · rintro ⟨h,q⟩ a l
    cases a with
    | zero => exact h
    | succ a => exact q a (Nat.lt_of_succ_lt_succ l)

theorem same_iff (n t r : Nat) :
    (∀ a, a < r → (bit n a ↔ bit t a)) ↔ n % (2^r) = t % (2^r) := by
  induction r generalizing n t with
  | zero => simp [Nat.not_lt_zero,Nat.mod_one]
  | succ r ih =>
    rw [same_succ,ih,Nat.pow_succ,Nat.mul_comm (2^r)]
    constructor
    · rintro ⟨l,h⟩
      have eq : n%2 = t%2 := by omega
      rw [Nat.mod_mul,Nat.mod_mul (x := t) (a := 2) (b := 2^r),eq,h]
    · intro h
      have l := congrArg (fun x => x%2) h
      have u := congrArg (fun x => x/2) h
      simp only [Nat.mod_mul_right_mod] at l
      simp only [Nat.mod_mul_right_div_self] at u
      exact ⟨by rw [l],u⟩

theorem gap {n t w : Nat} (lt : t < n) (eq : t%w = n%w) : t+w ≤ n := by
  apply Classical.byContradiction
  intro bad
  have h : n - t < w := by omega
  have e : (t%w + (n-t)) % w = t%w := by
    rw [Nat.mod_add_mod,Nat.add_sub_of_le (Nat.le_of_lt lt),eq]
  have hw : 0 < w := by omega
  have b := Nat.mod_lt t hw
  by_cases l : t%w + (n-t) < w
  · rw [Nat.mod_eq_of_lt l] at e
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt l),Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem previous_iff (n t w : Nat) (pos : 0 < w) :
    (t%w = n%w ∧ t < n ∧ ∀ j, t < j → j < n → j%w ≠ n%w) ↔ t+w = n := by
  constructor
  · rintro ⟨eq,lt,h⟩
    have b := gap lt eq
    exact Nat.le_antisymm b (Nat.le_of_not_gt fun l =>
      h (t+w) (by omega) l ((Nat.add_mod_right t w).trans eq))
  · rintro rfl
    refine ⟨(Nat.add_mod_right _ _).symm,by omega,?_⟩
    intro j _ l eq
    have q := gap l eq
    omega
end Binary

namespace Syntax
open TraceGame.Finite

def imp (a b : Finite k m) := neg (conj a (neg b))
def eqv (a b : Finite k m) := conj (imp a b) (imp b a)
def truth (j : Fin k) : Finite k m := neg (conj (play j) (neg (play j)))
def event (j : Fin k) (a : Finite k m) := untilF (truth j) a
def always (j : Fin k) (a : Finite k m) := neg (event j (neg a))
def final (j : Fin k) : Finite k m := neg (next (truth j))
def atEnd (j : Fin k) (a : Finite k m) := event j (conj (final j) a)
def all (j : Fin k) (a : Nat → Finite k m) : Nat → Finite k m
  | 0 => truth j
  | r+1 => conj (all j a r) (a r)

variable (y : Stream k) (e : Stream m) (n i : Nat) (j : Fin k)
    (a b : Finite k m)
theorem imp_iff : read y e n (imp a b) i ↔ (read y e n a i → read y e n b i) := by
  simp [imp,TraceGame.read]

theorem eqv_iff : read y e n (eqv a b) i ↔ (read y e n a i ↔ read y e n b i) :=
  (and_congr (imp_iff ..) (imp_iff ..)).trans (iff_def ..).symm

theorem truth_iff : read y e n (truth j) i := by
  simp [truth,TraceGame.read]

theorem event_iff : read y e n (event j a) i ↔
    ∃ t, i ≤ t ∧ t ≤ n ∧ read y e n a t := by
  constructor
  · rintro ⟨t,h,l,p,_⟩
    exact ⟨t,h,l,p⟩
  · rintro ⟨t,h,l,p⟩
    exact ⟨t,h,l,p,fun _ _ _ => truth_iff y e n _ j⟩

theorem always_iff : read y e n (always j a) i ↔
    ∀ t, i ≤ t → t ≤ n → read y e n a t := by
  rw [always,TraceGame.read,event_iff]
  simp only [TraceGame.read,not_exists,not_and,Classical.not_not]

theorem final_iff : read y e n (final j) i ↔ n ≤ i := by
  rw [final,TraceGame.read,TraceGame.read,and_iff_left (truth_iff y e n _ j),Nat.not_lt]

theorem end_iff (l : i ≤ n) : read y e n (atEnd j a) i ↔ read y e n a n := by
  rw [atEnd,event_iff]
  constructor
  · rintro ⟨t,_,b,h,p⟩
    have eq := Nat.le_antisymm b ((final_iff ..).mp h)
    exact eq ▸ p
  · exact fun p => ⟨n,l,Nat.le_refl _,(final_iff ..).mpr (Nat.le_refl _),p⟩

theorem all_iff (a : Nat → Finite k m) (r : Nat) :
    read y e n (all j a r) i ↔ ∀ t, t < r → read y e n (a t) i := by
  induction r with
  | zero =>
    exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => truth_iff y e n _ j⟩
  | succ r ih =>
    rw [all,TraceGame.read,ih]
    constructor
    · rintro ⟨p,q⟩ t l
      by_cases h : t = r
      · exact h.symm ▸ q
      · exact p t (by omega)
    · exact fun p => ⟨fun t h => p t (Nat.lt_succ_of_lt h),p r (Nat.lt_succ_self _)⟩

theorem all_bound {a : Nat → Finite k m} {r d : Nat} (h : ∀ t, t < r → size (a t) ≤ d) :
    size (all j a r) ≤ 5+r*(d+1) := by
  induction r with
  | zero => simp [all,truth,size]
  | succ r ih =>
    have u := ih fun t l => h t (Nat.lt_succ_of_lt l)
    have v := h r (Nat.lt_succ_self _)
    rw [all,size,Nat.succ_mul]
    omega

end Syntax

namespace Address
open Syntax TraceGame.Finite
variable (a : Nat → Fin k) (r : Nat) (y : Stream k) (e : Stream m) (n : Nat)

def carryAt (j : Nat) : Finite k m := all (a 0) (fun t => play (a t)) j

def step (j : Nat) : Finite k m :=
  eqv (next (play (a j))) (neg (eqv (play (a j)) (carryAt a j)))

def counter : Finite k m :=
  conj (all (a 0) (fun j => neg (play (a j))) r)
    (always (a 0) (imp (next (truth (a 0))) (all (a 0) (step a) r)))

def Counts : Prop := ∀ i, i ≤ n → ∀ j, j < r → (y i (a j) ↔ Binary.bit i j)

theorem step_iff (i j : Nat) (b : i < n) :
    read y e n (step a j) i ↔
    (y (i+1) (a j) ↔ ¬ (y i (a j) ↔ ∀ t, t < j → y i (a t))) := by
  rw [step,eqv_iff,TraceGame.read,TraceGame.read,and_iff_right b]
  apply iff_congr Iff.rfl
  apply not_congr
  rw [eqv_iff,carryAt,all_iff]
  exact Iff.rfl

theorem counter_iff : read y e n (counter a r) 0 ↔ Counts a r y n := by
  rw [counter,TraceGame.read,all_iff,always_iff]
  constructor
  · rintro ⟨ini,steps⟩ i
    induction i with
    | zero =>
      intro _ j l
      exact iff_of_false (ini j l) (Binary.zero j)
    | succ i ih =>
      intro b j l
      have h := ih (Nat.le_of_succ_le b)
      have run := (imp_iff ..).mp (steps i (Nat.zero_le _) (Nat.le_of_succ_le b))
        ⟨b,truth_iff y e n (i+1) (a 0)⟩
      have p := (step_iff a y e n i j b).mp ((all_iff ..).mp run j l)
      rw [Binary.increment]
      exact p.trans (not_congr (iff_congr (h j l)
        (forall_congr' fun t => forall_congr' fun lt => h t (Nat.lt_trans lt l))))
  · intro h
    constructor
    · intro j l u
      exact Binary.zero j ((h 0 (Nat.zero_le _) j l).mp u)
    · intro i _ b
      apply (imp_iff ..).mpr
      intro nx
      have lt : i < n := nx.1
      apply (all_iff ..).mpr
      intro j l
      apply (step_iff a y e n i j lt).mpr
      exact ((h _ lt j l).trans (Binary.increment i j)).trans
        (not_congr (iff_congr (h _ b j l).symm
          (forall_congr' fun t => forall_congr' fun u => (h i b t (Nat.lt_trans u l)).symm)))

def same : Finite k m :=
  all (a 0) (fun j => eqv (play (a j)) (atEnd (a 0) (play (a j)))) r

def previous : Finite k m :=
  conj (same a r) (next (untilF (neg (same a r)) (final (a 0))))

def audit (rule : Finite k m) := always (a 0) (imp (previous a r) rule)

theorem same_iff (c : Counts a r y n) (i : Nat) (h : i ≤ n) :
    read y e n (same a r) i ↔ i % (2^r) = n % (2^r) := by
  rw [same,all_iff,← Binary.same_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro b
  rw [eqv_iff,end_iff _ _ _ _ _ _ h]
  exact iff_congr (c i h j b) (c n (Nat.le_refl _) j b)

theorem previous_iff (c : Counts a r y n) (i : Nat) (h : i ≤ n) :
    read y e n (previous a r) i ↔ i + 2^r = n := by
  rw [previous,TraceGame.read,same_iff a r y e n c i h,TraceGame.read,
    ← Binary.previous_iff n i (2^r) (Nat.two_pow_pos _)]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨l,j,_,u,q,z⟩
    have eq := Nat.le_antisymm u ((final_iff ..).mp q)
    subst j
    exact ⟨l,fun t b d a' =>
      z t b d ((same_iff a r y e n c t (Nat.le_of_lt d)).mpr a')⟩
  · rintro ⟨l,p⟩
    exact ⟨l,n,l,Nat.le_refl _,(final_iff ..).mpr (Nat.le_refl _),
      fun t b d q => p t b d ((same_iff a r y e n c t (Nat.le_of_lt d)).mp q)⟩

theorem audit_iff (c : Counts a r y n) (rule : Finite k m) :
    read y e n (audit a r rule) 0 ↔ ∀ i, i + 2^r = n → read y e n rule i := by
  rw [audit,always_iff]
  constructor
  · intro p i eq
    have h : i ≤ n := Nat.le.intro eq
    exact (imp_iff ..).mp (p i (Nat.zero_le _) h) ((previous_iff a r y e n c i h).mpr eq)
  · intro p i _ h
    exact (imp_iff ..).mpr fun q => p i ((previous_iff a r y e n c i h).mp q)

def build (f rule : Finite k m) := test (conj (counter a r) f) (audit a r rule)

def Game (f rule : Finite k m) :=
  ∃ τ : Stream m → Stream k, Strict τ ∧ ∀ e, ∃ n,
    Counts a r (τ e) n ∧ read (τ e) e n f 0 ∧
    ∀ i, i + 2^r ≤ n → read (τ e) e (i + 2^r) rule i

theorem build_iff (f rule : Finite k m) : Realizable (build a r f rule) ↔ Game a r f rule := by
  rw [build,← certify]
  constructor
  · rintro ⟨τ,s,h⟩
    refine ⟨τ,s,?_⟩
    intro w
    obtain ⟨n,⟨p,q⟩,z⟩ := h w
    have c := (counter_iff ..).mp p
    refine ⟨n,c,q,?_⟩
    intro i l
    have t : Counts a r (τ w) (i + 2^r) := fun j b => c _ (Nat.le_trans b l)
    exact (audit_iff a r (τ w) w _ t rule).mp (z _ l) i rfl
  · rintro ⟨τ,s,h⟩
    refine ⟨τ,s,?_⟩
    intro w
    obtain ⟨n,c,q,z⟩ := h w
    refine ⟨n,⟨(counter_iff ..).mpr c,q⟩,?_⟩
    intro t l
    have d : Counts a r (τ w) t := fun j b => c _ (Nat.le_trans b l)
    apply (audit_iff a r (τ w) w t d rule).mpr
    rintro i rfl
    exact z i l


theorem carry_size (j : Nat) : size (carryAt (m := m) a j) ≤ 5+j*2 :=
  all_bound (d := 1) (a 0) (fun _ _ => Nat.le_refl _)

theorem step_size (j : Nat) : size (step (m := m) a j) ≤ 51+8*j := by
  have c := carry_size (m := m) a j
  simp only [step,eqv,imp,size]
  omega

theorem counter_size : size (counter (m := m) a r) ≤ 28+3*r+r*(52+8*r) := by
  have u := all_bound (r := r) (d := 2) (a 0)
    (a := fun j => neg (play (a j) : Finite k m)) (fun _ _ => Nat.le_refl _)
  have v := all_bound (r := r) (d := 51+8*r) (a 0) (a := step (m := m) a)
    (fun j h => by have p := step_size (m := m) a j; omega)
  rw [show 51+8*r+1 = 52+8*r by omega] at v
  simp only [counter,always,event,imp,truth,size]
  omega

theorem same_size : size (same (m := m) a r) ≤ 5+r*40 := by
  apply all_bound (d := 39) (a 0)
  intro j _
  simp only [eqv,imp,atEnd,event,final,truth,size]
  decide

theorem audit_size (rule : Finite k m) :
    size (audit a r rule) ≤ size rule + 80*r + 32 := by
  have c := same_size (m := m) a r
  simp only [audit,always,event,imp,previous,final,truth,size]
  omega

theorem build_size (f rule : Finite k m) :
    size (build a r f rule) ≤ size f + size rule + 87 + 83*r + r*(52+8*r) := by
  have c := counter_size (m := m) a r
  have u := audit_size a r rule
  rw [build,test_size,size]
  omega

end Address

theorem Binary.carry_iff (i r : Nat) : Binary.carry i r ↔ i % (2^r) + 1 = 2^r := by
  induction r generalizing i with
  | zero => simp [Binary.carry,Nat.not_lt_zero,Nat.mod_one]
  | succ r ih =>
    rw [Binary.carry_succ,ih,Nat.pow_succ,Nat.mul_comm (2^r),Nat.mod_mul]
    omega

namespace Row
variable {w : Nat}

/-- Elapsed complete rows are the only environment moves visible to y. -/
def StrictRows (w : Nat) (y : Stream m → Stream k) :=
  ∀ e u i, Past e u (i/w) → ∀ j, y e i j ↔ y u i j

def edge (w i : Nat) := i % w + 1 = w
def tip (w q : Nat) := w*q + (w-1)

theorem tip_edge (p : 0 < w) (q : Nat) : edge w (tip w q) := by
  unfold edge tip
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  omega

theorem tip_div (p : 0 < w) (q : Nat) : tip w q / w = q := by
  unfold tip
  rw [Nat.mul_add_div p,Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem bounds (p : 0 < w) (i : Nat) :
    i ≤ tip w (i/w) ∧ tip w (i/w) < i+w := by
  have h := Nat.div_add_mod i w
  have m := Nat.mod_lt i p
  unfold tip
  omega

theorem edge_min (p : 0 < w) {i t : Nat} (h : i ≤ t) (b : edge w t) :
    tip w (i/w) ≤ t := by
  apply Nat.le_of_not_gt
  intro l
  have d := tip_edge p (i/w)
  unfold edge at b d
  have eq : t%w = tip w (i/w)%w := by omega
  have g := Binary.gap l eq
  have u := (bounds p i).2
  omega

def sample (w : Nat) (u : Stream m) : Stream m := fun q => u (tip w q)
def schedule (w : Nat) (e : Stream m) : Stream m :=
  fun i => if i%w + 1 = w then e (i/w) else fun _ => False

theorem sample_schedule (p : 0 < w) (e : Stream m) : sample w (schedule w e) = e := by
  funext q
  have h : tip w q % w + 1 = w := tip_edge p q
  simp only [sample,schedule,if_pos h,tip_div p]

theorem sample_strict (p : 0 < w) {τ : Stream m → Stream k} (s : StrictRows w τ) :
    Strict (fun u => τ (sample w u)) := by
  intro u v i b
  apply s
  intro q l
  have h := Nat.mul_le_mul_right w l
  have g := Nat.div_mul_le_self i w
  rw [Nat.succ_mul,Nat.mul_comm q w] at h
  exact b (tip w q) (by unfold tip; omega)

theorem schedule_strict (p : 0 < w) {σ : Stream m → Stream k} (s : Strict σ) :
    StrictRows w (fun e => σ (schedule w e)) := by
  intro e u i b
  apply s
  intro j l
  by_cases d : j%w + 1 = w
  · have h : j/w < i/w := by
      apply (Nat.le_div_iff_mul_le p).mpr
      rw [Nat.succ_mul,Nat.mul_comm (j/w) w]
      have z := Nat.div_add_mod j w
      omega
    simp only [schedule,if_pos d]
    exact b _ h
  · simp only [schedule,if_neg d,iff_self,implies_true]

end Row

/-- Propositional syntax for cell encodings. There are no temporal connectives
    and no function-valued predicates hidden in an instance. -/
inductive Expr (α : Type) where
  | atom (x : α)
  | neg (a : Expr α)
  | both (a b : Expr α)

namespace Expr
variable {α : Type}

def eval (v : α → Prop) : Expr α → Prop
  | .atom x => v x
  | .neg a => ¬eval v a
  | .both a b => eval v a ∧ eval v b

def emit (atomF : α → Finite k m) : Expr α → Finite k m
  | .atom x => atomF x
  | .neg a => .neg (emit atomF a)
  | .both a b => .conj (emit atomF a) (emit atomF b)

def weight : Expr α → Nat
  | .atom _ => 1
  | .neg a => weight a+1
  | .both a b => weight a+weight b+1

theorem emit_iff (f : Expr α) {atomF : α → Finite k m} {v : α → Prop}
    {y : Stream k} {e : Stream m} {n i : Nat}
    (h : ∀ x, read y e n (atomF x) i ↔ v x) :
    read y e n (emit atomF f) i ↔ eval v f := by
  induction f with
  | atom x => exact h x
  | neg _ ih => exact not_congr ih
  | both _ _ ih jh => exact and_congr ih jh

theorem emit_size (f : Expr α) {atomF : α → Finite k m} {d : Nat}
    (p : 0 < d) (h : ∀ x, size (atomF x) ≤ d) :
    size (emit atomF f) ≤ weight f * d := by
  induction f with
  | atom x => simpa only [emit,weight,Nat.one_mul] using h x
  | _ => simp only [emit,weight,size,Nat.add_mul,Nat.one_mul]; omega
end Expr

/-- A row has width 2^r. All constraints are finite Boolean expressions
    on one cell, two adjacent cells, or a vertical pair and the environment
    move made after the upper row. -/
structure Arena (k m : Nat) where
  initial : Expr (Fin k)
  cell : Expr (Fin k)
  across : Expr (Fin k ⊕ Fin k)
  update : Expr (Fin k ⊕ Fin k ⊕ Fin m)
  target : Expr (Fin k)

namespace Arena
def join {α β γ : Type} (left : α → γ) (right : β → γ) : α ⊕ β → γ
  | .inl x => left x
  | .inr x => right x

open Syntax TraceGame.Finite Address Row
variable (A : Arena k m) (a : Nat → Fin k) (r : Nat)
    (y : Stream k) (e : Stream m) (n : Nat)

def Valid : Prop :=
  Counts a r y n ∧ edge (2^r) n ∧
  (∀ i, i < 2^r → A.initial.eval (y i)) ∧
  (∀ i, i ≤ n → A.cell.eval (y i) ∧
    (¬edge (2^r) i → A.across.eval (join (y i) (y (i+1))))) ∧
  (∃ i, i ≤ n ∧ A.target.eval (y i)) ∧
  ∀ i, i + 2^r ≤ n →
    A.update.eval (join (y i) (join (y (i+2^r)) (e (i/2^r))))

def Wins : Prop :=
  ∃ τ : Stream m → Stream k, StrictRows (2^r) τ ∧ ∀ u, ∃ t, A.Valid a r (τ u) u t

def boundary : Finite k m := carryAt a r

def response (j : Fin m) : Finite k m :=
  untilF (neg (boundary a r)) (conj (boundary a r) (reply j))

def unary (f : Expr (Fin k)) : Finite k m := f.emit play

def side : Finite k m := A.across.emit (join play (fun j => next (play j)))

def transfer : Finite k m :=
  A.update.emit (join play (join (fun j => atEnd (a 0) (play j)) (response a r)))

def first : Finite k m :=
  untilF (unary A.initial) (conj (boundary a r) (unary A.initial))

def consistency : Finite k m :=
  always (a 0) (conj (unary A.cell)
    (imp (neg (boundary a r)) (conj (next (truth (a 0))) A.side)))

def format : Finite k m :=
  conj (A.first a r) (conj (A.consistency a r) (event (a 0) (unary A.target)))

def reduceToFinite : Finite k (m+1) := build a r (A.format a r) (A.transfer a r)

theorem boundary_iff (c : Counts a r y n) (i : Nat) (h : i ≤ n) :
    read y e n (boundary a r) i ↔ edge (2^r) i := by
  rw [boundary,carryAt,all_iff,edge,← Binary.carry_iff]
  exact forall_congr' fun t => forall_congr' fun l => c i h t l

theorem response_iff (c : Counts a r y n) (i : Nat) (h : i + 2^r ≤ n) (j : Fin m) :
    read y e n (response a r j) i ↔ sample (2^r) e (i/2^r) j := by
  have p := Nat.two_pow_pos r
  obtain ⟨l,b⟩ := bounds p i
  have endN := Nat.le_trans (Nat.le_of_lt b) h
  have edgeAt := tip_edge p (i/2^r)
  have hit := (boundary_iff a r y e n c _ endN).mpr edgeAt
  constructor
  · rintro ⟨t,u,v,⟨q,z⟩,g⟩
    have d := (boundary_iff a r y e n c t v).mp q
    have eq := Nat.le_antisymm (edge_min p u d)
      (Nat.le_of_not_gt fun lt => g _ l lt hit)
    change e t j at z
    unfold sample
    rw [eq]
    exact z
  · intro q
    refine ⟨_,l,endN,⟨hit,q⟩,?_⟩
    intro t u v z
    have d := (boundary_iff a r y e n c t (Nat.le_trans (Nat.le_of_lt v) endN)).mp z
    exact Nat.not_le_of_gt v (edge_min p u d)

theorem unary_iff (f : Expr (Fin k)) (i : Nat) :
    read y e n (unary f) i ↔ f.eval (y i) :=
  f.emit_iff fun _ => Iff.rfl

theorem side_iff (i : Nat) (h : i < n) :
    read y e n A.side i ↔ A.across.eval (join (y i) (y (i+1))) := by
  apply Expr.emit_iff
  intro x
  cases x with
  | inl j => exact Iff.rfl
  | inr j => exact and_iff_right h

theorem transfer_iff (c : Counts a r y n) (i : Nat) (h : i + 2^r ≤ n) :
    read y e n (A.transfer a r) i ↔
    A.update.eval (join (y i) (join (y n) (sample (2^r) e (i/2^r)))) := by
  apply Expr.emit_iff
  intro x
  cases x with
  | inl j => exact Iff.rfl
  | inr x =>
    cases x with
    | inl j =>
      have b := Nat.le_trans (Nat.le_add_right i (2^r)) h
      exact end_iff y e n i (a 0) (play j) b
    | inr j => exact response_iff a r y e n c i h j

theorem first_iff (c : Counts a r y n) (d : edge (2^r) n) :
    read y e n (A.first a r) 0 ↔ ∀ i, i < 2^r → A.initial.eval (y i) := by
  have p := Nat.two_pow_pos r
  have tip0 (j : Nat) (h : edge (2^r) j) : 2^r - 1 ≤ j := by
    have l := edge_min p (Nat.zero_le j) h
    simpa only [tip,Nat.zero_div,Nat.mul_zero,Nat.zero_add] using l
  constructor
  · rintro ⟨j,_,l,⟨b,u⟩,v⟩ i h
    have g := tip0 j ((boundary_iff a r y e n c j l).mp b)
    apply (unary_iff y e n A.initial i).mp
    by_cases lt : i < j
    · exact v i (Nat.zero_le _) lt
    · have eq : i = j := by omega
      exact eq.symm ▸ u
  · intro h
    have l := tip0 n d
    have b : edge (2^r) (2^r - 1) := by
      simpa only [tip,Nat.mul_zero,Nat.zero_add] using tip_edge p 0
    refine ⟨_,Nat.zero_le _,l,⟨(boundary_iff a r y e n c _ l).mpr b,
      (unary_iff ..).mpr (h _ (by omega))⟩,?_⟩
    intro i _ lt
    exact (unary_iff ..).mpr (h i (by omega))

theorem consistency_iff (c : Counts a r y n) :
    read y e n (A.consistency a r) 0 ↔
    edge (2^r) n ∧ ∀ i, i ≤ n → A.cell.eval (y i) ∧
      (¬edge (2^r) i → A.across.eval (join (y i) (y (i+1)))) := by
  rw [consistency,always_iff]
  constructor
  · intro p
    have stepAt (i : Nat) (h : i ≤ n) (b : ¬edge (2^r) i) :
        i < n ∧ read y e n A.side i := by
      have z := (imp_iff ..).mp (p i (Nat.zero_le _) h).2
        (fun u => b ((boundary_iff a r y e n c i h).mp u))
      exact ⟨z.1.1,z.2⟩
    refine ⟨Classical.byContradiction fun b =>
      Nat.lt_irrefl _ (stepAt n (Nat.le_refl _) b).1,?_⟩
    intro i h
    refine ⟨(unary_iff ..).mp (p i (Nat.zero_le _) h).1,?_⟩
    intro b
    obtain ⟨l,q⟩ := stepAt i h b
    exact (side_iff A y e n i l).mp q
  · rintro ⟨d,p⟩ i _ h
    refine ⟨(unary_iff ..).mpr (p i h).1,(imp_iff ..).mpr ?_⟩
    intro q
    have no : ¬edge (2^r) i := fun u => q ((boundary_iff a r y e n c i h).mpr u)
    have l : i < n := Nat.lt_of_le_of_ne h fun eq => no (eq.symm ▸ d)
    exact ⟨⟨l,truth_iff y e n (i+1) (a 0)⟩,(side_iff A y e n i l).mpr ((p i h).2 no)⟩

theorem valid_iff :
    A.Valid a r y (sample (2^r) e) n ↔
    Counts a r y n ∧ read y e n (A.format a r) 0 ∧
    ∀ i, i + 2^r ≤ n → read y e (i+2^r) (A.transfer a r) i := by
  have target : read y e n (event (a 0) (unary A.target)) 0 ↔
      ∃ i, i ≤ n ∧ A.target.eval (y i) := by
    rw [event_iff]
    simp only [Nat.zero_le,true_and,unary_iff]
  have vertical (c : Counts a r y n) (i : Nat) (l : i + 2^r ≤ n) :=
    transfer_iff A a r y e _ (fun j b => c j (Nat.le_trans b l)) i (Nat.le_refl _)
  constructor
  · rintro ⟨c,d,u,v,t,z⟩
    exact ⟨c,⟨(first_iff A a r y e n c d).mpr u,
      (consistency_iff A a r y e n c).mpr ⟨d,v⟩,target.mpr t⟩,
      fun i l => (vertical c i l).mpr (z i l)⟩
  · rintro ⟨c,⟨u,v,t⟩,z⟩
    obtain ⟨d,x⟩ := (consistency_iff A a r y e n c).mp v
    exact ⟨c,d,(first_iff A a r y e n c d).mp u,x,target.mp t,
      fun i l => (vertical c i l).mp (z i l)⟩

/-- A single move of the environment per row is enough. For the converse
    fix all its other bits at zero and replay the given move at the tip. -/
theorem reduction : A.Wins a r ↔ Realizable (A.reduceToFinite a r) := by
  rw [reduceToFinite,build_iff]
  have p := Nat.two_pow_pos r
  constructor
  · rintro ⟨τ,s,h⟩
    refine ⟨fun u => τ (sample (2^r) u),sample_strict p s,?_⟩
    intro u
    obtain ⟨t,z⟩ := h (sample (2^r) u)
    exact ⟨t,(valid_iff A a r _ u t).mp z⟩
  · rintro ⟨σ,s,h⟩
    refine ⟨fun u => σ (schedule (2^r) u),schedule_strict p s,?_⟩
    intro u
    obtain ⟨t,z⟩ := h (schedule (2^r) u)
    have v := (valid_iff A a r _ (schedule (2^r) u) t).mpr z
    rw [sample_schedule p] at v
    exact ⟨t,v⟩


theorem unary_size (f : Expr (Fin k)) : size (unary (m := m) f) ≤ f.weight := by
  simpa only [Nat.mul_one] using
    f.emit_size (atomF := fun j => (play j : Finite k m)) (d := 1) (Nat.zero_lt_succ _)
      (fun _ => Nat.le_refl _)

theorem side_size : size A.side ≤ A.across.weight * 2 := by
  unfold side
  apply A.across.emit_size (d := 2) (by decide)
  intro z
  cases z <;> simp [join,size]

theorem transfer_size : size (A.transfer a r) ≤ A.update.weight * (15+4*r) := by
  unfold transfer
  apply A.update.emit_size (d := 15+4*r) (by omega)
  intro z
  cases z with
  | inl j => simp only [join,size]; omega
  | inr x =>
    cases x with
    | inl j => simp only [join,atEnd,event,final,truth,size]; omega
    | inr j =>
      have h := carry_size (m := m) a r
      simp only [join,response,boundary,size]
      omega

theorem format_size : size (A.format a r) ≤ A.initial.weight*2+A.cell.weight+
    A.across.weight*2+A.target.weight+40+4*r := by
  have i := unary_size (m := m) A.initial
  have c := unary_size (m := m) A.cell
  have s := side_size A
  have t := unary_size (m := m) A.target
  have b := carry_size (m := m) a r
  simp only [format,first,consistency,always,event,imp,truth,boundary,size]
  omega

def weight := A.initial.weight+A.cell.weight+A.across.weight+A.update.weight+A.target.weight

theorem size_bound : size (A.reduceToFinite a r) ≤
    A.weight*(15+4*r) + 127 + 87*r + r*(52+8*r) := by
  have b := build_size a r (A.format a r) (A.transfer a r)
  have f := format_size A a r
  have t := transfer_size A a r
  have i := Nat.mul_le_mul_left A.initial.weight (show 2 ≤ 15+4*r by omega)
  have c := Nat.mul_le_mul_left A.cell.weight (show 1 ≤ 15+4*r by omega)
  have u := Nat.mul_le_mul_left A.across.weight (show 2 ≤ 15+4*r by omega)
  have z := Nat.mul_le_mul_left A.target.weight (show 1 ≤ 15+4*r by omega)
  unfold reduceToFinite
  simp only [weight,Nat.add_mul]
  omega

end Arena

/-- An actual instance carries only a finite list of address-bit positions.
    The filler index is used for Boolean constants, also at width one. -/
structure Input (k m r : Nat) where
  arena : Arena k m
  filler : Fin k
  address : Fin r → Fin k

namespace Input
open Blocks Integration Decision Singleton Repair
variable {r : Nat} (D : Input k m r) {I : Type}

def index (j : Nat) := if h : j < r then D.address ⟨j,h⟩ else D.filler
def Wins := D.arena.Wins D.index r
def output := D.arena.reduceToFinite D.index r
def target := encode D.output

theorem correct : D.Wins ↔ Realizable D.output := D.arena.reduction D.index r

theorem complement [DecidableEq I] [Tableau.Enum I] (agent : I) :
    D.Wins ↔ ¬Tableau.Sat (embed I D.target) := by
  rw [correct,determined,target,sat_tree agent,tree_iff]

theorem executable [DecidableEq I] [Tableau.Enum I] (agent : I) :
    Tableau.decideDTDS agent (embed I D.target) = false ↔ D.Wins :=
  (negative agent D.output).trans D.correct.symm

theorem old : Provable (sentence D.output) ↔ D.Wins :=
  (old_synthesis _).trans D.correct.symm

theorem repaired : Repaired (sentence D.output) ↔ D.Wins :=
  (repaired_synthesis _).trans D.correct.symm

def length := D.arena.weight + k + m + r + 1

def specBound (N : Nat) := N*(15+4*N)+127+87*N+N*(52+8*N)
def bound (N : Nat) := specBound N*(N+25) + N*(N+3) + (N+1)*20 + 4*N + 120

theorem output_size : size D.output ≤ specBound D.length := by
  have l : r ≤ D.length := by unfold length; omega
  have w : D.arena.weight ≤ D.length := by unfold length; omega
  have u := Nat.mul_le_mul w (show 15+4*r ≤ 15+4*D.length by omega)
  have v := Nat.mul_le_mul l (show 52+8*r ≤ 52+8*D.length by omega)
  have b := D.arena.size_bound D.index r
  unfold output specBound
  omega

theorem target_size : depth D.target = 2 ∧ nodes D.target ≤ bound D.length := by
  have u : k ≤ D.length := by unfold length; omega
  have v : m ≤ D.length := by unfold length; omega
  have l := Nat.mul_le_mul D.output_size (show k+25 ≤ D.length+25 by omega)
  have g := Nat.mul_le_mul u (show k+3 ≤ D.length+3 by omega)
  have b := quadratic D.output
  refine ⟨depth_two _,?_⟩
  unfold target bound
  omega

theorem target_lengths (I : Type) :
    (Tableau.parts (embed I D.target)).length ≤ bound D.length ∧
    count (sentence D.output) ≤ bound D.length + 1 := by
  have h := D.target_size.2
  rw [embed_size,sentence,count,one_size]
  exact ⟨h,Nat.succ_le_succ h⟩

end Input

namespace Tests

/-- If the writer can see the current flag, it can report the opposite
    value and split incompatible commitments at the very first round. -/
theorem advance_warning :
    let p : Finite 1 0 := .play 0
    ¬ Checked p (.neg p) ∧ EnvFirst (test p (.neg p)) := by
  dsimp only
  constructor
  · rintro ⟨τ,_,h⟩
    obtain ⟨n,q,g⟩ := h (Play.blank 0)
    exact g n (Nat.le_refl _) q
  · refine ⟨fun u i _ => ¬u i 0,fun _ _ i b _ => not_congr (b i (Nat.le_refl _) 0),?_⟩
    intro u
    refine ⟨0,(test_iff ..).mpr ?_⟩
    by_cases b : u 0 0
    · exact .inr ⟨⟨b,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,fun v => v b⟩
    · exact .inl ⟨fun i l => by rw [Nat.eq_zero_of_le_zero l]; exact b,b⟩

/-- The same conflict really is rejected when the flag is played second. -/
theorem no_advance_warning (p : Finite k m) : ¬Realizable (test p (.neg p)) := by
  intro h
  obtain ⟨τ,_,win⟩ := (certify ..).mpr h
  obtain ⟨n,q,g⟩ := win (Play.blank m)
  exact g n (Nat.le_refl _) q

/-- The initial row is never mistaken for a successor, even at width one. -/
theorem first_row (a : Nat → Fin k) (r : Nat) (y : Stream k) (e : Stream m)
    (n : Nat) (c : Address.Counts a r y n) (l : n < 2^r) (rule : Finite k m) :
    read y e n (Address.audit a r rule) 0 := by
  apply (Address.audit_iff a r y e n c rule).mpr
  intro i h
  omega

/-- At width one, a test at time n+1 inspects exactly the transition n → n+1. -/
theorem width_one (a : Nat → Fin k) (y : Stream k) (e : Stream m)
    (n : Nat) (rule : Finite k m) :
    read y e (n+1) (Address.audit a 0 rule) 0 ↔ read y e (n+1) rule n := by
  have c : Address.Counts a 0 y (n+1) :=
    fun _ _ _ l => False.elim (Nat.not_lt_zero _ l)
  rw [Address.audit_iff a 0 y e (n+1) c rule]
  simp

end Tests
end Challenge
end Foundations.TurnOrder
