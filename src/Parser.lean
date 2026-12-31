import BitSyntax

/- A parser for BitSyntax.packet. A successful prefix read leaves its suffix
   untouched. A failed read has no continuation and never backtracks. -/
set_option autoImplicit false
namespace Foundations.Parser
open Agency BitSyntax
variable {A B : Type} {m : Nat}

structure Result (A : Type) where
  out : Option (A × Bits)
  used : Nat

abbrev Scan (A : Type) := Bits → Result A

def ret (a : A) : Scan A := fun xs => ⟨some (a,xs),0⟩
def reject : Scan A := fun _ => ⟨none,0⟩

def follow (p : Scan A) (q : A → Scan B) : Scan B := fun xs =>
  let u := p xs
  match u.out with
  | none => ⟨none,u.used⟩
  | some (a,ys) =>
    let v := q a ys
    ⟨v.out,u.used+v.used⟩

theorem follow_iff (p : Scan A) (q : A → Scan B) (xs : Bits) (b : B) (zs : Bits) :
    (follow p q xs).out = some (b,zs) ↔
      ∃ a ys, (p xs).out = some (a,ys) ∧ (q a ys).out = some (b,zs) := by
  cases h : (p xs).out with
  | none => simp [follow,h]
  | some z => cases z; simp [follow,h,and_assoc]

theorem follow_ok (p : Scan A) (q : A → Scan B) {xs ys : Bits} {a : A}
    (h : (p xs).out = some (a,ys)) :
    (follow p q xs).out = (q a ys).out := by simp [follow,h]

/-- On success the charged bit reads equal the number of consumed bits.
    On failure no more than the number of available bits was read. -/
def Linear (p : Scan A) : Prop := ∀ xs, (p xs).used ≤ xs.length ∧
    ∀ a ys, (p xs).out = some (a,ys) → (p xs).used + ys.length = xs.length

theorem ret_linear (a : A) : Linear (ret a) := by simp [Linear,ret]
theorem reject_linear : Linear (reject (A:=A)) := by simp [Linear,reject]

theorem follow_linear {p : Scan A} {q : A → Scan B}
    (u : Linear p) (v : ∀ a, Linear (q a)) : Linear (follow p q) := by
  intro xs
  cases h : (p xs).out with
  | none => simp [follow,h,(u xs).1]
  | some z =>
    obtain ⟨a,ys⟩ := z
    have eq := (u xs).2 a ys h
    obtain ⟨le,s⟩ := v a ys
    simp only [follow,h]
    refine ⟨by omega,?_⟩
    intro b zs e
    have t := s b zs e
    omega

def prefixRun (extra : Nat) (f : Nat → Option Nat) (r : Result Nat) : Result Nat :=
  ⟨r.out.bind (fun z => (f z.1).bind fun a => some (a,z.2)),extra+r.used⟩

theorem prefix_iff (e : Nat) (f : Nat → Option Nat) (r : Result Nat) (a : Nat) (ys : Bits) :
    (prefixRun e f r).out = some (a,ys) ↔ ∃ b, r.out = some (b,ys) ∧ f b = some a := by
  simp only [prefixRun,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨b,zs⟩,eq,c,u,v⟩
    cases v
    exact ⟨b,eq,u⟩
  · rintro ⟨b,eq,u⟩
    exact ⟨(b,ys),eq,a,u,rfl⟩

theorem prefix_linear {p : Scan Nat} {xs : Bits} (e : Nat) (f : Nat → Option Nat)
    (h : (p xs).used ≤ xs.length ∧
      ∀ a ys, (p xs).out = some (a,ys) → (p xs).used + ys.length = xs.length) :
    (prefixRun e f (p xs)).used ≤ e+xs.length ∧
      ∀ a ys, (prefixRun e f (p xs)).out = some (a,ys) →
        (prefixRun e f (p xs)).used + ys.length = e+xs.length := by
  refine ⟨Nat.add_le_add_left h.1 _,?_⟩
  intro a ys u
  obtain ⟨b,z,_⟩ := (prefix_iff ..).mp u
  exact (Nat.add_assoc ..).trans (congrArg (Nat.add e) (h.2 b ys z))

def takeUnary : Scan Nat
  | [] => ⟨none,0⟩
  | false::xs => ⟨some (0,xs),1⟩
  | true::xs => prefixRun 1 (fun n => some (n+1)) (takeUnary xs)

/-- A leading zero in the most significant position is forbidden. -/
def joinBit (b : Bool) (n : Nat) : Option Nat :=
  let k := 2*n + (if b then 1 else 0)
  if k=0 then none else some k

def takeNat : Scan Nat
  | [] => ⟨none,0⟩
  | false::xs => ⟨some (0,xs),1⟩
  | [true] => ⟨none,1⟩
  | true::b::xs => prefixRun 2 (joinBit b) (takeNat xs)

theorem unary_linear : Linear takeUnary := by
  intro xs
  induction xs with
  | nil => simp [takeUnary]
  | cons b xs ih =>
    cases b with
    | false => simp [takeUnary,Nat.add_comm]
    | true =>
      rw [takeUnary,List.length_cons,show xs.length.succ=1+xs.length by omega]
      exact prefix_linear 1 _ ih

theorem nat_linear : Linear takeNat := by
  intro xs
  induction xs using takeNat.induct with
  | case1 => simp [takeNat]
  | case2 => simp [takeNat,Nat.add_comm]
  | case3 => simp [takeNat]
  | case4 b xs ih =>
    rw [takeNat,List.length_cons,List.length_cons,show xs.length.succ.succ=2+xs.length by omega]
    exact prefix_linear 2 _ ih

theorem unary_roundtrip (n : Nat) (xs : Bits) :
    (takeUnary (unary n xs)).out = some (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (prefix_iff ..).mpr ⟨n,ih,rfl⟩

theorem unary_sound (xs : Bits) (n : Nat) (ys : Bits)
    (h : (takeUnary xs).out = some (n,ys)) : xs = unary n ys := by
  induction xs generalizing n with
  | nil => contradiction
  | cons b xs ih =>
    cases b with
    | false => simp [takeUnary] at h; rw [← h.1,← h.2];rfl
    | true =>
      rw [takeUnary,prefix_iff] at h
      obtain ⟨k,eq,u⟩ := h
      rw [← Option.some.inj u,ih k eq]; rfl

theorem join_iff (b : Bool) (n k : Nat) :
    joinBit b n = some k ↔ k ≠ 0 ∧ k/2 = n ∧ decide (k%2 = 1) = b := by
  cases b <;> simp [joinBit] <;> try split
  all_goals first | omega | simp_all <;> omega

theorem nat_roundtrip (n : Nat) (xs : Bits) :
    (takeNat (put n xs)).out = some (n,xs) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    rw [put]
    split
    · subst n; rfl
    · rename_i ne
      rw [takeNat,prefix_iff]
      exact ⟨n/2,ih _ (Nat.div_lt_self (by omega) (by decide : 1<2)),
        (join_iff ..).mpr ⟨ne,rfl,rfl⟩⟩

theorem nat_sound (xs : Bits) (n : Nat) (ys : Bits)
    (h : (takeNat xs).out = some (n,ys)) : xs = put n ys := by
  induction xs using takeNat.induct generalizing n with
  | case1 | case3 => contradiction
  | case2 =>
    simp [takeNat] at h
    rw [← h.1,← h.2,put];simp
  | case4 b xs ih =>
    rw [takeNat,prefix_iff] at h
    obtain ⟨k,eq,u⟩ := h
    obtain ⟨ne,half,bit⟩ := (join_iff ..).mp u
    rw [put,dif_neg ne,half,bit,ih k eq]

/-- A returned number fits in the payload bits of its own field, including
    when that field lies in an input that fails at a later stage. -/
theorem nat_capacity (xs : Bits) (n : Nat) (ys : Bits)
    (h : (takeNat xs).out = some (n,ys)) :
    n < 2 ^ ((takeNat xs).used / 2) := by
  induction xs using takeNat.induct generalizing n with
  | case1 | case3 => contradiction
  | case2 =>
    simp [takeNat] at h
    rw [← h.1]
    exact Nat.pow_pos (by decide)
  | case4 b xs ih =>
    rw [takeNat,prefix_iff] at h
    obtain ⟨k,eq,u⟩ := h
    have half := ((join_iff ..).mp u).2.1
    have cap := ih k eq
    rw [takeNat]
    change n < 2 ^ ((2+(takeNat xs).used)/2)
    rw [show (2+(takeNat xs).used)/2 = (takeNat xs).used/2 + 1 by omega,Nat.pow_succ]
    omega

theorem unary_size (xs : Bits) (n : Nat) (ys : Bits)
    (h : (takeUnary xs).out = some (n,ys)) : (takeUnary xs).used = n+1 := by
  have u := (unary_linear xs).2 n ys h
  have e : xs.length = n+1+ys.length :=
    (congrArg List.length (unary_sound xs n ys h)).trans (unary_length n ys)
  omega

def unmode (m : Nat) : Nat → Option (Mode (Fin m))
  | 0 => some .box
  | 1 => some .grand
  | n+2 => if h : n/2 < m then
      if n%2 = 0 then some (.stit ⟨n/2,h⟩) else some (.ought ⟨n/2,h⟩)
    else none

theorem unmode_iff (n : Nat) (a : Mode (Fin m)) :
    unmode m n = some a ↔ n = mode a := by
  cases n with
  | zero => cases a <;> simp [mode,unmode] <;> omega
  | succ n =>
    cases n with
    | zero => cases a <;> simp [mode,unmode] <;> omega
    | succ n =>
      simp only [unmode]
      split
      · split <;> cases a <;> simp [mode,Fin.ext_iff] <;> omega
      · cases a <;> simp [mode] <;> omega

theorem unmode_roundtrip (a : Mode (Fin m)) : unmode m (mode a) = some a :=
  (unmode_iff ..).mpr rfl

def takeMode (m : Nat) : Scan (Mode (Fin m)) := follow takeNat fun n =>
  match unmode m n with
  | none => reject
  | some a => ret a

theorem mode_linear (m : Nat) : Linear (takeMode m) := by
  apply follow_linear nat_linear
  intro n
  cases unmode m n with
  | none => exact reject_linear
  | some a => exact ret_linear a

theorem mode_roundtrip (a : Mode (Fin m)) (xs : Bits) :
    (takeMode m (put (mode a) xs)).out = some (a,xs) := by
  rw [takeMode,follow_ok _ _ (nat_roundtrip ..),unmode_roundtrip];rfl

theorem mode_sound (xs : Bits) (a : Mode (Fin m)) (ys : Bits)
    (h : (takeMode m xs).out = some (a,ys)) : xs = put (mode a) ys := by
  rw [takeMode,follow_iff] at h
  obtain ⟨n,zs,e,u⟩ := h
  cases k : unmode m n with
  | none => simp [k,reject] at u
  | some b =>
    simp [k,ret] at u
    rw [nat_sound _ _ _ e,(unmode_iff ..).mp k,u.1,u.2]

variable {C : Type}
def one (p : Scan A) (f : A → B) : Scan B := follow p fun a => ret (f a)
def two (p : Scan A) (q : Scan B) (f : A → B → C) : Scan C := follow p fun a => one q (f a)

theorem one_linear {p : Scan A} (h : Linear p) (f : A → B) : Linear (one p f) :=
  follow_linear h fun _ => ret_linear _

theorem two_linear {p : Scan A} {q : Scan B} (h : Linear p) (k : Linear q) (f : A → B → C) :
    Linear (two p q f) := follow_linear h fun _ => one_linear k _

theorem one_iff (p : Scan A) (f : A → B) (xs : Bits) (b : B) (zs : Bits) :
    (one p f xs).out = some (b,zs) ↔ ∃ a, (p xs).out = some (a,zs) ∧ f a = b := by
  rw [one,follow_iff]
  simp only [ret,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ys,h,k,rfl⟩
    exact ⟨a,h,k⟩
  · rintro ⟨a,h,k⟩
    exact ⟨a,zs,h,k,rfl⟩

theorem two_iff (p : Scan A) (q : Scan B) (f : A → B → C) (xs : Bits) (c : C) (zs : Bits) :
    (two p q f xs).out = some (c,zs) ↔
      ∃ a ys b, (p xs).out = some (a,ys) ∧ (q ys).out = some (b,zs) ∧ f a b = c := by
  simp only [two,follow_iff,one_iff]
  constructor
  · rintro ⟨a,ys,h,b,k,u⟩
    exact ⟨a,ys,b,h,k,u⟩
  · rintro ⟨a,ys,b,h,k,u⟩
    exact ⟨a,ys,h,b,k,u⟩

theorem one_ok {p : Scan A} (f : A → B) {xs ys : Bits} {a : A}
    (h : (p xs).out = some (a,ys)) :
    (one p f xs).out = some (f a,ys) := (one_iff ..).mpr ⟨a,h,rfl⟩

theorem two_ok {p : Scan A} {q : Scan B} (f : A → B → C) {xs ys zs : Bits} {a : A} {b : B}
    (h : (p xs).out = some (a,ys)) (k : (q ys).out = some (b,zs)) :
    (two p q f xs).out = some (f a b,zs) := (two_iff ..).mpr ⟨a,ys,b,h,k,rfl⟩

def node (p : Scan (Formula (Fin m))) : Nat → Scan (Formula (Fin m))
  | 0 => one takeNat .atom
  | 1 => one p .neg
  | 2 => two p p .both
  | 3 => two (takeMode m) p .modal
  | 4 => one p .next
  | 5 => two p p .untilF
  | _ => reject

/-- Fuel bounds the depth of the next subtree. The right child consumes the
    suffix of its left sibling and receives the same depth allowance. -/
def body (m : Nat) : Nat → Scan (Formula (Fin m))
  | 0 => reject
  | n+1 => follow takeUnary (node (body m n))

theorem node_linear {p : Scan (Formula (Fin m))} (h : Linear p) (tag : Nat) :
    Linear (node p tag) := by
  unfold node
  split
  · exact one_linear nat_linear _
  · exact one_linear h _
  · exact two_linear h h _
  · exact two_linear (mode_linear m) h _
  · exact one_linear h _
  · exact two_linear h h _
  · exact reject_linear

theorem body_linear (m d : Nat) : Linear (body m d) := by
  induction d with
  | zero => exact reject_linear
  | succ d ih => exact follow_linear unary_linear (node_linear ih)

theorem body_sound (m d : Nat) (xs : Bits) (f : Formula (Fin m)) (ys : Bits)
    (h : (body m d xs).out = some (f,ys)) : xs = write f ys := by
  induction d generalizing xs f ys with
  | zero => contradiction
  | succ d ih =>
    rw [body,follow_iff] at h
    obtain ⟨tag,zs,t,e⟩ := h
    rw [unary_sound _ _ _ t]
    match tag with
    | 0 =>
      rw [node,one_iff] at e
      obtain ⟨i,k,rfl⟩ := e
      rw [write,nat_sound _ _ _ k]
    | 1 =>
      rw [node,one_iff] at e
      obtain ⟨a,k,rfl⟩ := e
      rw [write,ih _ _ _ k]
    | 2 =>
      rw [node,two_iff] at e
      obtain ⟨a,us,b,h1,h2,rfl⟩ := e
      rw [write,ih _ _ _ h1,ih _ _ _ h2]
    | 3 =>
      rw [node,two_iff] at e
      obtain ⟨a,us,b,h1,h2,rfl⟩ := e
      rw [write,mode_sound _ _ _ h1,ih _ _ _ h2]
    | 4 =>
      rw [node,one_iff] at e
      obtain ⟨a,k,rfl⟩ := e
      rw [write,ih _ _ _ k]
    | 5 =>
      rw [node,two_iff] at e
      obtain ⟨a,us,b,h1,h2,rfl⟩ := e
      rw [write,ih _ _ _ h1,ih _ _ _ h2]
    | _+6 => contradiction

theorem body_roundtrip (f : Formula (Fin m)) (xs : Bits) (d : Nat)
    (h : (Tableau.parts f).length ≤ d) : (body m d (write f xs)).out = some (f,xs) := by
  induction f generalizing d xs with
  | atom p =>
    cases d with
    | zero => simp [Tableau.parts] at h
    | succ d =>
      rw [write,body,follow_ok _ _ (unary_roundtrip ..),node]
      exact one_ok _ (nat_roundtrip ..)
  | neg f ih | next f ih =>
    simp only [Tableau.parts,List.length_cons] at h
    cases d with
    | zero => omega
    | succ d =>
      rw [write,body,follow_ok _ _ (unary_roundtrip ..),node]
      exact one_ok _ (ih _ _ (by omega))
  | modal a f ih =>
    simp only [Tableau.parts,List.length_cons] at h
    cases d with
    | zero => omega
    | succ d =>
      rw [write,body,follow_ok _ _ (unary_roundtrip ..),node]
      exact two_ok _ (mode_roundtrip ..) (ih _ _ (by omega))
  | both f g ih jh | untilF f g ih jh =>
    simp only [Tableau.parts,List.length_cons,List.length_append] at h
    cases d with
    | zero => omega
    | succ d =>
      rw [write,body,follow_ok _ _ (unary_roundtrip ..),node]
      exact two_ok _ (ih _ _ (by omega)) (jh _ _ (by omega))

/-- A successful parse stores the positive arity in the type of its formula. -/
structure Input where
  extra : Nat
  formula : Formula (Fin (extra+1))

def payload (d : Nat) : Nat → Scan Input
  | 0 => reject
  | k+1 => one (body (k+1) d) (Input.mk k)

theorem payload_linear (d m : Nat) : Linear (payload d m) := by
  cases m with
  | zero => exact reject_linear
  | succ k => exact one_linear (body_linear (k+1) d) _

def scan (xs : Bits) : Result Input := follow takeUnary (payload xs.length) xs

theorem scan_linear : Linear scan := fun xs =>
  follow_linear unary_linear (payload_linear xs.length) xs

def finish : Option (Input × Bits) → Option Input
  | some (v,[]) => some v
  | _ => none

/-- Charge one length pass and the individual bit reads of the prefix scanner. -/
def front (xs : Bits) : Meter.Run (Option Input) :=
  let n := xs.length
  let r := follow takeUnary (payload n) xs
  (finish r.out,n+r.used)

def parse (xs : Bits) := (front xs).1

theorem parse_some (xs : Bits) (v : Input) :
    parse xs = some v ↔ (scan xs).out = some (v,[]) := by
  change finish (scan xs).out = some v ↔ _
  cases (scan xs).out with
  | none => simp [finish]
  | some z =>
    obtain ⟨w,ys⟩ := z
    cases ys <;> simp [finish]

theorem roundtrip (k : Nat) (f : Formula (Fin (k+1))) :
    parse (packet f) = some ⟨k,f⟩ := by
  apply (parse_some ..).mpr
  have le : (Tableau.parts f).length ≤ (packet f).length := by
    rw [packet,unary_length]
    have u := (bytes f [] (Nat.le_refl _)).1
    omega
  rw [scan,packet,follow_ok _ _ (unary_roundtrip ..),payload]
  exact one_ok _ (body_roundtrip _ _ _ le)

theorem parse_iff (xs : Bits) (v : Input) : parse xs = some v ↔ xs = packet v.formula := by
  constructor
  · intro h
    rw [parse_some,scan,follow_iff] at h
    obtain ⟨n,zs,t,e⟩ := h
    rw [unary_sound _ _ _ t]
    cases n with
    | zero => contradiction
    | succ k =>
      rw [payload,one_iff] at e
      obtain ⟨f,a,rfl⟩ := e
      rw [body_sound _ _ _ _ _ a]; rfl
  · rintro rfl
    exact roundtrip _ _

theorem invalid (xs : Bits) : parse xs = none ↔ ¬∃ v : Input, xs = packet v.formula := by
  simp only [← parse_iff]
  cases parse xs <;> simp

theorem empty_header (f : Formula (Fin 0)) : parse (packet f) = none := by
  rw [invalid]
  rintro ⟨v,h⟩
  have e := (unary_eq ..).mp h
  exact Nat.noConfusion e.1

theorem front_bound (xs : Bits) : (front xs).2 ≤ 2 * xs.length := by
  change xs.length + (scan xs).used ≤ _
  have u := (scan_linear xs).1
  omega

theorem front_exact (xs : Bits) (v : Input) (h : parse xs = some v) :
    (front xs).2 = 2 * xs.length := by
  change xs.length + (scan xs).used = _
  have u := (scan_linear xs).2 v [] ((parse_some ..).mp h)
  simp only [List.length_nil] at u
  omega

/-- The search is called only after a complete, canonical parse. -/
def solve : Option Input → Meter.Bit
  | none => (false,0)
  | some v => TotalCost.program (Tableau.holders (0 : Fin (v.extra+1))) v.formula

def run (xs : Bits) : Meter.Bit := Meter.seq (front xs) solve

theorem run_eq (xs : Bits) :
    run xs = ((solve (parse xs)).1,(front xs).2+(solve (parse xs)).2+1) := rfl

theorem malformed (xs : Bits) (h : parse xs = none) :
    run xs = (false,(front xs).2+1) := by
  rw [run_eq,h];rfl

theorem correct (xs : Bits) :
    (run xs).1 = true ↔ ∃ v : Input, xs = packet v.formula ∧ Tableau.Sat v.formula := by
  rw [run_eq]
  simp only [← parse_iff]
  cases parse xs with
  | none => simp [solve]
  | some v =>
    simp only [solve,Option.some.injEq]
    rw [(encoded _ _).1]
    exact ⟨fun e => ⟨v,rfl,e⟩,by rintro ⟨_,rfl,e⟩; exact e⟩

theorem accepts (xs : Bits) :
    (run xs).1 = true ↔
      ∃ m : Nat, 0 < m ∧ ∃ f : Formula (Fin m), xs = packet f ∧ Tableau.Sat f := by
  rw [correct]
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨v.extra+1,Nat.zero_lt_succ _,v.formula,h,e⟩
  · rintro ⟨m,p,f,h,e⟩
    cases m with
    | zero => contradiction
    | succ k => exact ⟨⟨k,f⟩,h,e⟩

theorem search_bound (xs : Bits) :
    (solve (parse xs)).2 ≤ TotalCost.tower (6*xs.length+7) := by
  cases h : parse xs with
  | none => exact Nat.zero_le _
  | some v =>
    rw [(parse_iff ..).mp h]
    exact (encoded _ _).2

theorem tower_succ (a : Nat) :
    TotalCost.tower (a+1) = TotalCost.tower a * TotalCost.tower a := by
  unfold TotalCost.tower
  rw [Nat.pow_succ 2 a,Nat.mul_two,Nat.pow_add]

theorem bound (xs : Bits) : (run xs).2 ≤ TotalCost.tower (6*xs.length+8) := by
  have t : 6*xs.length+7 ≤ TotalCost.tower (6*xs.length+7) :=
    Nat.le_trans (Tableau.Bound.two_pow _) (Tableau.Bound.two_pow _)
  have a := front_bound xs
  have b := search_bound xs
  have h := Nat.mul_le_mul_left (TotalCost.tower (6*xs.length+7))
    (by omega : 2 ≤ TotalCost.tower (6*xs.length+7))
  rw [run_eq,show 6*xs.length+8=6*xs.length+7+1 by omega,tower_succ]
  dsimp only
  omega

end Foundations.Parser
