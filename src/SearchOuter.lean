import SearchBits
set_option autoImplicit false
namespace Foundations.Breakpoint.Outer
variable {w : Nat}

abbrev Word (w : Nat) := Fin (2^w)
abbrev Counter (w : Nat) := Word ((w+w)+(w+w))

inductive Phase where
  | start | first | second | sa | ab | edge | ca | yes | no
  deriving DecidableEq

structure State (w : Nat) where
  counter : Counter w
  phase : Phase

def bits (w : Nat) := 4*w+4

def tag : Phase → Fin (2^4)
  | .start => 0 | .first => 1 | .second => 2
  | .sa => 3 | .ab => 4 | .edge => 5 | .ca => 6
  | .yes => 7 | .no => 8

def encode (u : State w) := Bits.encode u.counter ++ Bits.encode (tag u.phase)

theorem length (u : State w) : (encode u).length = bits w := by
  rw [encode,List.length_append,Bits.length,Bits.length,bits];omega

theorem inj (u v : State w) : encode u = encode v ↔ u=v := by
  have h (p q : Phase) : tag p = tag q ↔ p=q := by cases p <;> cases q <;> decide
  cases u;cases v
  rw [encode,encode,Bits.split ((Bits.length _).trans (Bits.length _).symm),Bits.inj,Bits.inj,h]
  rw [State.mk.injEq]

/-- The low field is the innermost cursor. Borrowing past it resets that
    field to its maximum and decrements the next cursor. -/
def fields (i : Counter w) : Word w × Word w × Word w × Word w :=
  let l := Bits.unjoin (Bits.unjoin i).1
  let h := Bits.unjoin (Bits.unjoin i).2
  (h.2,h.1,l.2,l.1)

theorem fields_join (s a b c : Word w) :
    fields (Bits.join (Bits.join c b) (Bits.join a s)) = (s,a,b,c) := by
  simp only [fields,Bits.unjoin_join]

inductive Query (w : Nat) where
  | start (s : Word w)
  | first (a : Word w)
  | second (b : Word w)
  | edge (b c : Word w)
  | path (x y : Word w)
  | stop (b : Bool)

def query (u : State w) : Query w :=
  let (s,a,b,c) := fields u.counter
  match u.phase with
  | .start => .start s
  | .first => .first a
  | .second => .second b
  | .sa => .path s a
  | .ab => .path a b
  | .edge => .edge b c
  | .ca => .path c a
  | .yes => .stop true
  | .no => .stop false

def cursor (w : Nat) : (k : Nat) → k ≤ 2^((w+w)+(w+w)) → State w
  | 0,_ => ⟨⟨0,Nat.two_pow_pos _⟩,.no⟩
  | k+1,h => ⟨⟨k,h⟩,.start⟩

def initial (w : Nat) := cursor w _ (Nat.le_refl _)

def retry (i : Counter w) := cursor w i.val (Nat.le_of_lt i.isLt)

def next : Phase → Phase
  | .start => .first | .first => .second | .second => .sa | .sa => .ab
  | .ab => .edge | .edge => .ca | .ca => .yes | p => p

def stepWith (u : State w) (ok : Bool) : State w :=
  match u.phase with
  | .yes | .no => u
  | p => if ok then ⟨u.counter,next p⟩ else retry u.counter

variable (D : Search (Fin (2^w))) [DecidableRel D.edge]
  [DecidablePred D.start] [DecidablePred D.first] [DecidablePred D.second]

def eval : Query w → Bool
  | .start s => decide (D.start s)
  | .first a => decide (D.first a)
  | .second b => decide (D.second b)
  | .path x y => D.reach w x y
  | .edge b c => decide (D.edge b c)
  | .stop b => b

def step (u : State w) := stepWith u (eval D (query u))

def run : Nat → State w → State w
  | 0,u => u
  | n+1,u => run n (step D u)

theorem run_add (n k : Nat) (u : State w) :
    run D (n+k) u = run D k (run D n u) := by
  induction n generalizing u with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem stopped (u : State w) (b : Bool) (e : query u = .stop b) : step D u = u := by
  obtain ⟨i,p⟩ := u
  cases p <;> first | rfl | contradiction

def passes (i : Counter w) :=
  let (s,a,b,c) := fields i
  decide (D.start s) && (decide (D.first a) && (decide (D.second b) &&
    (D.reach w s a && (D.reach w a b && (decide (D.edge b c) && D.reach w c a)))))

theorem scan_eq : scan (passes D) = D.check := by
  apply Bool.eq_iff_iff.mpr
  simp only [Search.check,scan_iff]
  constructor
  · rintro ⟨i,e⟩
    unfold passes at e
    cases a : fields i with
    | mk s p =>
      obtain ⟨x,b,c⟩ := p
      rw [a] at e
      exact ⟨s,x,b,c,e⟩
  · rintro ⟨s,a,b,c,e⟩
    refine ⟨Bits.join (Bits.join c b) (Bits.join a s),?_⟩
    rw [passes,fields_join]
    exact e

def Trial (i : Counter w) (p : Phase) (n : Nat) (result : Bool) :=
  ∃ t ≤ n, run D t ⟨i,p⟩ = if result then ⟨i,.yes⟩ else retry i

theorem continue_trial {i : Counter w} {q : Phase} {n : Nat} {b : Bool} (p : Phase)
    (yes : stepWith ⟨i,p⟩ true = ⟨i,q⟩) (no : stepWith ⟨i,p⟩ false = retry i)
    (h : Trial D i q n b) :
    Trial D i p (n+1) (eval D (query ⟨i,p⟩) && b) := by
  cases e : eval D (query ⟨i,p⟩) with
  | false =>
    refine ⟨1,Nat.succ_le_succ (Nat.zero_le n),?_⟩
    rw [run,step,e,no];rfl
  | true =>
    obtain ⟨t,l,a⟩ := h
    refine ⟨t+1,Nat.succ_le_succ l,?_⟩
    rw [run,step,e,yes,a]
    simp

theorem trial (i : Counter w) : Trial D i .start 7 (passes D i) := by
  have base : Trial D i .yes 0 true := ⟨0,Nat.le_refl _,rfl⟩
  have ca := continue_trial D .ca rfl rfl base
  have edge := continue_trial D .edge rfl rfl ca
  have ab := continue_trial D .ab rfl rfl edge
  have sa := continue_trial D .sa rfl rfl ab
  have b := continue_trial D .second rfl rfl sa
  have a := continue_trial D .first rfl rfl b
  have s := continue_trial D .start rfl rfl a
  simp only [Bool.and_true] at s
  exact s

theorem run_below (k : Nat) (h : k ≤ 2^((w+w)+(w+w))) :
    ∃ t ≤ 7*k, query (run D t (cursor w k h)) = .stop (below (passes D) k) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ k ih =>
    obtain ⟨t,l,r⟩ := trial D ⟨k,h⟩
    rw [show cursor w (k+1) h=⟨⟨k,h⟩,.start⟩ by rfl,below,dif_pos (show k<2^((w+w)+(w+w)) from h),Nat.mul_succ]
    by_cases a : passes D ⟨k,h⟩ = true
    · rw [if_pos a] at r ⊢
      exact ⟨t,by omega,by rw [r];rfl⟩
    · rw [if_neg a] at r ⊢
      obtain ⟨n,e,u⟩ := ih (Nat.le_of_lt (show k < 2^((w+w)+(w+w)) from h))
      exact ⟨t+n,by omega,by rw [run_add,r];exact u⟩

theorem run_check :
    ∃ t ≤ 7*2^(4*w), query (run D t (initial w)) = .stop D.check := by
  rw [← scan_eq,show 4*w=(w+w)+(w+w) by omega]
  exact run_below D _ (Nat.le_refl _)

theorem fits : bits w ≤ frame w := by unfold bits frame;omega

theorem encode_fields (i : Counter w) :
    let (s,a,b,c) := fields i
    Bits.encode i = (Bits.encode c ++ Bits.encode b) ++ (Bits.encode a ++ Bits.encode s) := by
  have part {j k : Nat} (v : Word (j+k)) :
      Bits.encode v = Bits.encode (Bits.unjoin v).1 ++ Bits.encode (Bits.unjoin v).2 := by
    rw [← Bits.encode_join,Bits.join_unjoin]
  dsimp only [fields]
  exact (part i).trans (by rw [part (Bits.unjoin i).1,part (Bits.unjoin i).2])

theorem encode_retry (i : Counter w) :
    encode (retry i) = Bits.decrement (Bits.encode i) ++
      Bits.encode (tag (if Bits.isZero (Bits.encode i) then .no else .start)) := by
  simp only [Bits.decrement_encode,Bits.isZero_encode]
  obtain ⟨n,h⟩ := i
  cases n with
  | zero => rw [if_pos rfl];rfl
  | succ n => rw [if_neg (Nat.succ_ne_zero n)];rfl

end Foundations.Breakpoint.Outer
