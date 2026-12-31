import BreakpointSpace
set_option autoImplicit false
namespace Foundations.Breakpoint.Bits
variable {w : Nat}

/-- Little-endian fields. The empty field represents the only value at width zero. -/
def pack : Nat → Nat → List Bool
  | 0,_ => []
  | j+1,n => decide (n%2=1)::pack j (n/2)

def value : List Bool → Nat
  | [] => 0
  | b::t => (if b then 1 else 0)+2*value t

theorem pack_length (j n : Nat) : (pack j n).length = j := by
  induction j generalizing n <;> simp [pack, *]

theorem value_pack (j n : Nat) (h : n<2^j) : value (pack j n) = n := by
  induction j generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [pack,value];omega
  | succ j ih =>
    rw [Nat.pow_succ] at h
    rw [pack,value,ih _ (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem value_bound (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons,Nat.pow_succ,value]
    split <;> omega

theorem pack_value (xs : List Bool) : pack xs.length (value xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,pack,value]
    have a : ((if b then 1 else 0)+2*value xs)/2=value xs := by split <;> omega
    have e : decide (((if b then 1 else 0)+2*value xs)%2=1)=b := by
      cases b <;> simp <;> omega
    rw [a,e,ih]

def encode (x : Fin (2^w)) := pack w x.val

theorem length (x : Fin (2^w)) : (encode x).length = w := pack_length ..

theorem value_encode (x : Fin (2^w)) : value (encode x) = x.val :=
  value_pack w x.val x.isLt

theorem inj (x y : Fin (2^w)) : encode x = encode y ↔ x=y := by
  constructor
  · intro h
    apply Fin.ext
    rw [← value_encode x,← value_encode y,h]
  · intro h;rw [h]

def decode (xs : List Bool) : Fin (2^xs.length) := ⟨value xs,value_bound xs⟩

theorem encode_decode (xs : List Bool) : encode (decode xs) = xs := pack_value xs

theorem room (j : Nat) : j < 2^j := by
  induction j with
  | zero => decide
  | succ j h => rw [Nat.pow_succ];omega

def digits (x : Fin (w+1)) := pack (w+1) x.val

theorem digits_length (x : Fin (w+1)) : (digits x).length = w+1 := pack_length ..

theorem value_digits (x : Fin (w+1)) : value (digits x) = x.val :=
  value_pack _ _ (Nat.lt_trans x.isLt (room _))

theorem digits_inj (x y : Fin (w+1)) : digits x = digits y ↔ x=y := by
  constructor
  · intro h
    apply Fin.ext
    rw [← value_digits x,← value_digits y,h]
  · intro h;rw [h]

theorem split {a b c d : List Bool} (h : a.length=b.length) :
    a++c=b++d ↔ a=b ∧ c=d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have z : a.length=b.length := Nat.succ.inj h
      simp only [List.cons_append,List.cons.injEq,ih z,and_assoc]

variable {a b : Nat}

/-- Interpret a field whose width has already been certified by the caller. -/
def unpack (xs : List Bool) (h : xs.length=w) : Fin (2^w) :=
  ⟨value xs,by rw [← h];exact value_bound xs⟩

theorem encode_unpack (xs : List Bool) (h : xs.length=w) : encode (unpack xs h)=xs := by
  change pack w (value xs)=xs
  rw [← h,pack_value]

def join (x : Fin (2^a)) (y : Fin (2^b)) : Fin (2^(a+b)) :=
  unpack (encode x ++ encode y) (by rw [List.length_append,length,length])

theorem encode_join (x : Fin (2^a)) (y : Fin (2^b)) :
    encode (join x y) = encode x ++ encode y := encode_unpack ..

theorem take_length (xs : List Bool) (i : Nat) (h : i≤xs.length) :
    (xs.take i).length=i := by
  have e := congrArg List.length (List.take_append_drop i xs)
  rw [List.length_append,List.length_drop] at e
  omega

def unjoin (z : Fin (2^(a+b))) : Fin (2^a) × Fin (2^b) :=
  (unpack ((encode z).take a) (take_length _ _ (by rw [length];omega)),
   unpack ((encode z).drop a) (by rw [List.length_drop,length];omega))

theorem join_unjoin (z : Fin (2^(a+b))) :
    join (unjoin z).1 (unjoin z).2=z := by
  rw [← inj,encode_join]
  simp only [unjoin,encode_unpack,List.take_append_drop]

theorem join_inj (x x' : Fin (2^a)) (y y' : Fin (2^b)) :
    join x y=join x' y' ↔ x=x' ∧ y=y' := by
  rw [← inj,encode_join,encode_join,split ((length x).trans (length x').symm),inj,inj]

theorem unjoin_join (x : Fin (2^a)) (y : Fin (2^b)) :
    unjoin (join x y)=(x,y) := by
  have h := (join_inj ..).mp (join_unjoin (join x y))
  exact Prod.ext h.1 h.2

/-- Scan low bits until a one occurs or the whole field is exhausted. -/
def isZero : List Bool → Bool
  | [] => true
  | false::xs => isZero xs
  | true::_ => false

theorem isZero_iff (xs : List Bool) : isZero xs = true ↔ value xs = 0 := by
  induction xs with
  | nil => exact iff_of_true rfl rfl
  | cons b xs ih =>
    cases b <;> simp [isZero,value,ih] <;> omega

theorem isZero_encode (x : Fin (2^w)) : isZero (encode x)=true ↔ x.val=0 := by
  rw [isZero_iff,value_encode]

theorem isZero_digits (x : Fin (w+1)) : isZero (digits x)=true ↔ x.val=0 := by
  rw [isZero_iff,value_digits]

/-- Borrow passes through zero bits and stops at the first one. -/
def borrow : List Bool → List Bool
  | [] => []
  | true::xs => false::xs
  | false::xs => true::borrow xs

theorem borrow_length (xs : List Bool) : (borrow xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [borrow,ih]

theorem borrow_pos (xs : List Bool) (h : 0<value xs) :
    value (borrow xs)+1=value xs := by
  induction xs with
  | nil => simp [value] at h
  | cons b xs ih =>
    cases b with
    | true => simp only [borrow,value,if_true,Bool.false_eq_true,if_false];omega
    | false =>
      simp only [borrow,value,Bool.false_eq_true,if_false,if_true] at h ⊢
      have e := ih (by omega)
      omega

theorem borrow_zero (xs : List Bool) (h : value xs=0) :
    value (borrow xs)+1=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true => simp [value] at h;omega
    | false =>
      simp only [borrow,value,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.pow_succ] at h ⊢
      have e := ih (by omega)
      omega

/-- Saturating predecessor. Use borrow alone for modular decrement. -/
def decrement (xs : List Bool) := if isZero xs then xs else borrow xs

theorem decrement_length (xs : List Bool) : (decrement xs).length=xs.length := by
  unfold decrement
  split
  · rfl
  · exact borrow_length xs

theorem value_decrement (xs : List Bool) : value (decrement xs) = value xs-1 := by
  unfold decrement
  split
  · rename_i h;rw [(isZero_iff _).mp h]
  · rename_i h
    have l : value xs≠0 := fun z => h ((isZero_iff _).mpr z)
    have e := borrow_pos xs (by omega)
    omega

theorem decrement_encode (x : Fin (2^w)) :
    decrement (encode x) = encode (w:=w) ⟨x.val-1,by omega⟩ := by
  have e := pack_value (decrement (encode x))
  rw [decrement_length,length,value_decrement,value_encode] at e
  exact e.symm

theorem decrement_digits (x : Fin (w+1)) :
    decrement (digits x) = digits (w:=w) ⟨x.val-1,by omega⟩ := by
  have e := pack_value (decrement (digits x))
  rw [decrement_length,digits_length,value_decrement,value_digits] at e
  exact e.symm

end Foundations.Breakpoint.Bits

