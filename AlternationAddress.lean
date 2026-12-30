import AlternationFixed
set_option autoImplicit false
namespace Foundations.Alternation.Print
open TurnOrder.Challenge Meter
variable {B A : Type}

/-! Unary division by two, low-bit extraction, and the addresses actually
    emitted for the finite input. Constructor counts are charged separately. -/

def halve : Nat → Run (Nat × Bool)
  | 0 => ((0,false),1)
  | 1 => ((0,true),1)
  | i+2 =>
    let z := halve i
    ((z.1.1+1,z.1.2),z.2+2)

theorem halved (i : Nat) :
    (halve i).1.1=i/2 ∧ (halve i).1.2=(i%2 == 1) ∧ (halve i).2 ≤ i+1 := by
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    match i with
    | 0 | 1 => decide
    | j+2 =>
      obtain ⟨a,b,c⟩ := ih j (by omega)
      rw [halve]
      simp only [a,b,show (j+2)%2=j%2 by omega]
      exact ⟨by omega,True.intro,by omega⟩

def digitCost (i : Nat) : Nat → Bit
  | 0 => ((halve i).1.2,(halve i).2)
  | j+1 => seq (halve i) (fun u => digitCost u.1 j)

theorem digit_ok (i j : Nat) :
    (digitCost i j).1=Tape.digit i j ∧ (digitCost i j).2 ≤ (j+1)*(i+2) := by
  induction j generalizing i with
  | zero =>
    rw [digitCost,Tape.digit]
    exact ⟨(halved i).2.1,Nat.le_trans (halved i).2.2 (by omega)⟩
  | succ j ih =>
    have h := ih (i/2)
    have b := Nat.mul_le_mul_left (j+1) (show i/2+2 ≤ i+2 by omega)
    have e := (halved i).2.2
    simp only [digitCost,seq,(halved i).1,h.1,Tape.digit]
    rw [Nat.succ_mul]
    exact ⟨True.intro,by omega⟩

def address (a : Nat → B) (i : Nat) : Nat → Run (Expr B)
  | 0 => (Tape.constE (a 0) true,1)
  | j+1 =>
    let u := address a i j
    let d := digitCost i j
    (.both u.1 (Tape.lit (.atom (a j)) d.1),u.2 + d.2 + 1)

def addressCost (n r : Nat) := 1+r*((r+1)*(n+2)+1)

theorem address_ok (a : Nat → B) (i k n r : Nat) (hi : i≤n) (hk : k≤r) :
    (address a i k).1=Tape.addr a i k ∧ (address a i k).2 ≤ 1+k*((r+1)*(n+2)+1) := by
  induction k with
  | zero => simp [address,Tape.addr]
  | succ k ih =>
    have old := ih (by omega)
    have d := digit_ok i k
    have b := Nat.mul_le_mul (show k+1 ≤ r+1 by omega) (show i+2 ≤ n+2 by omega)
    simp only [address,Tape.addr,old.1,d.1,Nat.succ_mul k]
    exact ⟨True.intro,by omega⟩

def word (a : Nat → B) (r : Nat) (blank : A) (f : A → Expr B) :
    Nat → List A → Run (Expr B)
  | _,[] => (f blank,1)
  | i,x::xs =>
    let tag := address a i r
    let w := word a r blank f (i+1) xs
    (Tape.condE tag.1 (f x) w.1,tag.2+w.2+1)

theorem word_ok (a : Nat → B) (r : Nat) (blank : A) (f : A → Expr B)
    (n i : Nat) (xs : List A) (fit : i+xs.length≤n) :
    (word a r blank f i xs).1=Tape.word a r blank f i xs ∧
    (word a r blank f i xs).2 ≤ 1+xs.length*(addressCost n r+1) := by
  induction xs generalizing i with
  | nil => simp [word,Tape.word]
  | cons x xs ih =>
    rw [List.length_cons] at fit
    have h := ih (i+1) (by omega)
    have d := address_ok a i r n r (by omega) (Nat.le_refl _)
    have e : (address a i r).2 ≤ addressCost n r := d.2
    simp only [word,Tape.word,d.1,h.1,List.length_cons,Nat.succ_mul]
    exact ⟨True.intro,by omega⟩

def zeros (a : Nat → B) : Nat → Expr B
  | 0 => Tape.constE (a 0) true
  | k+1 => .both (zeros a k) (.neg (.atom (a k)))

theorem zeros_eq (a : Nat → B) (r : Nat) : zeros a r = Tape.addr a 0 r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have h : Tape.digit 0 k = false := by
      cases e : Tape.digit 0 k with
      | false => rfl
      | true => exact False.elim (Binary.zero k ((Tape.digit_iff ..).mp e))
    rw [zeros,Tape.addr,h,ih]
    rfl

end Foundations.Alternation.Print
