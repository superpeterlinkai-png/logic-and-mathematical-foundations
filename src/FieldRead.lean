import ExpBit
import SearchBits
import LassoCode

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Foundations.Machine.Bounded
open Tableau Breakpoint
variable {X : Type} {n : X → Nat} {a b : X → Word}

namespace Fields

inductive Mode where
  | skip | first | lookup

def done : Mode → Word → Word → Word
  | .skip,_,b => b
  | .first,z,_ => z
  | .lookup,_,_ => [false]

def hit : Mode → Word → Word → Word → Bool
  | .skip,_,_,_ => false
  | .first,_,_,b => b.head?.getD false
  | .lookup,z,k,_ => decide (z=k)

def answer : Mode → Word → Word → Word
  | .skip,_,_ => []
  | .first,k,_ => k
  | .lookup,_,b => [b.head?.getD false]

def scan (j : Mode) (z : Word) : List Word → Word → Word
  | [],d => done j z d
  | k::ks,d => if hit j z k d then answer j k d else scan j z ks (d.drop 1)

/-- The remaining keys and bits shrink independently. In particular a short
    bit field supplies zeroes for all later positions, even for an empty key. -/
structure Cursor (l : X → List Word) (b : X → Word) where
  x : X
  rem : List Word
  bits : Word
  bound : (Sweep.pack id rem).length ≤ (Sweep.pack id (l x)).length
  size : bits.length ≤ (b x).length

variable {l : X → List Word} (z : X → Word)
def env (u : Cursor l b) := pair (z u.x) (pair (Sweep.pack id u.rem) u.bits)
def tick (j : Mode) (u : Cursor l b) :=
  let k := u.rem.head?.getD []
  if u.rem.isEmpty then false::done j (z u.x) u.bits
  else if hit j (z u.x) k u.bits then false::answer j k u.bits
  else true::pair (z u.x) (pair (Sweep.pack id (u.rem.drop 1)) (u.bits.drop 1))

theorem route (j : Mode) (x : X) (r : List Word) (d : Word)
    (e : (Sweep.pack id r).length ≤ (Sweep.pack id (l x)).length)
    (p : d.length ≤ (b x).length) :
    Reach Cursor.x (env (l:=l) (b:=b) z) (tick z j) x
      (pair (z x) (pair (Sweep.pack id r) d)) (scan j (z x) r d) := by
  induction r generalizing d with
  | nil => exact Route.last ⟨⟨x,[],d,e,p⟩,rfl,rfl,rfl⟩
  | cons k r ih =>
    rw [scan]
    by_cases u : hit j (z x) k d=true
    · rw [if_pos u]
      exact Route.last ⟨⟨x,k::r,d,e,p⟩,rfl,rfl,by simp [tick,List.isEmpty,u]⟩
    · rw [if_neg u]
      refine Route.more ⟨⟨x,k::r,d,e,p⟩,rfl,rfl,?_⟩ (ih (d.drop 1) ?_ ?_)
      · simp [tick,List.isEmpty,u]
      · rw [Sweep.pack,List.length_append] at e
        omega
      · rw [List.length_drop]
        omega

theorem scan_ok (j : Mode) (table : K n a (fun x => Sweep.pack id (l x)))
    (bits : K n a b) (key : K n a z) :
    K n a (fun x => scan j (z x) (l x) (b x)) := by
  let ix := fun u : Cursor l b => u.x
  let N := fun u : Cursor l b => n u.x
  let S := env (l:=l) (b:=b) z
  have src : K N S (fun u => pair (z u.x) (pair (Sweep.pack id u.rem) u.bits)) :=
    K.source (Small.pair (l:=fun u : Cursor l b => z u.x)
      (r:=fun u : Cursor l b => pair (Sweep.pack id u.rem) u.bits)
      (key.size.pull ix) (Small.pair (l:=fun u => Sweep.pack id u.rem) (r:=fun u => u.bits)
        ((table.size.pull ix).le Cursor.bound) ((bits.size.pull ix).le Cursor.size)))
  have q := src.fst
  have data := src.snd.snd
  have rest := src.snd.fst
  have empty : Bit N S (fun u => u.rem.isEmpty) := by
    apply rest.empty.eq
    intro u
    cases u.rem with
    | nil => rfl
    | cons k r => cases k <;> rfl
  have parts : K N S (fun u => pair (u.rem.head?.getD []) (Sweep.pack id (u.rem.drop 1))) := by
    apply (empty.ite (rest.lit [false]) rest).eq
    intro u
    cases u.rem <;> rfl
  have found : Bit N S (fun u => hit j (z u.x) (u.rem.head?.getD []) u.bits) := by
    cases j with
    | skip => exact Bit.const q false
    | first => exact data.head
    | lookup => exact q.same parts.fst
  have yes : K N S (fun u => answer j (u.rem.head?.getD []) u.bits) := by
    cases j with
    | skip => exact q.lit []
    | first => exact parts.fst
    | lookup => exact data.head
  have stop : K N S (fun u => done j (z u.x) u.bits) := by
    cases j with
    | skip => exact data
    | first => exact q
    | lookup => exact q.lit [false]
  have step : K N S (tick z j) :=
    empty.ite (K.cons (Bit.const q false) stop)
      (found.ite (K.cons (Bit.const q false) yes)
        (K.cons (Bit.const q true) (q.pair (parts.snd.pair data.tail))))
  exact (key.pair (table.pair bits)).thenK (iterate (i:=ix) step
    (fun x => route z j x (l x) (b x) (Nat.le_refl _) (Nat.le_refl _)))

theorem as_keys {T : Type} (k : T → Word) (l : List T) :
    Sweep.pack k l = Sweep.pack id (l.map k) := by
  induction l <;> simp [Sweep.pack, *]

theorem aligned (d : Word) : Bits.value d=Lasso.Code.pack d := by
  induction d with
  | nil => rfl
  | cons c r ih => rw [Bits.value,Lasso.Code.pack,ih,Nat.add_comm]

theorem low (d : Word) : (Bits.value d).testBit 0=d.head?.getD false := by
  rw [aligned]
  cases d with
  | nil => rfl
  | cons c r => exact Lasso.Code.low c r

theorem high (d : Word) : Bits.value (d.drop 1)=Bits.value d/2 := by
  rw [aligned,aligned]
  cases d with
  | nil => rfl
  | cons c r => exact (Lasso.Code.high c r).symm

variable {T : Type}
theorem skip (k : T → Word) (l : List T) (d : Word) :
    Bits.value (scan .skip [] (l.map k) d)=Lasso.Code.skip l (Bits.value d) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,scan,hit,Bool.false_eq_true,if_false,Lasso.Code.skip,ih,high]

theorem first (k : T → Word) (l : List T) (z : T) (d : Word) :
    scan .first (k z) (l.map k) d=k (Lasso.Code.first z l (Bits.value d)) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,scan,hit,answer,Lasso.Code.first,low,ih,high]
    split <;> rfl

theorem lookup [DecidableEq T] (k : T → Word) (l : List T) (z : T) (d : Word)
    (inj : ∀ i j, k i=k j ↔ i=j) :
    scan .lookup (k z) (l.map k) d=[Lasso.Code.lookup z l (Bits.value d)] := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,scan,hit,answer,Lasso.Code.lookup,low,ih,high,
      decide_eq_true_eq,inj]
    split <;> rfl

end Fields

variable {A : X → Type} {k : (x:X) → A x → Word} {l : (x:X) → List (A x)}
    {v : X → Nat} {z : (x:X) → A x}

theorem readSkip (table : K n a (fun x => Sweep.pack (k x) (l x)))
    (bits : K n a b) (val : ∀ x, Bits.value (b x)=v x) :
    ∃ c, K n a c ∧ ∀ x, Bits.value (c x)=Lasso.Code.skip (l x) (v x) := by
  let r := fun x => (l x).map (k x)
  have p : K n a (fun x => Sweep.pack id (r x)) := table.eq (fun x => Fields.as_keys ..)
  exact ⟨_, Fields.scan_ok (l:=r) (fun _ => []) .skip p bits (table.lit []),
    fun x => by rw [← val x]; exact Fields.skip ..⟩

theorem readFirst (table : K n a (fun x => Sweep.pack (k x) (l x)))
    (bits : K n a b) (val : ∀ x, Bits.value (b x)=v x)
    (key : K n a (fun x => k x (z x))) :
    K n a (fun x => k x (Lasso.Code.first (z x) (l x) (v x))) := by
  let r := fun x => (l x).map (k x)
  have p : K n a (fun x => Sweep.pack id (r x)) := table.eq (fun x => Fields.as_keys ..)
  exact (Fields.scan_ok (l:=r) _ .first p bits key).eq
    (fun x => by rw [← val x]; exact Fields.first ..)

theorem readLookup [∀ x, DecidableEq (A x)]
    (table : K n a (fun x => Sweep.pack (k x) (l x)))
    (bits : K n a b) (val : ∀ x, Bits.value (b x)=v x)
    (key : K n a (fun x => k x (z x))) (inj : ∀ x i j, k x i=k x j ↔ i=j) :
    Bit n a (fun x => Lasso.Code.lookup (z x) (l x) (v x)) := by
  let r := fun x => (l x).map (k x)
  have p : K n a (fun x => Sweep.pack id (r x)) := table.eq (fun x => Fields.as_keys ..)
  exact (Fields.scan_ok (l:=r) _ .lookup p bits key).eq
    (fun x => by dsimp only; rw [← val x]; exact Fields.lookup _ _ _ _ (inj x))

theorem readVector [∀ x, Enum (A x)] [∀ x, DecidableEq (A x)]
    {q : (x:X) → A x → Bool} (table : K n a (fun x => Sweep.pack (k x) Enum.vals))
    (bits : K n a (fun x => Keys.vector (q x)))
    (key : K n a (fun x => k x (z x))) (inj : ∀ x i j, k x i=k x j ↔ i=j) :
    Bit n a (fun x => q x (z x)) := by
  have r := readLookup (A:=A) (k:=k) (l:=fun _ => Enum.vals) (z:=z)
    table bits (fun _ => rfl) key inj
  apply r.eq
  intro x
  rw [Fields.aligned, Keys.vector]
  exact Lasso.Code.lookup_pack (z x) Enum.vals (q x) [] (Enum.all _)
    |> fun e => by simpa only [List.append_nil] using e

end Foundations.Machine.Bounded
