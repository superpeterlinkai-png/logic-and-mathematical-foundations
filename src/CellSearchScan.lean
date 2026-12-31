import CellSearchBits

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Breakpoint Bits Front
variable {X : Type} {n : X → Nat} {a : X → Word} {w : X → Nat}

abbrev Index (w : X → Nat) := (x : X) × Fin (2^w x)
abbrev Ends (w : X → Nat) := (x : X) × Fin (2^w x) × Fin (2^w x)

def indexWord (a : X → Word) (i : Index w) := pair (a i.1) (encode i.2)
def endsWord (a : X → Word) (i : Ends w) := pair (a i.1) (pair (encode i.2.1) (encode i.2.2))

theorem K.width_small (h : K n a (fun x => bars (w x))) : Small n w :=
  h.size.le (fun x => Nat.le_of_eq (bars_len (w x)).symm)

namespace Binary
variable {k : Nat}

/-- The all-ones word starts a descending scan even at width zero. -/
theorem bars_value (k : Nat) : value (bars k) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bars,value,if_pos rfl,Nat.pow_succ]
    omega

def top (k : Nat) : Fin (2^k) := ⟨value (bars k),by have := bars_value k;omega⟩

theorem top_encode (k : Nat) : encode (top k) = bars k := by
  have a := pack_value (bars k)
  rw [bars_len] at a
  exact a

def scanStep (a : X → Word) (p : (x : X) → Fin (2^w x) → Bool) (i : Index w) : Word :=
  if p i.1 i.2 then [false,true]
  else if isZero (encode i.2) then [false,false]
  else true::pair (a i.1) (decrement (encode i.2))

theorem scanRoute (a : X → Word) (p : (x : X) → Fin (2^w x) → Bool) (x : X) :
    Reach Sigma.fst (indexWord a) (scanStep a p) x (pair (a x) (bars (w x))) [scan (p x)] := by
  have go (i : Nat) (h : i < 2^w x) :
      Reach Sigma.fst (indexWord a) (scanStep a p) x
        (pair (a x) (encode (w:=w x) ⟨i,h⟩)) [below (p x) (i+1)] := by
    induction i with
    | zero =>
      let v : Fin (2^w x) := ⟨0,h⟩
      have e : isZero (encode v) = true := (isZero_encode v).mpr rfl
      refine Route.last ⟨⟨x,v⟩,rfl,rfl,?_⟩
      rw [scanStep,below,dif_pos h,below]
      cases u : p x v <;> simp only [v] at u e <;> simp only [v,u,e] <;> rfl
    | succ i ih =>
      let v : Fin (2^w x) := ⟨i+1,h⟩
      have e : ¬ isZero (encode v) = true := fun z => Nat.succ_ne_zero i ((isZero_encode v).mp z)
      rw [below,dif_pos h]
      cases u : p x v with
      | true =>
        refine Route.last ⟨⟨x,v⟩,rfl,rfl,?_⟩
        rw [scanStep]
        change (if p x v then _ else _) = [false,true]
        rw [if_pos u]
      | false =>
        change Reach _ _ _ _ _ [below (p x) (i+1)]
        refine Route.more ⟨⟨x,v⟩,rfl,rfl,?_⟩ (ih (Nat.lt_of_succ_lt h))
        rw [scanStep]
        change (if p x v then _ else if isZero (encode v) then _ else
          true::pair (a x) (decrement (encode v))) = _
        rw [if_neg (by rw [u];decide),if_neg e,decrement_encode]
        rfl
  have run := go _ (top (w x)).isLt
  change Reach _ _ _ _ (pair (a x) (encode (top (w x)))) [below (p x) (value (bars (w x))+1)] at run
  rw [top_encode,bars_value] at run
  exact run

end Binary

/-- The bound concerns the width and each test, never the number 2^w
    of words traversed. One uniform test handles every encoded vertex. -/
theorem K.scan {p : (x : X) → Fin (2^w x) → Bool} (h : K n a (fun x => bars (w x)))
    (u : Bit (fun i : Index w => n i.1)
      (fun i => Bounded.pair (a i.1) (encode i.2)) (fun i => p i.1 i.2)) :
    Bit n a (fun x => Breakpoint.scan (p x)) := by
  have src : K (fun i : Index w => n i.1) (indexWord a)
      (fun i => Bounded.pair (a i.1) (encode i.2)) := K.source (K.input u)
  have base := src.fst
  have bits := src.snd
  have one := u.ite (src.lit [false,true]) (bits.isZero.ite
    (src.lit [false,false]) ((base.pair bits.decrement).mark true))
  exact ((K.source h.input).pair h).thenK
    (iterate (i:=Sigma.fst) (s:=indexWord a) (t:=Binary.scanStep a p) one (Binary.scanRoute a p))

end Foundations.Machine.Bounded
