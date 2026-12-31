import FieldRead
import ExpMap
import ColumnRows
import BridgeGates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Foundations.Machine.Bounded
open Tableau Breakpoint Breakpoint.Clock Recall
attribute [local instance] Enum.eqDec
variable {X : Type} {n : X → Nat} {a b : X → Word}

def markKey {f : BForm} {L : Jobs (Bridge.Row f)} (m : Lasso.Mark L) :=
  pair (Keys.vector m.1) (Front.bars m.2.val)

theorem fields_unique (p q r s : Word) : pair p q=pair r s ↔ p=r ∧ q=s := by
  unfold pair
  induction p generalizing r with
  | nil => cases r <;> simp [Fetch.field]
  | cons i p ih =>
    cases r with
    | nil => simp [Fetch.field]
    | cons j r => simp [Fetch.field,ih,and_assoc]

theorem markKey_inj {f : BForm} {L : Jobs (Bridge.Row f)} (u v : Lasso.Mark L) :
    markKey u=markKey v ↔ u=v := by
  rw [markKey,markKey,fields_unique,Keys.vector_injective]
  refine ⟨fun ⟨r,b⟩ => Prod.ext r (Fin.ext ?_),fun e => e ▸ ⟨rfl,rfl⟩⟩
  have z := congrArg List.length b
  rw [Front.bars_len,Front.bars_len] at z
  exact z

theorem concat_singleton {A : Type} (g : A → Bool) (r : List A) :
    Front.concat (fun t => [g t]) r = r.map g := by
  induction r <;> simp [Front.concat, *]

/-- Build the complete vector in the original enumeration order. Repeated
    entries are intentionally sent through the same first-hit lookup. -/
theorem readAll {A : X → Type} [∀ x, Enum (A x)] [∀ x, DecidableEq (A x)]
    {k : (x:X) → A x → Word} {v : X → Nat}
    (table : K n a (fun x => Sweep.pack (k x) Enum.vals))
    (bits : K n a b) (val : ∀ x, Bits.value (b x)=v x)
    (inj : ∀ x i j, k x i=k x j ↔ i=j) :
    K n a (fun x => Keys.vector (fun y : A x => Lasso.Code.lookup y Enum.vals (v x))) := by
  let l := fun x => Enum.vals (A:=A x)
  let get := fun x (y : A x) => Lasso.Code.lookup y (l x) (v x)
  let ix := fun z : Item l => z.1
  have listed : Listed n a k l := table
  have src := listed.item
  have m : Bit (fun z : Item l => n z.1) (withItem a k) (fun z => get z.1 z.2.val) :=
    readLookup (A:=fun z : Item l => A z.1) (k:=fun z => k z.1)
      (l:=fun z => l z.1) (z:=fun z => z.2.val) (v:=fun z => v z.1)
      (src.fst.thenK (table.pull ix)) (src.fst.thenK (bits.pull ix))
      (fun z => val z.1) src.snd (fun z => inj z.1)
  exact (listed.flat (o:=fun x y => [get x y]) m).eq
    (fun x => concat_singleton (get x) (l x))

variable {f : X → BForm} {L : (x:X) → Jobs (Bridge.Row (f x))}
    {i : (x:X) → Fin (2^Bridge.W (f x))}

theorem readCol {q : (x:X) → Bridge.Row (f x)} {j : (x:X) → Bridge.Col (f x)}
    (columns : K n a (fun x => Sweep.pack (Fragment.colKey (f:=f x)) Enum.vals))
    (row : K n a (fun x => Keys.vector (q x)))
    (key : K n a (fun x => Fragment.colKey (j x))) :
    Bit n a (fun x => q x (j x)) :=
  readVector (A:=fun x => Bridge.Col (f x)) (k:=fun x => Fragment.colKey (f:=f x))
    (z:=j) (q:=q) columns row key (fun _ => Fragment.col_inj)

theorem readLive (rows : K n a
      (fun x => Sweep.pack (fun q : Bridge.Row (f x) => Keys.vector q) Enum.vals))
    (bits : K n a (fun x => Bits.encode (i x))) :
    K n a (fun x => Keys.vector (Lasso.Code.decode (L x) (i x).val).live) :=
  readAll (A:=fun x => Bridge.Row (f x)) (k:=fun _ => Keys.vector)
    rows bits (fun x => Bits.value_encode (i x)) (fun _ => Keys.vector_injective)

theorem readDebt (rows : K n a
      (fun x => Sweep.pack (fun q : Bridge.Row (f x) => Keys.vector q) Enum.vals))
    (marks : K n a (fun x => Sweep.pack (markKey (L:=L x)) Enum.vals))
    (bits : K n a (fun x => Bits.encode (i x))) :
    K n a (fun x => Keys.vector (Lasso.Code.decode (L x) (i x).val).debt) := by
  obtain ⟨c,u,v⟩ := readSkip (A:=fun x => Bridge.Row (f x))
    (k:=fun _ => Keys.vector) (l:=fun _ => Enum.vals) rows bits (fun x => Bits.value_encode (i x))
  exact readAll (A:=fun x => Lasso.Mark (L x)) (k:=fun _ => markKey)
    marks u v (fun _ => markKey_inj)

theorem readRoot (rows : K n a
      (fun x => Sweep.pack (fun q : Bridge.Row (f x) => Keys.vector q) Enum.vals))
    (marks : K n a (fun x => Sweep.pack (markKey (L:=L x)) Enum.vals))
    (bits : K n a (fun x => Bits.encode (i x)))
    (defaultKey : K n a (fun x => markKey (L:=L x) (default,Fin.last _))) :
    K n a (fun x => markKey (Lasso.Code.decode (L x) (i x).val).root) := by
  obtain ⟨c,u,v⟩ := readSkip (A:=fun x => Bridge.Row (f x))
    (k:=fun _ => Keys.vector) (l:=fun _ => Enum.vals) rows bits (fun x => Bits.value_encode (i x))
  obtain ⟨d,p,q⟩ := readSkip (A:=fun x => Lasso.Mark (L x))
    (k:=fun _ => markKey) (l:=fun _ => Enum.vals) marks u v
  exact readFirst (A:=fun x => Lasso.Mark (L x)) (k:=fun _ => markKey)
    (l:=fun _ => Enum.vals) (z:=fun _ => (default,Fin.last _)) marks p q defaultKey

theorem readDefault (columns : K n a (fun x => Sweep.pack (Fragment.colKey (f:=f x)) Enum.vals))
    (jobs : K n a (fun x => Front.bars (L x).length)) :
    K n a (fun x => markKey (L:=L x) (default,Fin.last _)) := by
  let l := fun x => Enum.vals (A:=Bridge.Col (f x))
  have h : Listed n a (fun x => Fragment.colKey (f:=f x)) l := columns
  have r : K n a (fun x => Keys.vector (default : Bridge.Row (f x))) :=
    (h.flat (o:=fun _ _ => [false]) (h.item.lit [false])).eq
      (fun x => concat_singleton (default : Bridge.Row (f x)) (l x))
  exact r.pair jobs

end Foundations.Machine.Bounded
