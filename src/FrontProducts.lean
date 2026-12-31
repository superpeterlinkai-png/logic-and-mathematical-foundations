import FrontValues
set_option autoImplicit false

namespace Foundations.Machine.Front
open Tableau Sweep
open Retain (add high positive promote)
variable {I A B : Type} {T r s : Nat}

def pairKey (x : A → Word) (y : B → Word) (z : A × B) := x z.1 ++ y z.2

theorem packed_product (x : A → Word) (y : B → Word) (xs : List A) (ys : List B) :
    pack (pairKey x y) (Enum.cross Prod.mk xs ys) =
    concat (fun i => concat (fun j => Fetch.field (x i ++ y j)) ys) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [Enum.cross,pack_append,pack_map,ih,concat,pack_cons]
    rfl

theorem pow_le (h : 64 ≤ T) (s : Nat) (u : 1 ≤ s) : T ≤ T^s := by
  have z := promote h u
  rw [Nat.pow_one] at z;exact z

theorem pow_big (h : 256 ≤ T) (s : Nat) (u : 1 ≤ s) : 256 ≤ T^s :=
  Nat.le_trans h (pow_le (by omega) s u)

theorem lift_bound {p : Retain.Test I} {d : Data I} {x : Word}
    (a : Writes p d x ((T^s)^r)) : Writes p d x (T^(s*r)) := by
  rw [Nat.pow_mul];exact a

variable [DecidableEq I]

theorem from_arg (h : 64 ≤ T) (d : Data I) (k : I) (x : Word)
    (w : d k=x) (a : x.length ≤ T^r) : Writes (var k) d x (T^(r+1)) := by
  have z := var_run d k
  rw [w] at z
  have v := high h r
  have u := positive h r
  exact z.weaken (by omega)

def product (i j : I) : Retain.Test I :=
  flat i (flat (some j) (wrap (append (var (some none)) (var none))))

theorem product_run (h : 64 ≤ T) (d : Data I) (i j : I) (x : A → Word) (y : B → Word)
    (xs : List A) (ys : List B) (a : d i=pack x xs) (b : d j=pack y ys)
    (l : (d i).length ≤ T^r) (u : (d j).length ≤ T^r) :
    Writes (product i j) d (pack (pairKey x y) (Enum.cross Prod.mk xs ys))
      (T^(3*r+5)) := by
  rw [packed_product,show 3*r+5=(r+3+r+1)+r+1 by omega]
  apply flat_high h d i x _ xs a l
  intro p hp
  apply flat_high (r:=r) (s:=r+3) h (add d (x p)) (some j) y _ ys b u
  intro q hq
  rw [a] at l
  rw [b] at u
  have first := from_arg h (add (add d (x p)) (y q)) (some none) (x p) rfl (Nat.le_trans (pack_key_bound x xs p hp) l)
  have second := from_arg h (add (add d (x p)) (y q)) none (y q) rfl (Nat.le_trans (pack_key_bound y ys q hq) u)
  have v := (first.cat second h).field h
  rw [Nat.max_self] at v
  exact v

def pair (p : Retain.Test I) (q : Retain.Test (Option I)) :=
  bind p (bind q (product (some none) none))

theorem pair_run [Enum A] [Enum B] (h : 64 ≤ T)
    {p : Retain.Test I} {q : Retain.Test (Option I)} {d : Data I}
    (x : A → Word) (y : B → Word)
    (a : Writes p d (pack x Enum.vals) (T^r))
    (b : Writes q (add d (pack x Enum.vals)) (pack y Enum.vals) (T^r)) :
    Writes (pair p q) d (pack (pairKey x y) Enum.vals) (T^(3*r+7)) := by
  let g := add (add d (pack x Enum.vals)) (pack y Enum.vals)
  have v := product_run (r:=r) h g (some none) none x y Enum.vals Enum.vals
    rfl rfl a.length b.length
  exact (a.chain (b.chain v h) h).raise h (by omega)

theorem vector_run [Enum A] [DecidableEq A] (h : 256 ≤ T) (hr : 1 ≤ r)
    {p : Retain.Test I} {d : Data I} (key : A → Word)
    (inj : ∀ x y, key x=key y ↔ x=y)
    (a : Writes p d (pack key Enum.vals) (T^r)) (b : 2^Bound.size A ≤ T) :
    Writes (bind p (Masks.all none)) d (pack Keys.vector (Enum.vals (A:=A → Bool)))
      (T^(r*13+1)) := by
  have e : 64 ≤ T := by omega
  have z := Masks.vectors (add d (pack key Enum.vals)) none key inj rfl
    (pow_big h r hr) a.length (Nat.le_trans b (pow_le e r hr))
  exact (a.chain (lift_bound z) e).raise e (by omega)

end Foundations.Machine.Front

