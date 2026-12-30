import RetainScan
set_option autoImplicit false

namespace Foundations.Machine.Retain
open Tableau Sweep

variable {I A : Type} {p q : Test I} {x y : Bool} {d : Data I} {N r s : Nat}

def Fast (N r : Nat) (p : Test I) (d : Data I) (x : Bool) := Eval p d x (N^r)

theorem high (h : 64 ≤ N) (r : Nat) : 64 * N^r ≤ N^(r+1) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h

theorem positive (h : 64 ≤ N) (r : Nat) : 1 ≤ N^r := Nat.pow_pos (by omega)

theorem promote (h : 64 ≤ N) (e : r ≤ s) : N^r ≤ N^s :=
  Nat.pow_le_pow_right (by omega) e

theorem Fast.raise (h : 64 ≤ N) (e : r ≤ s) (a : Fast N r p d x) :
    Fast N s p d x := Eval.more a (promote h e)

theorem pair_cost (h : 64 ≤ N) (r s : Nat) : N^r + N^s + 4 ≤ N^(max r s+1) := by
  have a := promote h (Nat.le_max_left r s)
  have b := promote h (Nat.le_max_right r s)
  have c := positive h (max r s)
  have z := high h (max r s)
  omega

theorem Fast.conj (a : Fast N r p d x) (b : Fast N s q d y) (h : 64 ≤ N) :
    Fast N (max r s+1) (gate false p q) d (x && y) :=
  (Eval.and_run a b).more (pair_cost h r s)

theorem Fast.disj (a : Fast N r p d x) (b : Fast N s q d y) (h : 64 ≤ N) :
    Fast N (max r s+1) (gate true p q) d (x || y) :=
  (Eval.or_run a b).more (pair_cost h r s)

theorem Fast.flip (a : Fast N r p d x) (h : 64 ≤ N) :
    Fast N (r+1) (neg p) d (!x) := by
  have z := high h r
  have e := positive h r
  exact (Eval.neg_run a).more (by omega)

theorem packed_count (key : A → Word) (xs : List A) : xs.length ≤ (pack key xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [pack,List.length_append,List.length_cons,Fetch.width];omega

theorem quant_cost (h : 64 ≤ N) (r L M C : Nat) (l : L ≤ N) (m : M ≤ L) (c : C ≤ 1+L) :
    (15*L + 2*0 + N^r*C + 7 + 1 + 1) + 6*L + 2*M + 8 ≤ N^(r+2) := by
  have a : 1+L ≤ N*2 := by omega
  have b := Nat.mul_le_mul_left (N^r) (Nat.le_trans c a)
  rw [← Nat.mul_assoc,← Nat.pow_succ] at b
  have e := promote h (show 1 ≤ r+1 by omega)
  rw [Nat.pow_one] at e
  have z : 64*N^(r+1) ≤ N^(r+2) := high h (r+1)
  change N^r * C ≤ N^(r+1)*2 at b
  omega

def free (f : A → Meter.Bit) (x : A) : Meter.Bit := ((f x).1,0)

theorem free_some (f : A → Meter.Bit) (xs : List A) :
    (Meter.someB (free f) xs).1 = (Meter.someB f xs).1 := by
  rw [Bool.eq_iff_iff,Meter.some_iff,Meter.some_iff];rfl

theorem free_all (f : A → Meter.Bit) (xs : List A) :
    (!(Meter.someB (fun x => Meter.inv (f x)) xs).1) = (Meter.allB f xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Meter.someB,Meter.either,Meter.inv,Meter.allB,Meter.both,
      Bool.not_or,Bool.not_not] at ih ⊢
    rw [ih]

variable [DecidableEq I]

def any (k : I) (p : Test (Option I)) : Test I :=
  scan k (.seq (sieve (one.link p.code)) output) p.enum p.dec

def all (k : I) (p : Test (Option I)) := neg (any k (neg p))

theorem any_run (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A) (f : A → Meter.Bit)
    (w : d k = pack key xs) (l : (d k).length ≤ N)
    {t : Test (Option I)} (a : ∀ x, Fast N r t (add d (key x)) (f x).1) :
    Fast N (r+2) (any k t) d (Meter.someB f xs).1 := by
  have u : Tests (mix d zero) key (one.link t.code) [] (free f) (N^r) :=
    one_test (fun x => a x)
  have b := (sieve_run _ [] [] key u xs).seq (output_run (mix d zero) key (free f) xs).within
  have e := packed_keep (f:=free f) key xs
  have g := Meter.scans (free f) xs 0 (fun _ => Nat.le_refl _)
  have c : (Meter.keep (free f) xs).2 ≤ 1+(pack key xs).length := by
    rw [g.2.2]
    have bnd := g.1
    rw [Nat.mul_one] at bnd
    exact Nat.le_trans bnd (Nat.add_le_add_left (packed_count key xs) _)
  rw [w] at l
  rw [← free_some]
  refine Eval.more (scan_run (d:=d) (n:=15*(pack key xs).length + 2*0 +
    N^r*(Meter.keep (free f) xs).2+7+1+1) k (pack key (Meter.keep (free f) xs).1)
    t.enum t.dec ?_) (Nat.le_trans ?_ (quant_cost h r _ _ _ l e c))
  · rw [w];exact b
  · rw [w];exact Nat.le_refl _

theorem all_run (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A) (f : A → Meter.Bit)
    (w : d k = pack key xs) (l : (d k).length ≤ N)
    {t : Test (Option I)} (a : ∀ x, Fast N r t (add d (key x)) (f x).1) :
    Fast N (r+4) (all k t) d (Meter.allB f xs).1 := by
  rw [← free_all]
  exact (any_run h k key xs (fun x => Meter.inv (f x)) w l (fun x => (a x).flip h)).flip h

end Foundations.Machine.Retain
