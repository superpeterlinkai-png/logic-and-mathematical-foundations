import SourceTag
set_option autoImplicit false
namespace Foundations.Machine.SourceMasks
open Agency Tableau Front Retain Sweep
open SourceCols (number numbered)
variable {A I : Type} {m N r s : Nat} {p q : Retain.Test I} {d : Data I} {x y : Word}

def Out (N r : Nat) (p : Retain.Test I) (d : Data I) (x : Word) :=
  Writes p d x (N^r)

theorem Out.raise (a : Out N r p d x) (h : 64≤N) (k : r≤s) : Out N s p d x :=
  Writes.weaken a (promote h k)

theorem Out.pair (a : Out N r p d x) (b : Out N s q d y) (h : 64≤N) :
    Out N (max r s+1) (Front.append p q) d (x++y) := by
  have t := high h (max r s)
  have u := promote h (Nat.le_max_left r s)
  have v := promote h (Nat.le_max_right r s)
  have w := positive h (max r s)
  have g := Writes.length a
  exact Writes.weaken (Writes.append_run a b) (by omega)

theorem Out.store {q : Retain.Test (Option I)}
    (a : Out N r p d x) (b : Out N s q (add d x) y) (h : 64≤N) :
    Out N (max r s+1) (Front.bind p q) d y := by
  have t := high h (max r s)
  have u := promote h (Nat.le_max_left r s)
  have v := promote h (Nat.le_max_right r s)
  have w := positive h (max r s)
  have g := Writes.length a
  exact Writes.weaken (Writes.bind_run a b) (by omega)

theorem Out.wrap (a : Out N r p d x) (h : 64≤N) :
    Out N (r+1) (Front.wrap p) d (Fetch.field x) := by
  have e := high h r
  have l := positive h r
  have g := Writes.length a
  exact Writes.weaken (Writes.wrap_run a) (by omega)

theorem branch {t : Retain.Test I} {b : Bool}
    (a : Fast N r t d b) (c : Out N r p d x) (e : Out N r q d y) (h : 64≤N) :
    Out N (r+1) (choose t p q) d (if b then x else y) := by
  have z := high h r
  have u := positive h r
  exact Writes.weaken (choose_run a c e) (by omega)

theorem empty (d : Data I) (h : 64≤N) : Out N 1 (literal I []) d [] :=
  Writes.weaken (literal_run d []) (by simp;omega)

theorem bit (d : Data I) (v : Bool) (h : 64≤N) :
    Out N 1 (literal I [v]) d [v] :=
  Writes.weaken (literal_run d [v]) (by simp;omega)

theorem liftTag [DecidableEq I] (f : Formula (Fin m)) (d : Data I) (ought : Bool)
    (j : I) (i : Fin m) (h : d j=number i) :
    Out (scale f) 2 (tagger ought j) d (Masks.tag (mode ought i)) := by
  have a := number_fits f i
  rw [number,bars_len] at a
  have w := scaled f
  have t := high w 1
  rw [Nat.pow_one,show 1+1=2 by decide] at t
  exact Writes.weaken (tagger_run d ought j i h) (by omega)

theorem repeated [DecidableEq I] (k : I) (key f : A → Word) (xs : List A)
    (p : Retain.Test (Option I)) (h : 64≤N) (a : d k=pack key xs) (l : (d k).length ≤ N)
    (w : ∀ z, Out N r p (add d (key z)) (f z)) :
    Out N (r+2) (flat k p) d (concat f xs) := by
  have x : xs.length ≤ N := Nat.le_trans (packed_count key xs) (by rw [←a];exact l)
  have t : 5*N^r*xs.length ≤ 5*N^(r+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ x
  have v := promote h (show 1≤r+1 by omega)
  rw [Nat.pow_one] at v
  have z : 64*N^(r+1) ≤ N^(r+2) := high h (r+1)
  exact Writes.weaken (flat_run d k key f xs p (N^r) a (fun i _ => w i)) (by omega)

theorem packed [DecidableEq I] (k : I) (key f : A → Word) (xs : List A)
    (p : Retain.Test (Option I)) (h : 64≤N) (a : d k=pack key xs) (l : (d k).length ≤ N)
    (w : ∀ z, Out N r p (add d (key z)) (f z)) :
    Out N (r+3) (flat k (Front.wrap p)) d (pack f xs) := by
  have e : concat (fun x => Fetch.field (f x)) xs=pack f xs := by
    clear a
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [concat,pack,ih]
  rw [← e]
  exact repeated _ _ _ _ _ h a l (fun z => (w z).wrap h)

theorem singleton {f : A → Bool} (xs : List A) :
    concat (fun z => [f z]) xs=xs.map f := by
  induction xs <;> simp [concat, *]

theorem arrive {f : Formula (Fin m)} (a : Out (scale f) r p d x) (h : r≤25) :
    Writes p d x (Keys.limit f ^ 100) := by
  have e := a.raise (scaled f) h
  unfold Out scale at e
  rw [← Nat.pow_mul] at e
  exact e

end Foundations.Machine.SourceMasks
