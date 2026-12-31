import RetainQuant
set_option autoImplicit false

namespace Foundations.Machine.Retain
open Tableau Sweep SearchCost

variable {I A J : Type} {d : Data I} {N r : Nat}

theorem charge_bound (h : 64 ≤ N) {L : Nat} (l : L ≤ N) :
    charge L (N^r) ≤ N^(r+2) := by
  have e := promote h (show 1 ≤ r+1 by omega)
  rw [Nat.pow_one] at e
  have a := promote h (show r ≤ r+1 by omega)
  have z : 64*N^(r+1) ≤ N^(r+2) := high h (r+1)
  unfold charge;omega

theorem outer_bound (h : 64 ≤ N) {L M U : Nat} (l : L ≤ N) (m : M ≤ L)
    (e : 2*U ≤ N^(r+2+40)) :
    U+N^r+1+6*L+2*M+8 ≤ N^(r+43) := by
  have a := promote h (show r ≤ r+2+40 by omega)
  have b := promote h (show 1 ≤ r+2+40 by omega)
  rw [Nat.pow_one] at b
  have z : 64*N^(r+2+40) ≤ N^(r+43) := high h (r+2+40)
  omega

variable [DecidableEq I]

def backward (k : I) (p : Test (Option I)) (q : Test (Option (Option I)))
    (t : Test (Option I)) : Test I :=
  letI := p.dec
  letI := q.dec
  letI := t.dec
  let en := union (union p.enum q.enum) t.enum
  scan k (.seq (flood (one.link (left.link (left.link p.code)))
    (two.link (left.link (right.link q.code)))) (last.link (right.link t.code))) en inferInstance

theorem backward_run (h : 64 ≤ N) (k : I) (key : A → Word) (g : Graph A J)
    (v : List A) (j : J) (f : A → Meter.Bit) (bg : g.Budget N)
    (w : d k = pack key g.xs) (l : (d k).length ≤ N)
    (lv : (pack key v).length ≤ N) {p : Test (Option I)} {q : Test (Option (Option I))}
    {t : Test (Option I)}
    (a : ∀ x, Fast N r p (add d (key x)) (g.goal j x).1)
    (b : ∀ u, (pack key u).length ≤ (pack key g.xs).length →
      ∀ x, Fast N r q (add (add d (pack key u)) (key x)) (reach g v u x).1)
    (c : ∀ u, (pack key u).length ≤ (pack key g.xs).length →
      Fast N r t (add d (pack key u)) (Meter.someB f u).1) :
    Fast N (r+43) (backward k p q t) d (Meter.someB f (g.flood v j).1).1 := by
  letI := p.dec
  letI := q.dec
  letI := t.dec
  let S := Sum (Sum p.Space q.Space) t.Space
  let u := mix d (zero (S:=S))
  have m : (pack key (g.flood v j).1).length ≤ (pack key g.xs).length :=
    trajectory_length key g.xs (reach g v) (initial g j) (packed_keep key g.xs) g.xs.length
  have aa : Tests u key (one.link (left.link (left.link p.code))) (pack key g.xs)
      (g.goal j) (N^r) :=
    one_test (fun x => left_run (left_run (a x)))
  have bb : Implements u key (two.link (left.link (right.link q.code))) g.xs
      (reach g v) (N^r) :=
    fun vs hv => two_test (fun x => left_run (right_run (b vs hv x)))
  have cc := last_run (s:=pack key g.xs) (right_run (S:=Sum p.Space q.Space)
    (c (g.flood v j).1 m))
  have z := (flood_run u key g v j aa bb).seq cc
  rw [w] at l
  have tm := flood_time (F:=N^r) key g v j (Nat.le_trans (packed_count key v) lv) bg
    (charge_bound h l)
  let en := union (union p.enum q.enum) t.enum
  let F := charge (pack key g.xs).length (N^r) * (g.flood v j).2 +
    23*(pack key g.xs).length+13
  refine Eval.more (scan_run (d:=d) (n:=F+N^r+1) k (pack key (g.flood v j).1)
    en inferInstance ?_) ?_
  · rw [w];exact z
  · rw [w];exact outer_bound h l m tm

end Foundations.Machine.Retain
