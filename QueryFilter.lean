import RetainBits
import FrontOutput
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Query
open Tableau Agency Retain Sweep
attribute [local instance] columnEnum Enum.eqDec
variable {A I S : Type} {m N r : Nat} {d : Data I}

def collectWire : Wiring (Reg (Sum I S)) (Port I (Reg S)) where
  read i := match i with
    | .aux (.inl j) => .arg j
    | .aux (.inr j) => .pad (.aux j)
    | .old => .out
    | .src => .pad .src
    | .ans => .pad .ans
    | .clock => .pad .clock
    | .hist => .pad .hist
    | .tmp => .pad .tmp
    | .dst => .pad .dst
    | .query => .pad .query
  write i := match i with
    | .arg j => some (.aux (.inl j))
    | .pad (.aux j) => some (.aux (.inr j))
    | .pad .old => none
    | .pad .src => some .src
    | .pad .ans => some .ans
    | .out => some .old
    | .pad .clock => some .clock
    | .pad .hist => some .hist
    | .pad .tmp => some .tmp
    | .pad .dst => some .dst
    | .pad .query => some .query
  law i := by
    cases i with
    | aux r => cases r <;> rfl
    | _ => rfl

theorem collect_eq (d : Data I) (l s : Word) :
    (collectWire (S:=S)).embed zero (Retain.state d l s []) = Retain.bank d (scratch [] s) l := by
  funext i;cases i with
  | pad j => cases j <;> rfl
  | _ => rfl

variable [DecidableEq I]

def collect (k : I) (t : Retain.Test (Option I)) : Retain.Test I :=
  letI := t.enum
  letI := t.dec
  ⟨Reg t.Space,inferInstance,inferInstance,
    .seq (copy k .tmp .src (by intro e;cases e))
      (.seq (collectWire.link (sieve (one.link t.code))) (erase .src))⟩

theorem collect_run (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A) (f : A → Bool)
    (w : d k = pack key xs) (l : (d k).length ≤ N)
    {t : Retain.Test (Option I)} (a : ∀ x, Fast N r t (add d (key x)) (f x)) :
    Front.Writes (collect k t) d (pack key (xs.filter f)) (N^(r+2)) := by
  letI := t.dec
  let b : A → Meter.Bit := fun x => (f x,0)
  have same : (Meter.keep b xs).1 = xs.filter f := by
    clear w
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [Meter.keep,List.filter]
      split <;> simp_all [b]
  have u : Tests (mix d zero) key (one.link t.code) [] b (N^r) := one_test a
  have z := collectWire.bounded zero (sieve_run _ [] [] key u xs)
  change Within _ (collectWire.embed zero (Retain.state d [] (pack key xs) []))
    (collectWire.embed zero (Retain.state d (pack key (Meter.keep b xs).1) (pack key xs) [])) _ at z
  rw [collect_eq,collect_eq,← w] at z
  have v : Exec (copy k (Reg.tmp (I:=t.Space)) .src (by intro e;cases e))
      (Retain.bank d zero []) (Retain.bank d (scratch [] (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  let out := pack key (Meter.keep b xs).1
  have g : Exec (erase (Reg.src (I:=t.Space))) (Retain.bank d (scratch [] (d k)) out)
      (Retain.bank d zero out) (2*(d k).length+1) := by
    apply erase_run
    · rfl
    · intro j ne;cases j <;> first | rfl | contradiction
  have c : (Meter.keep b xs).2 ≤ 1+(d k).length := by
    rw [w]
    have y := Meter.scans b xs 0 (fun _ => Nat.le_refl _)
    rw [y.2.2]
    have v := y.1
    rw [Nat.mul_one] at v
    exact Nat.le_trans v (Nat.add_le_add_left (packed_count key xs) _)
  have bill := quant_cost h r _ 0 _ l (Nat.zero_le _) c
  rw [← same]
  obtain ⟨n,p,e⟩ := z
  simp only [List.length_nil] at e
  exact ⟨_,.seq v (.seq p g),by omega⟩

def active (rows bits : I) : Retain.Test I :=
  collect rows (read (some rows) (some bits) none)

theorem active_run {f : Formula (Fin m)} (T : Table f) (rows bits : I)
    (u : d rows=pack Keys.row (Enum.vals (A:=Row f))) (v : d bits=Keys.vector T)
    (h : 64 ≤ N) (l : (d rows).length ≤ N) :
    Front.Writes (active rows bits) d (pack Keys.row (Enum.vals.filter T)) (N^4) := by
  refine collect_run (r:=2) h rows Keys.row Enum.vals T u l ?_
  intro x
  let s := add d (Keys.row x)
  have z := read_run s (some rows) (some bits) none Keys.row Keys.row_eq
    Enum.vals T x [] u (by change d bits=_;rw [List.append_nil];exact v) rfl
  rw [decode_zipped,if_pos (Enum.all x)] at z
  have b : (d bits).length ≤ N := by
    rw [v,Keys.vector,List.length_map]
    rw [u] at l
    exact Nat.le_trans (packed_count _ _) l
  have a : (Keys.row x).length ≤ N := by
    rw [Keys.row_length]
    have y : Bound.size (Row f) ≤ N := by rw [v,Keys.vector,List.length_map] at b;exact b
    rw [Bound.rows] at y
    exact Nat.le_trans (Bound.two_pow _) y
  apply Eval.more z
  change 35*(d rows).length+6*(d bits).length+6*(Keys.row x).length+28≤N^2
  have e := high h 1
  rw [Nat.pow_one,show 1+1=2 from rfl] at e
  omega

end Foundations.Machine.Query
