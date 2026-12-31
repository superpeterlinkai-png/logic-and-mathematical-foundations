import FrontRows
import RetainList
import RetainService
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Front
open Agency Tableau Sweep
open Retain (add high positive promote large_limit)
attribute [local instance] columnEnum Enum.eqDec readDec linkDec dischargeDec booleanDec goodDec
variable {I : Type} [DecidableEq I] {m r : Nat}

def activeRows {f : Formula (Fin m)} (t : Table f) :=
  pack Keys.row ((Enum.vals (A:=Row f)).filter t)

def block {f : Formula (Fin m)} (t : Table f) :=
  concat (fun x : Row f => Fetch.field (Keys.row x ++ Keys.vector t))
    ((Enum.vals (A:=Row f)).filter t)

def emitRows (live bits : I) := flat live (wrap (append (var none) (var (some bits))))

theorem emitRows_run (d : Data I) (live bits : I) (f : Formula (Fin m)) (t : Table f)
    (a : d live=activeRows t) (b : d bits=Keys.vector t)
    (l : (d live).length ≤ Keys.limit f ^ 16) :
    Writes (emitRows live bits) d (block t) (Keys.limit f ^ 36) := by
  have h := large_limit f
  have v : (Keys.vector t).length ≤ Keys.limit f ^ 16 := by
    rw [Keys.vector,List.length_map]
    exact Nat.le_trans (TotalCost.row_count f)
      (Nat.le_trans (Keys.cap_limit f) (pow_le h 16 (by decide)))
  unfold activeRows at a
  unfold emitRows block
  apply flat_high (r:=16) (s:=19) h d live Keys.row _ _ a l
  intro x hx
  let g := add d (Keys.row x)
  have p := pack_key_bound Keys.row ((Enum.vals (A:=Row f)).filter t) x hx
  rw [← a] at p
  have w := from_arg h g none _ rfl (Nat.le_trans p l)
  have u := from_arg h g (some bits) _ b v
  exact (w.cat u h).field h

theorem active_run (d : Data I) (rows bits : I) (f : Formula (Fin m)) (t : Table f)
    (a : d rows=pack Keys.row (Enum.vals (A:=Row f))) (b : d bits=Keys.vector t) :
    Writes (Query.active rows bits) d (activeRows t) (Keys.limit f ^ 16) := by
  have h := large_limit f
  have j := pow_le h 4 (by decide)
  have bound := Nat.le_trans h j
  have l : (d rows).length ≤ Keys.limit f^4 := by rw [a];exact rows_small f
  exact lift_bound (T:=Keys.limit f) (s:=4) (r:=4) (Query.active_run t rows bits a b bound l)

theorem choose_high {T : Nat} (h : 64 ≤ T) (l : 36 ≤ r)
    {p q : Retain.Test I} {d : Data I} {x : Word} {P : Prop} [Decidable P]
    (a : Retain.Fast T r p d (decide P)) (b : Writes q d x (T^36)) :
    Writes (choose p q (literal I [])) d (if P then x else []) (T^(r+1)) := by
  have z := choose_run (p:=p) (m:=T^r) a b (literal_run d [])
  simp only [decide_eq_true_eq,List.length_nil] at z
  have u := high h r
  have v := promote h l
  have w := positive h r
  exact z.weaken (by omega)

abbrev Checker := ∀ {J : Type} [DecidableEq J], J → J → Retain.Test J

def Checks (test : Checker) (s : Nat) :=
  ∀ {J : Type} [DecidableEq J] {n : Nat} (d : Data J) (k live : J)
    (f : Formula (Fin (n+1))) (t : Table f),
    d k = BitSyntax.packet f → d live = activeRows t →
    Retain.Fast (Keys.limit f) s (test k live) d (decide (Good (holders (0 : Fin (n+1))) t))

def segment (test : Checker) (k rows bits : I) :=
  bind (Query.active rows bits) (choose (test (some k) none)
    (emitRows none (some bits)) (literal _ []))

def tableProgram (test : Checker) (k rows : I) :=
  bind (Masks.all rows) (flat none (segment test (some (some k)) (some (some rows)) none))

def generator (test : Checker) (k : I) :=
  bind (rows k) (tableProgram test (some k) none)

variable {test : Checker}

theorem segment_run (ok : Checks test r) (l : 1558 ≤ r)
    (d : Data I) (k rows bits : I) (f : Formula (Fin (m+1))) (t : Table f)
    (w : d k=BitSyntax.packet f) (a : d rows=pack Keys.row (Enum.vals (A:=Row f)))
    (b : d bits=Keys.vector t) :
    Writes (segment test k rows bits) d
      (if Good (holders (0 : Fin (m+1))) t then block t else []) (Keys.limit f ^ (r+2)) := by
  have h := large_limit f
  let g := add d (activeRows t)
  have e := active_run d rows bits f t a b
  have o := emitRows_run g none (some bits) f t rfl b e.length
  have q := ok g (some k) none f t w rfl
  have z := choose_high (p:=test (some k) none) (P:=Good (holders (0 : Fin (m+1))) t)
    (r:=r) h (by omega) q o
  exact (e.chain z h).raise h (by omega)

theorem tableProgram_run (ok : Checks test r) (l : 1558 ≤ r)
    (d : Data I) (k rows : I) (f : Formula (Fin (m+1)))
    (w : d k=BitSyntax.packet f) (a : d rows=pack Keys.row (Enum.vals (A:=Row f))) :
    Writes (tableProgram test k rows) d (DTDS.list (holders (0 : Fin (m+1))) f)
      (Keys.limit f ^ (r+56)) := by
  have h := large_limit f
  let g := add d (pack Keys.vector (Enum.vals (A:=Table f)))
  have b := tables_run d rows f a
  have c : Writes (flat none (segment test (some (some k)) (some (some rows)) none))
      g (DTDS.list (holders (0 : Fin (m+1))) f) (Keys.limit f ^ (r+2+52+1)) := by
    rw [Retain.list_eq]
    apply flat_high (r:=52) (s:=r+2) h g none Keys.vector _ (Enum.vals (A:=Table f)) rfl b.length
    intro t _
    exact segment_run ok l (add g (Keys.vector t)) (some (some k)) (some (some rows))
      none f t w a rfl
  exact (b.chain c h).raise h (by omega)

theorem generator_run (ok : Checks test r) (l : 1558 ≤ r)
    (d : Data I) (k : I) (f : Formula (Fin (m+1))) (w : d k=BitSyntax.packet f) :
    Writes (generator test k) d (DTDS.list (holders (0 : Fin (m+1))) f)
      (Keys.limit f ^ (r+57)) := by
  have h := large_limit f
  let g := add d (pack Keys.row (Enum.vals (A:=Row f)))
  have a := rows_run d k f w
  have b := tableProgram_run ok l g (some k) none f w rfl
  exact (a.chain b h).raise h (by omega)

theorem generates_of (ok : Checks test r) (l : 1558 ≤ r) :
    Retain.Generates (generator test ()) (r+57) := by
  intro m f
  exact generator_run ok l _ () f rfl

end Foundations.Machine.Front

