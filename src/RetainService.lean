import RetainGraph
import SourceCols
import SourceWrites
import FrontColumns
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Retain
open Tableau Agency SourceCols Front
attribute [local instance] columnEnum Enum.eqDec
variable {I S : Type} {m : Nat} {f : Formula (Fin (m+1))} {u : Holders (Fin (m+1))}

def Generates (p : Test Unit) (r : Nat) : Prop :=
  ∀ {m : Nat} (f : Formula (Fin (m+1))),
    Writes p (fun _ => BitSyntax.packet f) (DTDS.list (holders (0 : Fin (m+1))) f)
      (Keys.limit f ^ r)

theorem syntax_cost {T C M W : Nat} (big : 64 ≤ T) (c : C ≤ T^5) (m : M ≤ T^5) (w : W ≤ T^5) :
    T^10+(T^10+(T^10+T^450+2*W+3)+2*M+3)+2*C+3 ≤ T^451 := by
  have a := promote big (by decide : 5 ≤ 450)
  have b := promote big (by decide : 10 ≤ 450)
  have z : 64*T^450 ≤ T^451 := high big 450
  have k := positive big 450
  omega

theorem service_cost {T L r : Nat} (big : 64 ≤ T) (l : L ≤ T^5) :
    T^r+T^451+2*L+3 ≤ T^(max r 451+1) := by
  let s := max r 451
  have h : 451 ≤ s := Nat.le_max_right _ _
  have a := promote big (show 5 ≤ s by omega)
  have b := promote big h
  have c := promote big (show r ≤ s from Nat.le_max_left _ _)
  have z := high big s
  have k := positive big s
  dsimp only [s] at *
  omega

variable [DecidableEq I]

def localTest (input src live x : I) : Test I :=
  Front.bind (Front.columns input)
    (Front.bind (stitBits none)
      (Front.bind (rowMarks (some none) (some (some input)))
        (retain ⟨some (some (some src)),some (some none),some none,none⟩
          (some (some (some live))) (some (some (some x))))))

theorem local_run (d : Data I) (input src live i : I) (v : List (Point u f)) (x : Point u f)
    (hv : short v) (h : d input = BitSyntax.packet f)
    (s : d src = DTDS.list u f) (l : d live = Sweep.pack DTDS.point v) (e : d i = DTDS.point x) :
    Eval (localTest input src live i) d (Sweep.retain (graph u f) v x).1
      (Keys.limit f ^ 451) := by
  let c := Retain.columns f
  let b := (parts f).map isStit
  let w := Sweep.marks (Bound.width f)
  let d₁ := add d c
  let d₂ := add d₁ b
  let d₃ := add d₂ w
  let a : Names (Option (Option (Option I))) :=
    ⟨some (some (some src)),some (some none),some none,none⟩
  have loaded : Has u f a d₃ := ⟨s,rfl,rfl,rfl⟩
  have query := loaded.test (l:=some (some (some live))) (i:=some (some (some i))) hv l e
  have c₁ := Front.columns_run d input f h
  have c₂ := stitBits_run d₁ none f rfl
  have c₃ := rowMarks_run d₂ (some none) (some (some input)) f rfl h
  have result := c₁.bind_run (c₂.bind_run (c₃.bind_run
    (q:=retain a (some (some (some live))) (some (some (some i)))) query))
  have w₀ : w.length ≤ bound f := by dsimp only [w];rw [marks_size];exact width_bound f
  exact Within.weaken result (syntax_cost (large_limit f) (column_bound f) (flags_bound f) w₀)

def singleton (k : I) : Wiring (Port Unit S) (Port I S) where
  read r := match r with
    | .arg _ => .arg k
    | .pad i => .pad i
    | .out => .out
  write r := match r with
    | .arg i => if i=k then some (.arg ()) else none
    | .pad i => some (.pad i)
    | .out => some .out
  law r := by
    cases r with
    | arg i => cases i;simp
    | _ => rfl

def applyOne (p : Test Unit) (k : I) : Test I :=
  ⟨p.Space,p.enum,p.dec,(singleton k).link p.code⟩

theorem applied (d : Data I) (k : I) {p : Test Unit} {x y : Word} {r : Nat}
    (h : Writes p (fun _ => x) y r) (e : d k = x) :
    Writes (applyOne p k) d y r := by
  have z (v : Word) : (singleton (S:=p.Space) k).embed (bank d zero [])
      (bank (fun _ => x) zero v) = bank d zero v := by
    funext i;cases i with
    | arg j => by_cases a : j=k <;> simp [Wiring.embed,singleton,a,bank,e]
    | _ => rfl
  have g := (singleton k).bounded (bank d zero []) h
  rw [z,z] at g
  exact g

inductive Call where
  | input | live | item
  deriving DecidableEq

def service (p : Test Unit) : Test Call :=
  Front.bind (applyOne p .input) (localTest (some .input) none (some .live) (some .item))

def args (packet live query : Word) : Data Call
  | .input => packet
  | .live => live
  | .item => query

def user (m : Nat) := holders (0 : Fin (m+1))

theorem bind_eval {p : Test I} {q : Test (Option I)} {b : Bool} {x : Word} {s r : Nat} {d : Data I}
    (a : Writes p d x s) (e : Eval q (add d x) b r) : Eval (Front.bind p q) d b
      (s+r+2*x.length+3) := a.bind_run (q:=q) (n:=r) (y:=[b]) e

theorem service_run {p : Test Unit} {r : Nat} (gen : Generates p r)
    (v : List (Point (user m) f)) (x : Point (user m) f) (hv : short v) :
    Eval (service p) (args (BitSyntax.packet f) (Sweep.pack DTDS.point v) (DTDS.point x))
      (Sweep.retain (graph (user m) f) v x).1 (Keys.limit f ^ (max r 451+1)) := by
  let d := args (BitSyntax.packet f) (Sweep.pack DTDS.point v) (DTDS.point x)
  have a : Writes (applyOne p .input) d (DTDS.list (user m) f) (Keys.limit f ^ r) :=
    applied d .input (gen f) rfl
  have b := local_run (add d (DTDS.list (user m) f)) (some .input) none
    (some .live) (some .item) v x hv rfl rfl rfl rfl
  have c := bind_eval a b
  exact Eval.more c (service_cost (large_limit f) (source_bound (user m) f))

end Foundations.Machine.Retain
