import MachineDTDS
set_option autoImplicit false
set_option synthInstance.maxSize 4096

/- A lower bound for the interface of the per-point test.

Take a = p_(2^k). The formulas a ∧ ¬a and a ∧ X a have the same cap.
In the order of parts, the assignment 0,0,1,0 followed by permission 1
satisfies both sets of local tests. The repeated atom is deliberately
retained in the enumeration. The two singleton tables have the same
vector, including entries for repeated rows.

With just this point left, the first table has a self-loop and the
second has none. The root bit is false in both cases. The different
answers concern retention, before the separate root test.

Sweep.Tests quantifies over caller registers and all sufficiently small
lists. Choose the singleton list and empty caller registers. Only the
original packet then distinguishes the inputs. A program running for k
stack steps cannot see past their common prefix of k+1 bits. This
refutes the structural multiplier at this interface. The revised
DTDS.Retains uses Keys.limit, which depends on the entire packet. -/

namespace Foundations.Machine.Prefix
open Agency Tableau BitSyntax
variable {I : Type}

def Same (k : Nat) (x y : Word) := ∀ i, i < k → x.get? i = y.get? i
def Agree (k : Nat) (d e : Data I) := ∀ i, Same k (d i) (e i)

theorem top {k : Nat} {d e : Data I} (h : Agree (k+1) d e) : view d=view e := by
  funext i
  have a := h i 0 (Nat.zero_lt_succ _)
  unfold view
  cases u : d i <;> cases v : e i <;> rw [u,v] at a <;> exact a

theorem edit_same {k : Nat} {x y : Word} (h : Same (k+1) x y) (o : Op) :
    Same k (edit o x) (edit o y) := by
  intro j l
  cases o with
  | keep => exact h j (by omega)
  | pop =>
    have a := h (j+1) (by omega)
    cases x <;> cases y <;> exact a
  | push b =>
    cases j with
    | zero => rfl
    | succ j => exact h j (by omega)

theorem run {k : Nat} {d e : Data I} (h : Agree (k+1) d e) (c : Cmd.Code I) :
    view (iter Cmd.raw k (c,d)).2=view (iter Cmd.raw k (c,e)).2 := by
  induction k generalizing d e c with
  | zero => exact top h
  | succ k ih =>
    rw [iter,iter]
    simp only [Cmd.raw,top h]
    exact ih (fun i => edit_same (h i) _) _

theorem done {k : Nat} {p : Cmd I} {d e : Data I} (h : Within p d e k) :
    iter Cmd.raw k ([p],d) = ([],e) := by
  obtain ⟨n,b,w⟩ := h
  rw [show k=n+(k-n) by omega,iter_add,Cmd.run_raw b []]
  exact iter_fixed _ _ rfl _

theorem indistinguishable {k : Nat} {d e a b : Data I} {p : Cmd I}
    (h : Agree (k+1) d e) (x : Within p d a k) (y : Within p e b k) :
    view a=view b := by
  have w := run h [p]
  rw [done x,done y] at w
  exact w

theorem prepend {k : Nat} {x y : Word} (h : Same k x y) (a : Bool) :
    Same (k+1) (a::x) (a::y) := by
  intro j l
  cases j with
  | zero => rfl
  | succ j => exact h j (by omega)

theorem long_name (k : Nat) (x y : Word) : Same (k+1) (put (2^k) x) (put (2^k) y) := by
  induction k with
  | zero =>
    intro j l
    have u : j=0 := by omega
    rw [u,put,put];rfl
  | succ k ih =>
    have z : 2^(k+1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    conv => arg 2; rw [put]
    conv => arg 3; rw [put]
    rw [dif_neg z,dif_neg z,Nat.pow_succ,
      Nat.mul_div_cancel _ (by decide : 0<2)]
    apply prepend
    intro i l
    exact prepend ih _ i (by omega)

abbrev F := Formula (Fin 1)
def exampleOf (b : Bool) (k : Nat) : F :=
  let a : F := .atom (2^k)
  .both a (if b then .next a else .neg a)

theorem common (k : Nat) :
    Same (k+1) (packet (exampleOf false k)) (packet (exampleOf true k)) := by
  let a : F := .atom (2^k)
  have h := long_name k (write (.neg a) []) (write (.next a) [])
  have z := prepend (prepend (prepend (prepend (prepend (prepend h false) false) true)
    true) false) true
  exact fun i l => z i (by omega)

theorem fixed (b : Bool) (k : Nat) : TotalCost.cap (exampleOf b k) = TotalCost.tower 27 := by
  unfold TotalCost.cap TotalCost.span
  rw [BitSyntax.count]
  cases b <;> rfl

attribute [local instance] columnEnum Enum.eqDec

def d := holders (0 : Fin 1)
def row (b : Bool) (k : Nat) : Row (exampleOf b k) :=
  ((fun j => match j.val with
    | .next _ | .neg _ => true
    | _ => false, fun _ => true), fun _ => false, fun _ => false)

theorem good (b : Bool) (k : Nat) : Good d (singleton (row b k)) := by
  refine ⟨fun i => ⟨_,decide_eq_true rfl,rfl⟩,?_,?_⟩
  · intro u h
    refine ⟨_,decide_eq_true rfl,fun i => ?_⟩
    have z : row b k = u i := of_decide_eq_true (h i)
    rw [←z]
    exact (actEq d i).refl _
  · intro x hx j
    have h : row b k=x := of_decide_eq_true hx
    subst x
    obtain ⟨a,ha⟩ := j
    cases b <;> simp [exampleOf,parts] at ha <;>
      rcases ha with rfl|rfl|rfl|rfl <;> simp [Tableau.Test,readBit,exampleOf,parts,row]

noncomputable def point (b : Bool) (k : Nat) : Point d (exampleOf b k) :=
  ⟨(_,row b k),good b k,decide_eq_true rfl⟩

theorem row_code (b : Bool) (k : Nat) : Keys.row (row b k) = [false,false,true,false,true] := by
  cases b <;> simp [Keys.row,Keys.vector,Enum.subtype,Enum.columns,columnEnum,Enum.select,
    parts,exampleOf,indices,agentsList,row,Tableau.top]

theorem single_bits {f : F} (x : Row f) :
    Keys.vector (Tableau.singleton x) =
    (Enum.vals.map (@Keys.row (Fin 1) _ _ f)).map (fun y => decide (Keys.row x=y)) := by
  rw [List.map_map]
  unfold Keys.vector
  apply congrArg (fun g => List.map g Enum.vals)
  funext y
  apply Bool.eq_iff_iff.mpr
  exact (decide_eq_true_eq ..).to_iff.trans
    ((Keys.row_eq _ _).symm.trans (decide_eq_true_eq ..).to_iff.symm)

set_option maxHeartbeats 2000000 in
theorem codes (k : Nat) :
    (Enum.vals.map (@Keys.row (Fin 1) _ _ (exampleOf false k))) =
    (Enum.vals.map (@Keys.row (Fin 1) _ _ (exampleOf true k))) := by
  simp [Keys.row,Keys.vector,Enum.prod,Enum.cross,Enum.arrow,Enum.assignments,Enum.bool,
    Enum.subtype,Enum.columns,columnEnum,Enum.select,parts,exampleOf,indices,agentsList,Tableau.top]

theorem code_eq (k : Nat) : DTDS.point (point false k) = DTDS.point (point true k) := by
  change Keys.row (row false k) ++ Keys.vector (Tableau.singleton (row false k)) =
    Keys.row (row true k) ++ Keys.vector (Tableau.singleton (row true k))
  rw [single_bits,single_bits,row_code,row_code,codes]

theorem same_point (b : Bool) (k : Nat) (y : Point d (exampleOf b k))
    (h : (cells d _).same (point b k) y) : point b k=y := by
  change Tableau.singleton (row b k) = y.val.1 at h
  have m := y.property.2
  rw [←h] at m
  exact Subtype.eq (Prod.ext h (of_decide_eq_true m))

theorem loop_yes (k : Nat) : edge d _ (point false k) (point false k) := by
  have w : Coherent (point false k) (point false k) := by
    rintro ⟨a,h⟩
    simp [exampleOf,parts] at h
    rcases h with rfl|rfl|rfl|rfl <;> trivial
  refine ⟨w,fun z h => ⟨_,(cells d _).eqG.refl _,?_⟩⟩
  rw [←same_point _ _ _ h]
  exact w

theorem loop_no (k : Nat) : ¬edge d _ (point true k) (point true k) := by
  intro e
  have h := e.1 ⟨.next (.atom (2^k)),by simp [exampleOf,parts]⟩
  simp [Tableau.Link,readBit,exampleOf,parts,point,row] at h

open SearchCost
variable {f : F}
noncomputable def testOne (x : Point d f) :=
  Sweep.retain (TotalCost.machine d f (points d f)) [x] x

theorem test_iff (x : Point d f) :
    (testOne x).1=true ↔ Elim.Prune (cells d f) (edge d f) pass (fun z => z ∈ [x]) x := by
  have h := Graph.delete_iff (TotalCost.represents d f) [x] x
  rw [Graph.delete,Meter.keep_iff] at h
  exact ⟨fun e => h.mp ⟨points_cover x,e⟩,fun e => (h.mpr e).2⟩

theorem yes (k : Nat) : (testOne (point false k)).1=true := by
  apply (test_iff _).mpr
  intro y h
  rw [←same_point _ _ _ h]
  have m : point false k ∈ [point false k] := List.Mem.head _
  refine ⟨m,⟨_,m,m,loop_yes k⟩,?_⟩
  rintro ⟨a,z⟩
  apply Reach.hit
  simp [exampleOf,parts] at z
  rcases z with rfl|rfl|rfl|rfl <;> trivial

theorem no (k : Nat) : (testOne (point true k)).1 ≠ true := by
  intro h
  obtain ⟨y,_,m,e⟩ := (((test_iff _).mp h) _ ((cells d _).eqM.refl _)).2.1
  simp at m
  rw [m] at e
  exact loop_no k e

open Meter

theorem test_cost (x : Point d f) : (testOne x).2 ≤ TotalCost.cap f^54 := by
  have b := TotalCost.budget d f
  have l : [x].length ≤ TotalCost.cap f := Nat.le_trans (by decide : 1 ≤ 2) b.large
  unfold testOne Sweep.retain
  apply widen b.large (by decide : 51 ≤ 54)
  refine (scan_le (k:=48) b.large b.count fun y => ?_).2.1
  exact either_le b.large (widen b.large (by decide : 18 ≤ 46) (inv_le b.large (b.same x y)))
    (both_le b.large (widen b.large (by decide : 19 ≤ 44) (Graph.mem_bound b _ l y))
      (Graph.works_bound b _ l y))

theorem single_size {A : Type} (key : A → Word) (x : A) (xs : List A) (e : x ∈ xs) :
    (Sweep.pack key [x]).length ≤ (Sweep.pack key xs).length := by
  induction xs with
  | nil => cases e
  | cons a xs ih =>
    rcases List.mem_cons.mp e with rfl|m
    · simp only [Sweep.pack,List.length_append,List.length_nil];omega
    · have z := ih m
      change _ ≤ (Fetch.field (key a) ++ Sweep.pack key xs).length
      rw [List.length_append]
      omega

abbrev R (I : Type) := Sweep.Reg (Option I)

/-- The multiplier is allowed to depend arbitrarily on the structural cap.
    The auxiliary register still holds the original, unshortened input. -/
def Structural (p : Cmd (R I)) (factor : Nat → Nat) :=
  ∀ f : F, Sweep.Implements (DTDS.aux f) DTDS.point p (points d f)
    (Sweep.retain (TotalCost.machine d f (points d f))) (factor (TotalCost.cap f))

noncomputable def state (x : Point d f) (ans : Word) : Data (R I) :=
  Sweep.mem (DTDS.aux f) [] (Sweep.pack DTDS.point [x]) [] [] [] [] (DTDS.point x) ans

theorem agree (k : Nat) :
    Agree (I:=R I) (k+1) (state (point false k) []) (state (point true k) []) := by
  intro i
  cases i with
  | aux j =>
    cases j with
    | none => exact common k
    | some _ => exact fun _ _ => rfl
  | old =>
    change Same _ (Sweep.pack DTDS.point [point false k]) (Sweep.pack DTDS.point [point true k])
    simp only [Sweep.pack,code_eq]
    exact fun _ _ => rfl
  | query =>
    change Same _ (DTDS.point (point false k)) (DTDS.point (point true k))
    rw [code_eq];exact fun _ _ => rfl
  | _ => exact fun _ _ => rfl

def budget (factor : Nat → Nat) (c : Nat) := factor c * (c ^ 54 + 1)

theorem required {p : Cmd (R I)} {factor : Nat → Nat} (h : Structural p factor) (b : Bool)
    (k c : Nat) (hc : TotalCost.tower 27 = c) :
    Within p (state (point b k) []) (state (point b k) [(testOne (point b k)).1])
      (budget factor c) := by
  let x := point b k
  have w := h _ [x] (single_size DTDS.point x _ (points_cover x)) x [] [] [] []
  apply w.weaken
  change factor (TotalCost.cap (exampleOf b k)) * ((testOne (point b k)).2+1) ≤ _
  have z := test_cost (point b k)
  rw [fixed,hc] at z ⊢
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ z)

/-- No uniform command meets the structural-only multiplier, even with
    one agent and a four-node formula. -/
theorem impossible (p : Cmd (R I)) (factor : Nat → Nat) : ¬ Structural p factor := by
  intro h
  obtain ⟨c,hc⟩ : ∃ c, TotalCost.tower 27 = c := ⟨_,rfl⟩
  let k := budget factor c
  have z := indistinguishable (agree k) (required h false k c hc) (required h true k c hc)
  have u := congrFun z Sweep.Reg.ans
  change some (testOne (point false k)).1 = some (testOne (point true k)).1 at u
  exact no k ((Option.some.inj u).symm.trans (yes k))

/-- Specialization to a fixed polynomial power, with precisely the
    quantification over parsed inputs used by the implementation contract. -/
theorem cap_power_impossible (p : Cmd (R I)) (r : Nat) :
    ¬ ∀ x : Parser.Input,
      let u := holders (0 : Fin (x.extra+1))
      Sweep.Implements (DTDS.aux x.formula) DTDS.point p (points u x.formula)
        (Sweep.retain (TotalCost.machine u x.formula (points u x.formula)))
        (TotalCost.cap x.formula ^ r) := by
  intro h
  exact impossible p (fun c => c^r) (fun f => h ⟨0,f⟩)

end Foundations.Machine.Prefix
