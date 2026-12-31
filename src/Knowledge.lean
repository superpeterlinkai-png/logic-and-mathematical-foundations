import Domain
import Consequence
import Certificates

set_option autoImplicit false
namespace Foundations.Knowledge
open Singleton Singleton.F Repair Consequence Guarded
open Polynomial

def frames (r : Bool) : ClassOfFrames := fun {_} s => if r then Exact s else True
def World (r : Bool) := {w : Point //
  ∃ (H : Type) (s : Auxiliary H), frames r s ∧ ∃ (v : Val H) (t : Nat) (h : H),
    ∀ a, w.v a ↔ eval s v a t h}

variable {r : Bool} {H : Type} {A B Z : Scope}

def atPoint (s : Auxiliary H) (u : frames r s) (v : Val H) (t : Nat) (h : H) : World r :=
  ⟨⟨fun a => eval s v a t h,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩,
    H,s,u,v,t,h,fun _ => Iff.rfl⟩

def holds (w : World r) (a : F) := w.val.v a
def models (L : List F) (w : World r) := ∀ a, a ∈ L → holds w a

theorem member (r : Bool) (L : List F) (a : F) :
    checkLocal r L a = true ↔ ∀ w : World r, models L w → holds w a := by
  have e : checkLocal r L a = true ↔ Entails (frames r) (listedBy L) a := by
    cases r
    · exact check_original L a
    · exact check_repaired L a
  rw [e]
  constructor
  · rintro h ⟨w,S,s,o,v,t,x,m⟩ p
    exact (m _).mpr (h s o v t x (fun c u => (m c).mp (p c u)))
  · exact fun h _ s o v t x => h (atPoint s o v t x)

def sign (a : F) (b : Bool) := if b then a else neg a
abbrev RowB (A : Scope) := A.val → Bool
def pin (q : A.val → F) (x : RowB A) := A.all.map (fun i => sign (q i) (x i))
def reads (q : A.val → F) (w : World r) (x : RowB A) :=
  ∀ i, holds w (q i) ↔ x i=true

theorem pin_iff (q : A.val → F) (w : World r) (x : RowB A) :
    models (pin q x) w ↔ reads q w x := by
  have k (i : A.val) : holds w (sign (q i) (x i)) ↔ (holds w (q i) ↔ x i=true) := by
    cases x i <;> simp [sign,holds,w.val.no]
  constructor
  · exact fun h i => (k i).mp (h _ (List.mem_map.mpr ⟨i,A.cover i,rfl⟩))
  · intro h a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (k i).mpr (h i)

def rawTable (r : Bool) (L : List F) (q : A.val → F) (x : RowB A) : Bool :=
  !(checkLocal r (L ++ pin q x) bot)

theorem raw_iff (r : Bool) (L : List F) (q : A.val → F) (x : RowB A) :
    rawTable r L q x = true ↔ ∃ w : World r, models L w ∧ reads q w x := by
  have join (w : World r) : models (L ++ pin q x) w ↔ models L w ∧ reads q w x := by
    rw [← pin_iff]
    have app (a : F) (xs ys : List F) : a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys := by
      induction xs <;> simp [ *,or_assoc]
    simp only [models,app]
    exact ⟨fun h => ⟨fun a z => h a (.inl z),fun a z => h a (.inr z)⟩,
      fun h a z => z.elim (h.1 a) (h.2 a)⟩
  have flip (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [rawTable,flip]
  have a := member r (L ++ pin q x) bot
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    have b := a.mpr (fun w v => False.elim (u ⟨w,(join w).mp v⟩))
    rw [h] at b;contradiction
  · rintro ⟨w,v,e⟩
    cases k : checkLocal r (L ++ pin q x) bot with
    | false => rfl
    | true => exact False.elim (false_at w.val (a.mp k w ((join w).mpr ⟨v,e⟩)))

def flat : F → Bool
  | .atom _ => true
  | .neg a => flat a
  | .meet a b => flat a && flat b
  | _ => false

def atoms : F → List Nat
  | .atom i => [i]
  | .neg a => atoms a
  | .meet a b => atoms a ++ atoms b
  | _ => []

def look (v : Nat → Bool) : F → Bool
  | .atom i => v i
  | .neg a => !(look v a)
  | .meet a b => look v a && look v b
  | _ => false

theorem look_iff (w : World r) (v : Nat → Bool) (a : F) (h : flat a = true)
    (matchAt : ∀ i ∈ atoms a, v i=true ↔ holds w (atom i)) :
    look v a = true ↔ holds w a := by
  induction a with
  | atom i => exact matchAt i (List.Mem.head _)
  | neg a ih =>
    have t : holds w (neg a) ↔ ¬holds w a := w.val.no a
    rw [look,t,←ih h matchAt]
    cases look v a <;> decide
  | meet a b ih jh =>
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp h
    have t : holds w (meet a b) ↔ holds w a ∧ holds w b := w.val.both _ _
    rw [look,Bool.and_eq_true,t,ih p (fun i m => matchAt i (List.mem_append_of_mem_left _ m)),
      jh q (fun i m => matchAt i (List.mem_append_of_mem_right _ m))]
  | app _ _ _ | untilF _ _ _ _ => cases h

def brute (a : F) : Bool :=
  (Tableau.Enum.assignments (B:=Bool) (atoms a)).any (fun v => look v a)

def singleWorld (r : Bool) (v : Nat → Bool) : World r :=
  atPoint Delay.single (by cases r; exact True.intro;exact Delay.exact_single)
    (fun i _ _ => v i=true) 0 ()

theorem brute_iff (r : Bool) (a : F) (h : flat a=true) :
    brute a=true ↔ ∃ w : World r, holds w a := by
  rw [brute,List.any_eq_true]
  constructor
  · rintro ⟨v,_,m⟩
    exact ⟨singleWorld r v,(look_iff (singleWorld r v) v a h (fun _ _ => Iff.rfl)).mp m⟩
  · rintro ⟨w,k⟩
    letI : DecidablePred (fun i => holds w (atom i)) := fun _ => Classical.propDecidable _
    obtain ⟨v,m,e⟩ := Tableau.Enum.assignments_agree (fun i => decide (holds w (atom i))) (atoms a)
    exact ⟨v,m,(look_iff w v a h (fun i t => by rw [e i t];simp)).mpr k⟩

def table (r : Bool) (L : List F) (q : A.val → F) (x : RowB A) : Bool :=
  let a := meet (pack L) (pack (pin q x))
  if flat a then brute a else rawTable r L q x

theorem table_iff (r : Bool) (L : List F) (q : A.val → F) (x : RowB A) :
    table r L q x = true ↔ ∃ w : World r, models L w ∧ reads q w x := by
  unfold table
  dsimp only
  split
  · rename_i h
    rw [brute_iff r _ h]
    have test (w : World r) : holds w (meet (pack L) (pack (pin q x))) ↔
        models L w ∧ reads q w x :=
      (w.val.both _ _).trans (and_congr (pack_at w.val L)
        ((pack_at w.val _).trans (pin_iff q w x)))
    simp only [test]
  · exact raw_iff ..

theorem agrees (r : Bool) (L : List F) (q : A.val → F) (x : RowB A) :
    table r L q x = rawTable r L q x :=
  Bool.eq_iff_iff.mpr ((table_iff ..).trans (raw_iff ..).symm)
def Agree (q : A.val → F) (u v : World r) := ∀ i, holds u (q i) ↔ holds v (q i)
def Collision (r : Bool) (L R : List F) (q : A.val → F) :=
  ∃ u v : World r, models L u ∧ models R v ∧ Agree q u v

def bools : Domain := ⟨⟨Bool,[false,true],fun b => by cases b <;> simp⟩,false⟩
open Classical
noncomputable def row (q : A.val → F) (w : World r) : RowB A := by
  exact fun i => decide (holds w (q i))

theorem row_reads (q : A.val → F) (w : World r) : reads q w (row q w) := by
  intro i
  simp [row]

theorem coincide (r : Bool) (L R : List F) (q : A.val → F) :
    Collision r L R q ↔ ∃ x, table r L q x = true ∧ table r R q x = true := by
  constructor
  · rintro ⟨u,v,h,k,e⟩
    exact ⟨row q u,(table_iff ..).mpr ⟨u,h,row_reads q u⟩,
      (table_iff ..).mpr ⟨v,k,fun i => (e i).symm.trans (row_reads q u i)⟩⟩
  · rintro ⟨x,a,b⟩
    obtain ⟨u,h,p⟩ := (table_iff ..).mp a
    obtain ⟨v,k,t⟩ := (table_iff ..).mp b
    exact ⟨u,v,h,k,fun i => (p i).trans (t i).symm⟩

section
variable [DecidableEq A.val]

def patterns (A : Scope) [DecidableEq A.val] : List (RowB A) :=
  Tableau.Enum.assignments A.all

theorem exhaustive (x : RowB A) : x ∈ patterns A := by
  obtain ⟨y,z,t⟩ := Tableau.Enum.assignments_agree x A.all
  exact (show y=x from funext fun i => t i (A.cover i)) ▸ z

theorem pattern_count (A : Scope) [DecidableEq A.val] :
    (patterns A).length = 2 ^ A.all.length := Tableau.Enum.assignments_length A.all

def clauses (r : Bool) (L : List F) (q : A.val → F) : List (RowB A) → F
  | [] => bot
  | x::xs => if table r L q x then joinF (pack (pin q x)) (clauses r L q xs)
      else clauses r L q xs

def summaryF (r : Bool) (L : List F) (q : A.val → F) : F :=
  clauses r L q (patterns A)

def clashes (r : Bool) (L R : List F) (q : A.val → F) : Bool :=
  (patterns A).any (fun x => table r L q x && table r R q x)

theorem clashes_iff (r : Bool) (L R : List F) (q : A.val → F) :
    clashes r L R q = true ↔ Collision r L R q := by
  rw [coincide,clashes,List.any_eq_true]
  simp only [exhaustive,true_and,Bool.and_eq_true]

theorem clauses_iff (L : List F) (q : A.val → F) (w : World r) (xs : List (RowB A)) :
    holds w (clauses r L q xs) ↔ ∃ x ∈ xs, table r L q x = true ∧ reads q w x := by
  induction xs with
  | nil => simp [clauses,holds,false_at]
  | cons x xs ih =>
    have e : holds w (pack (pin q x)) ↔ reads q w x := (pack_at w.val _).trans (pin_iff q w x)
    have a : holds w (joinF (pack (pin q x)) (clauses r L q xs)) ↔
        holds w (pack (pin q x)) ∨ holds w (clauses r L q xs) := w.val.either _ _
    rw [clauses]
    cases b : table r L q x <;>
      simp [b,a,ih,e,List.mem_cons,or_and_right,exists_or]

theorem summary_iff (L : List F) (q : A.val → F) (w : World r) :
    holds w (summaryF r L q) ↔ ∃ u : World r, models L u ∧ Agree q u w := by
  rw [summaryF,clauses_iff]
  constructor
  · rintro ⟨x,_,h,p⟩
    obtain ⟨u,z,a⟩ := (table_iff ..).mp h
    exact ⟨u,z,fun i => (a i).trans (p i).symm⟩
  · rintro ⟨u,z,e⟩
    exact ⟨row q u,exhaustive _,(table_iff ..).mpr ⟨u,z,row_reads q u⟩,
      fun i => (e i).symm.trans (row_reads q u i)⟩

def Visible (r : Bool) (q : A.val → F) (a : F) :=
  ∀ u v : World r, Agree q u v → (holds u a ↔ holds v a)

theorem visible_summary (r : Bool) (q : A.val → F) (L : List F) :
    Visible r q (summaryF r L q) := by
  intro u v h
  rw [summary_iff,summary_iff]
  exact ⟨fun ⟨w,z,e⟩ => ⟨w,z,fun i => (e i).trans (h i)⟩,
    fun ⟨w,z,e⟩ => ⟨w,z,fun i => (e i).trans (h i).symm⟩⟩

theorem strongest (L : List F) (q : A.val → F) (a : F) (p : Visible r q a) :
    checkLocal r L a = true ↔ checkLocal r [summaryF r L q] a = true := by
  rw [member,member]
  constructor
  · intro h w m
    obtain ⟨u,z,e⟩ := (summary_iff ..).mp (m _ (.head _))
    exact (p u w e).mp (h u z)
  · intro h w m
    apply h w
    intro b e
    simp at e;subst b
    exact (summary_iff ..).mpr ⟨w,m,fun _ => Iff.rfl⟩

theorem separates (r : Bool) (L R : List F) (q : A.val → F) :
    ¬Collision r L R q ↔
      checkLocal r L (summaryF r L q) = true ∧ checkLocal r R (neg (summaryF r L q)) = true := by
  rw [member,member]
  constructor
  · intro h
    refine ⟨fun w z => (summary_iff ..).mpr ⟨w,z,fun _ => Iff.rfl⟩,fun w z => (w.val.no _).mpr ?_⟩
    intro e
    obtain ⟨u,p,k⟩ := (summary_iff ..).mp e
    exact h ⟨u,w,p,z,k⟩
  · rintro ⟨_,g⟩ ⟨u,w,p,z,k⟩
    exact (w.val.no _).mp (g w z) ((summary_iff ..).mpr ⟨u,p,k⟩)

theorem separator_iff (r : Bool) (L R : List F) (q : A.val → F) :
    clashes r L R q = false ↔ ∃ a, Visible r q a ∧ checkLocal r L a = true ∧
      checkLocal r R (neg a) = true := by
  rw [← Bool.not_eq_true,clashes_iff]
  constructor
  · intro h
    exact ⟨_,visible_summary r q L,(separates ..).mp h⟩
  · rintro ⟨a,p,h,k⟩ ⟨u,v,x,y,e⟩
    exact (v.val.no _).mp ((member ..).mp k v y) ((p u v e).mp ((member ..).mp h u x))
end
section
local instance : Add Bool := ⟨or⟩
local instance : Mul Bool := ⟨and⟩
local instance : OfNat Bool 0 := ⟨false⟩
local instance : OfNat Bool 1 := ⟨true⟩
local instance : Rig Bool where
  plus a b := by cases a <;> cases b <;> rfl
  times a b := by cases a <;> cases b <;> rfl
  asAdd a b c := by cases a <;> cases b <;> cases c <;> rfl
  asMul a b c := by cases a <;> cases b <;> cases c <;> rfl
  az a := by cases a <;> rfl
  mo a := by cases a <;> rfl
  mz a := by cases a <;> rfl
  dist a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem total_iff {I : Type} (p : I → Bool) (xs : List I) :
    total p xs = true ↔ ∃ i ∈ xs, p i=true := by
  induction xs with
  | nil => exact ⟨fun e => (by cases e),fun ⟨_,z,_⟩ => (by cases z)⟩
  | cons i xs ih =>
    change (p i || total p xs) = true ↔ _
    simp [ih,List.mem_cons,or_and_right,exists_or]

theorem projected (j : Emb Z B) (p : RowB B → Bool) (x : RowB Z) :
    proj (D:=bools) j p x = true ↔ ∃ y, cut (D:=bools) j y=x ∧ p y=true := by
  rw [proj,total_iff]
  constructor
  · rintro ⟨y,_,e⟩
    split at e
    · exact ⟨y,by assumption,e⟩
    · cases e
  · rintro ⟨y,a,b⟩
    exact ⟨y,rows_all _,by rw [if_pos a,b]⟩

noncomputable def retain (op : Operator Bool) (r : Bool) (L R : List F)
    (i : Emb Z A) (j : Emb Z B) (p : A.val → F) (q : B.val → F) :=
  op.run (D:=bools) i j (table r L p) (table r R q)

theorem retain_iff (op : Operator Bool) (law : Laws op) (pol : PolynomialOp op)
    (r : Bool) (L R : List F) (i : Emb Z A) (j : Emb Z B)
    (p : A.val → F) (q : B.val → F) (x : RowB A) :
    retain op r L R i j p q x = true ↔
      ∃ u v : World r, models L u ∧ models R v ∧ reads p u x ∧
        ∀ k, holds u (p (i.use k)) ↔ holds v (q (j.use k)) := by
  have lat : LatticeRig Bool :=
    ⟨fun b => by cases b <;> rfl,fun b => by cases b <;> rfl⟩
  rw [pol.standard_eq law lat]
  change (table r L p x && proj (D:=bools) j (table r R q) (cut i x)) = true ↔ _
  rw [Bool.and_eq_true,projected,table_iff]
  constructor
  · rintro ⟨⟨u,a,b⟩,y,e,m⟩
    obtain ⟨v,c,d⟩ := (table_iff ..).mp m
    refine ⟨u,v,a,c,b,fun k => ?_⟩
    have eq : y (j.use k)=x (i.use k) := congrFun e k
    rw [b,d,eq]
  · rintro ⟨u,v,a,c,b,d⟩
    refine ⟨⟨u,a,b⟩,row q v,?_,(table_iff ..).mpr ⟨v,c,row_reads q v⟩⟩
    funext k
    have e := (row_reads q v (j.use k)).symm.trans ((d k).symm.trans (b (i.use k)))
    exact Bool.eq_iff_iff.mpr e

theorem retained_collision (op : Operator Bool) (law : Laws op) (pol : PolynomialOp op)
    (r : Bool) (L R : List F) (i : Emb Z A) (j : Emb Z B)
    (p : A.val → F) (q : B.val → F) (same : ∀ k, p (i.use k)=q (j.use k)) :
    (∃ x, retain op r L R i j p q x = true) ↔ Collision r L R (A:=Z) (fun k => p (i.use k)) := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨u,v,a,b,_,t⟩ := (retain_iff op law pol ..).mp e
    exact ⟨u,v,a,b,fun k => by have d := t k; rw [← same k] at d; exact d⟩
  · rintro ⟨u,v,a,b,t⟩
    exact ⟨row p u,(retain_iff op law pol ..).mpr
      ⟨u,v,a,b,row_reads p u,fun k => by rw [←same k];exact t k⟩⟩

theorem synthesis (op : Operator Bool) (law : Laws op) (pol : PolynomialOp op)
    (r : Bool) (L R : List F) (i : Emb Z A) (j : Emb Z B) [DecidableEq Z.val]
    (p : A.val → F) (q : B.val → F) (same : ∀ k, p (i.use k)=q (j.use k)) :
    (¬∃ x, retain op r L R i j p q x = true) ↔
    ∃ a, Visible r (A:=Z) (fun k => p (i.use k)) a ∧
      checkLocal r L a = true ∧ checkLocal r R (neg a) = true := by
  rw [retained_collision op law pol r L R i j p q same,← separator_iff,
    ← Bool.not_eq_true,clashes_iff]
end

open Certificates
def pairRead (r : Bool) (q : A.val → F) (i : A.val) (w : World r × World r) :=
  holds w.1 (q i) ↔ holds w.2 (q i)
def safe (r : Bool) (L R : List F) (w : World r × World r) :=
  ¬(models L w.1 ∧ models R w.2)

theorem minimal (r : Bool) (L R : List F) (q : A.val → F) [DecidableEq A.val] :
    Minimal (pairRead r q) (safe r L R) (fun _ => True) ↔
    clashes r L R q = false ∧ ∀ i, ∃ u v : World r, models L u ∧ models R v ∧
      ¬(holds u (q i) ↔ holds v (q i)) ∧ ∀ j, j ≠ i → (holds u (q j) ↔ holds v (q j)) := by
  rw [minimalIff,← Bool.not_eq_true,clashes_iff]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨fun ⟨u,v,a,b,e⟩ => h (u,v) (fun i _ => e i) ⟨a,b⟩,fun i => ?_⟩
    obtain ⟨⟨u,v⟩,z,p,t⟩ := k i trivial
    obtain ⟨a,b⟩ := Classical.byContradiction z
    exact ⟨u,v,a,b,p,fun j => t j trivial⟩
  · rintro ⟨h,k⟩
    refine ⟨fun w e z => h ⟨w.1,w.2,z.1,z.2,fun i => e i trivial⟩,fun i _ => ?_⟩
    obtain ⟨u,v,a,b,p,t⟩ := k i
    exact ⟨(u,v),fun z => z ⟨a,b⟩,p,fun j _ => t j⟩
namespace Tests

def one : Scope := ⟨Unit,[()],fun x => by cases x; simp⟩
def pair : Scope := ⟨Bool,[false,true],fun b => by cases b <;> simp⟩
instance : DecidableEq one.val := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq pair.val := inferInstanceAs (DecidableEq Bool)

def p := atom 0
def j := atR .joint p
def e := atR .one p
def viewOne (a : F) : one.val → F := fun _ => a

theorem no_common :
    ¬∃ w : World true, models [j] w ∧ models [neg e] w := by
  have t : checkLocal true [j] e = true := by
    rw [check_repaired,finite_repaired]
    exact changed_answer.2.1
  rintro ⟨w,h,k⟩
  exact (w.val.no _).mp (k _ (.head _)) ((member ..).mp t w h)

theorem insufficient :
    Collision true [j] [neg e] (A:=one) (viewOne (neg bot)) := by
  let u := singleWorld true (fun _ => true)
  let v := singleWorld true (fun _ => false)
  refine ⟨u,v,?_,?_,fun _ => iff_of_true ((u.val.no bot).mpr (false_at _))
    ((v.val.no bot).mpr (false_at _))⟩
  · intro a ha
    simp at ha;subst a
    exact fun _ _ => rfl
  · intro a ha
    simp at ha;subst a
    exact fun t => Bool.noConfusion (show false=true from t () trivial)

theorem distinguishes :
    clashes true [j] [neg e] (A:=one) (viewOne e) = false ∧
    clashes false [j] [neg e] (A:=one) (viewOne e) = true := by
  constructor
  · rw [← Bool.not_eq_true,clashes_iff]
    rintro ⟨u,v,h,k,a⟩
    apply no_common
    refine ⟨u,h,fun b m => ?_⟩
    simp at m;subst b
    exact (u.val.no e).mpr fun b => (v.val.no _).mp (k _ (.head _)) ((a ()).mp b)
  · rw [clashes_iff]
    apply Classical.byContradiction
    intro no
    apply changed_answer.2.2
    apply (check_original ..).mp
    apply (member ..).mpr
    intro w h
    apply Classical.byContradiction
    intro n
    refine no ⟨w,w,h,fun b m => ?_,fun _ => Iff.rfl⟩
    simp at m;subst b
    exact (w.val.no _).mpr n

def agree := equivF (atom 0) (atom 1)
def viewPair : pair.val → F := fun b => if (show Bool from b) then atom 1 else atom 0

theorem correlation :
    clashes true [agree] [neg agree] (A:=one) (viewOne (atom 0)) = true ∧
    clashes true [agree] [neg agree] (A:=one) (viewOne (atom 1)) = true ∧
    clashes true [agree] [neg agree] (A:=pair) viewPair = false := by
  have both (b : Bool) : holds (singleWorld true (fun _ => b)) agree :=
    ((singleWorld true (fun _ => b)).val.iffV _ _).mpr Iff.rfl
  let v := singleWorld true (fun i => decide (i = 1))
  have k : holds v (neg agree) := by
    apply (v.val.no _).mpr
    intro m
    have d := (v.val.iffV _ _).mp m
    exact Bool.noConfusion (show false=true from d.mpr rfl)
  have overlap (i : Nat) :
      Collision true [agree] [neg agree] (A:=one) (viewOne (atom i)) := by
    refine ⟨singleWorld true (fun _ => decide (i = 1)),v,?_,?_,fun _ => Iff.rfl⟩
    · intro a h;simp at h;subst a;exact both _
    · intro a h;simp at h;subst a;exact k
  refine ⟨(clashes_iff ..).mpr (overlap 0),(clashes_iff ..).mpr (overlap 1),?_⟩
  rw [← Bool.not_eq_true,clashes_iff]
  rintro ⟨x,y,l,g,h⟩
  have eq := (x.val.iffV _ _).mp (l _ (.head _))
  exact (y.val.no _).mp (g _ (.head _)) ((y.val.iffV _ _).mpr
    ((h false).symm.trans (eq.trans (h true))))
end Tests
end Foundations.Knowledge
