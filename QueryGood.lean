import QueryAgents
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

def clauseG (b : Fields I) (x j p q : I) :=
  conj (imp (shapeG (BitSyntax.unary 1 []) j p none)
      (iffG (readG b.cols x j) (flip (readG b.cols x p))))
  (conj (imp (shapeG (BitSyntax.unary 2 []) j p (some q))
      (iffG (readG b.cols x j) (conj (readG b.cols x p) (readG b.cols x q))))
    (modesG b x j p))

theorem rule_ok (e : Context N d b a T) (x' : At N d x (Keys.row v))
    (j' : At N d j (colKey s)) (p' : At N d p (colKey u)) {z : Col f}
    (q' : At N d q (colKey z)) :
    Proves N (clauseG b x j p q) d (Clause a T v s u z) := by
  have h := e.large
  have n := match_ok (o:=none) j' p' (y:=[]) ⟨rfl,Nat.zero_le _⟩ (BitSyntax.unary 1 [])
    (Nat.le_trans (by decide : (BitSyntax.unary 1 []).length≤64) h) h
  have c := match_ok (o:=some q) j' p' (y:=colKey z) q' (BitSyntax.unary 2 [])
    (Nat.le_trans (by decide : (BitSyntax.unary 2 []).length≤64) h) h
  have J := bit_ok e.cols x' j' h
  have P := bit_ok e.cols x' p' h
  have Q := bit_ok e.cols x' q' h
  refine ((n.change ?_).implies (J.iff (P.not h) h) h).and
    (((c.change ?_).implies (J.iff (P.and Q h) h) h).and (modes_ok e x' j' p') h) h
  · rw [List.append_nil,colKey,colKey,unary_key,Keys.key_eq]
  · rw [colKey,colKey,colKey,binary_key,Keys.key_eq]

def localG (b : Fields I) (x : I) :=
  checkAll b.cols (checkAll (some b.cols) (checkAll (some (some b.cols))
    (clauseG b.up.up.up (shift x) (some (some none)) (some none) none)))

theorem local_ok (e : Context N d b a T) (x' : At N d x (Keys.row v)) :
    Proves N (localG b x) d (∀ j : Col f, Tableau.Test a T v j.val) := by
  refine e.parts.every (fun j => Proves.change (P:=∀ p q, Clause a T v j p q) ?_ (clause_iff _ _)) e.large
  refine (e.parts.up _).every (fun p => ((e.parts.up _).up _).every (fun q => ?_) e.large) e.large
  exact rule_ok (((e.up _).up _).up _) (((x'.up _).up _).up _) (((e.parts.bind j).up _).up _)
    (((e.parts.up _).bind p).up _) (((e.parts.up _).up _).bind q)

def good (b : Fields I) : Code I :=
  conj (serial b.rows b.ideal)
    (conj (independent b.rows b.act) (checkAll b.rows (localG b.up none)))

theorem good_ok (e : Context N d b a T) : Proves N (good b) d (Good a T) := by
  apply Proves.change (P:=Rectangular.Local a T)
  · refine (serial_ok e.rows e.ideal e.large).and
      ((independent_ok e.rows e.act e.large).and ?_ e.large) e.large
    apply Proves.change (P:=∀ x : Live T, ∀ j : Col f, Tableau.Test a T x.val j.val)
    · exact e.rows.every (fun x => local_ok (e.up _) (e.rows.bind x)) e.large
    · exact ⟨fun u x l => u ⟨x,l⟩,fun u x => u x.val x.property⟩
  · exact (Rectangular.good a T).symm

theorem row_range (i : I) (T : Table f) (e : d i=Sweep.pack Keys.row (Enum.vals.filter T))
    (l : (d i).length≤N) : Range N d i (rowKey (T:=T)) := by
  refine ⟨⟨Enum.select (fun x => T x=true) Enum.vals,?_,
    fun x => Enum.select_mem (fun y => T y=true) x.property (Enum.all x.val)⟩,l⟩
  rw [e]
  have eq (xs : List (Row f)) : Sweep.pack Keys.row (xs.filter T) =
      Sweep.pack (rowKey (T:=T)) (Enum.select (fun x => T x=true) xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : T x <;> simp [Enum.select,h,Sweep.pack,ih,rowKey]
  exact eq _

def Fields.list (b : Fields I) :=
  [b.rows,b.cols,b.act,b.ideal,b.st,b.ot,b.actionPair,b.idealPair]

attribute [local instance] goodDec
theorem good_run (b : Fields I) (a : Holders (Fin m)) (T : Table f) (d : Data I) (N : Nat)
    (large : 64 ≤ N) (rows : d b.rows=Sweep.pack Keys.row (Enum.vals.filter T))
    (cols : d b.cols=columns f)
    (act : d b.act=Sweep.pack (actMask f a) (BitSyntax.agentsList m))
    (ideal : d b.ideal=Sweep.pack (idealMask f) (BitSyntax.agentsList m))
    (st : d b.st=Sweep.pack (fun i => Masks.tag (.stit i)) (BitSyntax.agentsList m))
    (ot : d b.ot=Sweep.pack (fun i => Masks.tag (.ought i)) (BitSyntax.agentsList m))
    (ac : d b.actionPair=Sweep.pack (decorated (actMask f a) Mode.stit) (BitSyntax.agentsList m))
    (ic : d b.idealPair=Sweep.pack (decorated (idealMask f) Mode.ought) (BitSyntax.agentsList m))
    (fit : ∀ i ∈ b.list, (d i).length ≤ N) :
    Fast N (good b).power (good b).prog d (decide (Good a T)) := by
  apply Proves.fast
  apply good_ok (b:=b)
  refine ⟨large,row_range _ T rows (fit _ (by simp [Fields.list])),
    ⟨cols,by rw [← cols];exact fit _ (by simp [Fields.list])⟩,
    ⟨⟨_,act,BitSyntax.cover⟩,?_⟩,⟨⟨_,ideal,BitSyntax.cover⟩,?_⟩,
    ⟨⟨_,st,BitSyntax.cover⟩,?_⟩,⟨⟨_,ot,BitSyntax.cover⟩,?_⟩,
    ⟨⟨_,ac,BitSyntax.cover⟩,?_⟩,⟨⟨_,ic,BitSyntax.cover⟩,?_⟩⟩ <;>
    exact fit _ (by simp [Fields.list])

end Foundations.Machine.Query
