import SourceBudget
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.SourceMasks
open Agency Tableau Front Retain Sweep
open Query (At Proves checkSome shapeG match_ok modal_key)
open SourceCols (number numbered)
attribute [local instance] columnEnum
variable {I : Type} {m : Nat} {f : Formula (Fin m)} {d : Data I} {k j z : I}

theorem col_range (h : d k=Retain.columns f) :
    Query.Range (scale f) d k (colKey (f:=f)) :=
  ⟨⟨Enum.vals,h.trans (columns_eq f),Enum.all⟩,by rw [h];exact columns_fits f⟩

theorem num_range (f : Formula (Fin m)) (h : d k=numbered m) :
    Query.Range (scale f) d k (number (m:=m)) :=
  ⟨⟨_,h,BitSyntax.cover⟩,by rw [h];exact numbered_fits f⟩

theorem modal_split (x : Col f) (a : Mode (Fin m)) :
    (∃ y : Col f, x.val=.modal a y.val) ↔ top x.val=some a := by
  constructor
  · rintro ⟨y,e⟩;rw [e];rfl
  · rcases x with ⟨p,e⟩
    change top p=some a → _
    cases p with
    | modal b q =>
      intro u
      have l : q ∈ parts f := downward e _ (.tail _ (self_part q))
      have g : b=a := Option.some.inj u
      subst b
      exact ⟨⟨q,l⟩,rfl⟩
    | _ => exact fun u => by cases u

theorem same_number (i a : Fin m) : number i=[]++(number a++[]) ↔ i=a := by
  rw [List.nil_append,List.append_nil]
  constructor
  · intro e
    have g := congrArg List.length e
    rw [number,number,bars_len,bars_len] at g
    exact Fin.ext g
  · exact fun e => e ▸ rfl

theorem highest {m : Nat} (i : Fin (m+1)) :
    (¬∃ a : Fin (m+1), number a=[true]++(number i++[])) ↔ i=Fin.last m := by
  rw [List.append_nil]
  constructor
  · intro h
    by_cases e : i.val=m
    · exact Fin.ext e
    · exact False.elim (h ⟨⟨i.val+1,by omega⟩,rfl⟩)
  · rintro rfl ⟨a,e⟩
    have z := congrArg List.length e
    rw [number,number,bars_len,List.length_append,List.length_cons,List.length_nil,bars_len] at z
    have w : (Fin.last m).val=m := rfl
    omega

/-- 枚举顺序以最大下标起头。单主体时两个保管者恰好重合。 -/
theorem holder_r (m : Nat) : (holders (0 : Fin (m+1))).r=Fin.last m := by
  change (other (0 : Fin (m+1)) (BitSyntax.agentsList (m+1))).val=_
  cases m with
  | zero => rfl
  | succ m =>
    have e : Fin.last (m+1)≠(0 : Fin (m+1+1)) :=
      fun g => Nat.succ_ne_zero _ (congrArg Fin.val g)
    rw [BitSyntax.agentsList,other,dif_neg e]

variable [DecidableEq I]

def modalTest (k j z : I) := checkSome k
  (shapeG (BitSyntax.unary 3 []) (some j) (some z) (some none))

theorem modal_result {a : Mode (Fin m)} {x : Col f}
    (u : d k=Retain.columns f) (b : At (scale f) d j (colKey x))
    (v : At (scale f) d z (Masks.tag a)) :
    Proves (scale f) (modalTest k j z) d (top x.val=some a) := by
  have h := scaled f
  have r := col_range u
  apply Proves.change (P:=∃ y : Col f, x.val=.modal a y.val) _ (modal_split x a)
  apply r.some _ h
  intro y
  let w := colKey y
  have e : (BitSyntax.unary 3 []).length ≤ scale f := by
    change 4 ≤ _; omega
  have l := match_ok (o:=some none) (y:=w) (b.up w) (v.up w)
    ⟨rfl,(r.bind y).2⟩ (BitSyntax.unary 3 []) e h
  apply l.change
  change Keys.key x.val=Query.head a ++ Keys.key y.val ↔ _
  rw [modal_key,Keys.key_eq]

def sameTest (j z : I) := shapeG [] j z none

theorem same_result {i a : Fin m}
    (x : At (scale f) d j (number i)) (y : At (scale f) d z (number a)) :
    Proves (scale f) (sameTest j z) d (i=a) :=
  (match_ok (o:=none) (y:=[]) x y ⟨rfl,Nat.zero_le _⟩ [] (Nat.zero_le _) (scaled f)).change
    (same_number i a)

def lastTest (k j : I) := Query.flip (checkSome k (shapeG [true] none (some j) none))

theorem last_result {f : Formula (Fin (m+1))} {i : Fin (m+1)}
    (u : d k=numbered (m+1)) (x : At (scale f) d j (number i)) :
    Proves (scale f) (lastTest k j) d (i=(holders (0 : Fin (m+1))).r) := by
  rw [holder_r,← highest]
  have h := scaled f
  have r := num_range f u
  apply Proves.not _ h
  apply r.some _ h
  intro a
  exact match_ok (o:=none) (y:=[]) (r.bind a) (x.up _)
    ⟨rfl,Nat.zero_le _⟩ [true] (by change 1 ≤ _;omega) h

def zeroTest (j : I) : Retain.Test I :=
  ⟨Bool,inferInstance,inferInstance,.act fun v u => match u with
    | .out => .push (v (.arg j)).isNone
    | _ => .keep⟩

theorem zero_result {f : Formula (Fin (m+1))} {i : Fin (m+1)}
    (x : At (scale f) d j (number i)) :
    Fast (scale f) 5 (zeroTest j) d (decide (i=(holders (0 : Fin (m+1))).l)) := by
  have a : (d j).head?.isNone=decide (i=(holders (0 : Fin (m+1))).l) := by
    rw [x.1,number]
    change (bars i.val).head?.isNone=decide (i=0)
    by_cases e : i=0
    · subst i;rfl
    rw [decide_eq_false e]
    cases g : i.val with
    | zero => exact False.elim (e (Fin.ext g))
    | succ _ => rfl
  refine ⟨1,?_,positive (scaled f) 5⟩
  rw [← a]
  apply Fetch.act_eq;intro r;cases r <;> rfl

end Foundations.Machine.SourceMasks
