import LassoClock
set_option autoImplicit false
namespace Foundations.Lasso
open Recall Tableau Breakpoint Breakpoint.Clock Encoding
variable {Q A : Type} {L : Jobs Q}

/-- 可执行顶点。最后一项是指定路径的当前类型和轮指针。 -/
structure State (L : Jobs Q) where
  live : Q → Bool
  debt : Mark L → Bool
  root : Mark L

def State.view (s : State L) : Vertex L :=
  ⟨fun x => s.live x=true,fun x => s.debt x=true,s.root⟩

namespace Code

/-- 从低位开始读。编码只用于证明满射，搜索逐个读取编号。 -/
def pack : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * pack xs + (if b then 1 else 0)

theorem small (l : List Bool) : pack l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem low (b : Bool) (l : List Bool) : (pack (b::l)).testBit 0=b := by
  cases b <;> simp only [pack,Nat.testBit_zero] <;> simp <;> omega

theorem high (b : Bool) (l : List Bool) : pack (b::l) / 2=pack l := by
  rw [pack]
  split <;> omega

/-- 跳过一个字段，长度是枚举表的长度，重复项占不同位。 -/
def skip : List A → Nat → Nat
  | [],n => n
  | _::xs,n => skip xs (n / 2)

theorem skip_pack (xs : List A) (u : A → Bool) (l : List Bool) :
    skip xs (pack (xs.map u ++ l))=pack l := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.cons_append,skip,high,ih]

def lookup [DecidableEq A] (a : A) : List A → Nat → Bool
  | [],_ => false
  | x::xs,n => if a=x then n.testBit 0 else lookup a xs (n / 2)

theorem lookup_pack [DecidableEq A] (a : A) (xs : List A) (u : A → Bool)
    (l : List Bool) (h : a ∈ xs) : lookup a xs (pack (xs.map u ++ l))=u a := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil _ h)
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,lookup]
    split
    · rename_i e
      rw [low,e]
    · rename_i e
      rw [high]
      exact ih ((List.mem_cons.mp h).resolve_left e)

/-- 多个标志位为真时取第一个，全为假时取默认项。所有编号均可解读。 -/
def first (d : A) : List A → Nat → A
  | [],_ => d
  | x::xs,n => if n.testBit 0 then x else first d xs (n/2)

theorem first_pack [DecidableEq A] (a d : A) (xs : List A) (h : a ∈ xs) :
    first d xs (pack (xs.map (fun x => decide (a=x))))=a := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil _ h)
  | cons x xs ih =>
    rw [List.map_cons,first,low,high]
    simp only [decide_eq_true_eq]
    split
    · exact Eq.symm (by assumption)
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

variable [Enum Q] [DecidableEq Q] [Inhabited Q]

def decode (L : Jobs Q) (n : Nat) : State L :=
  let rest := skip (Enum.vals (A:=Q)) n
  ⟨fun x => lookup x Enum.vals n,fun x => lookup x Enum.vals rest,
    first (default, Fin.last _) Enum.vals (skip (Enum.vals (A:=Mark L)) rest)⟩

def fields (s : State L) :=
  (Enum.vals (A:=Q)).map s.live ++
    ((Enum.vals (A:=Mark L)).map s.debt ++
    (Enum.vals (A:=Mark L)).map (fun x => decide (s.root=x)))

theorem read_back (s : State L) : decode L (pack (fields s))=s := by
  unfold decode fields
  simp only [skip_pack,lookup_pack _ _ _ _ (Enum.all _),first_pack _ _ _ (Enum.all _)]

theorem fields_size (s : State L) : (fields s).length =
    (Enum.vals (A:=Q)).length + 2*(Enum.vals (A:=Q)).length*(L.length+1) := by
  have e : (Enum.vals (A:=Mark L)).length =
      (Enum.vals (A:=Q)).length * (L.length+1) := by
    rw [show (Enum.vals (A:=Mark L)) =
        Enum.cross Prod.mk (Enum.vals (A:=Q)) (Enum.vals (A:=Index L)) from rfl,
        Enum.cross_length, show (Enum.vals (A:=Index L)).length=L.length+1 from BitSyntax.count]
  simp only [fields,List.length_append,List.length_map,e,Nat.two_mul,Nat.add_mul]

theorem onto (f : BForm) (h : L.length ≤ nodes f) (s : Vertex L) :
    ∃ i : Fin (2^width Q f), (decode L i.val).view=s := by
  let v : State L := ⟨asBool s.live,asBool s.debt,s.root⟩
  have a : (fields v).length ≤ width Q f := by
    rw [fields_size,width]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _
  have b := Nat.lt_of_lt_of_le (small (fields v))
    (Nat.pow_le_pow_of_le_right (by decide : 0<2) a)
  refine ⟨⟨pack (fields v),b⟩,?_⟩
  change (decode L (pack (fields v))).view=s
  rw [read_back]
  simp only [State.view,v,asBool_iff]

end Code
end Foundations.Lasso
