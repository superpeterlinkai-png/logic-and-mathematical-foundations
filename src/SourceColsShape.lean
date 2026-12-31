import SourceColsSpec
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Tableau Agency Sweep
attribute [local instance] columnEnum
variable {A : Type} {m : Nat}

def isGrand : Formula A → Bool
  | .modal .grand _ => true
  | _ => false

theorem isGrand_iff (p : Formula A) : isGrand p=true ↔ top p=some .grand := by
  cases p with
  | modal a _ => cases a <;> simp [isGrand,top]
  | _ => simp [isGrand,top]

/-- 第四位给出模态结点的分隔符。模态数字从低位开始，正偶数编码 stit，1 编码 grand。 -/
def signature (size : Bool) : Word :=
  if size then [true,true,true,false,true,true,false] else [true,true,true,false,true,false]

def matchesHead : Word → Word → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => if x=y then matchesHead xs ys else false

def label (size : Bool) (p : Formula A) := if size then isGrand p else isStit p

theorem code_label (size : Bool) (p : Formula (Fin m)) :
    matchesHead (signature size) (Keys.key p) = label size p := by
  cases p with
  | modal a g =>
    cases a with
    | box | grand =>
      cases size <;> simp [Keys.key,BitSyntax.write,BitSyntax.unary,BitSyntax.mode,
        BitSyntax.put,signature,matchesHead,isGrand,isStit,label]
    | stit i =>
      have h : BitSyntax.put (2*i.val+2) (BitSyntax.write g []) =
          true::false::BitSyntax.put ((2*i.val+2)/2) (BitSyntax.write g []) := by
        rw [BitSyntax.put,dif_neg (by omega),decide_eq_false (by omega)]
      cases size <;> simp [Keys.key,BitSyntax.write,BitSyntax.unary,BitSyntax.mode,
        h,signature,matchesHead,isGrand,isStit,label]
    | ought i =>
      let z := BitSyntax.write g []
      have h : BitSyntax.put (2*i.val+3) z =
          true::true::true::decide (((2*i.val+3)/2)%2=1)::BitSyntax.put (((2*i.val+3)/2)/2) z := by
        rw [BitSyntax.put,dif_neg (by omega),decide_eq_true (by omega)]
        conv => lhs; arg 2; arg 2; rw [BitSyntax.put,dif_neg (by omega)]
      change matchesHead (signature size) (true::true::true::false::BitSyntax.put (2*i.val+3) z) = _
      rw [h]
      cases size <;> rfl
  | _ => cases size <;> rfl

def block (size b : Bool) : Word :=
  if size then (if b then [true,true,true] else [true]) else [b]

def stream (size : Bool) : List (Formula A) → Word
  | [] => []
  | p::ps => block size (label size p) ++ stream size ps

theorem stit_stream (ps : List (Formula A)) : stream false ps = ps.map isStit := by
  induction ps <;> simp [stream,block,label, *]

def span : List (Formula A) → Nat
  | [] => 0
  | p::ps => (if isGrand p then 3 else 1) + span ps

theorem marks_add (n k : Nat) : marks (n+k)=marks n ++ marks k := by
  induction n with
  | zero => simp [marks]
  | succ n ih => rw [Nat.succ_add,marks,marks,ih,List.cons_append]

theorem size_stream (ps : List (Formula A)) : stream true ps = marks (span ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [stream,span,marks_add,ih]
    cases a : isGrand p <;> simp [block,label,a,marks]

theorem length_stream (size : Bool) (ps : List (Formula A)) :
    (stream size ps).length ≤ 3*ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [stream,List.length_append,List.length_cons,block]
    split <;> (try split) <;> simp only [List.length_cons,List.length_nil] <;> omega

def columns (f : Formula (Fin m)) (xs : List (Formula (Fin m))) :=
  Enum.select (fun p => p ∈ parts f) xs

def grands (f : Formula (Fin m)) (xs : List (Formula (Fin m))) :=
  Enum.select (fun p : Col f => top p.val=some .grand) (columns f xs)

theorem tabulated (f : Formula (Fin m)) (xs : List (Formula (Fin m)))
    (h : ∀ p, p ∈ xs → p ∈ parts f) :
    span xs=(columns f xs).length + 2*(grands f xs).length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have m := h p (.head _)
    have e := ih (fun x y => h x (.tail _ y))
    unfold grands columns at e ⊢
    rw [span,Enum.select,dif_pos m,Enum.select,List.length_cons]
    by_cases q : top p=some .grand
    · rw [dif_pos q,if_pos ((isGrand_iff _).mpr q),List.length_cons]
      omega
    · rw [dif_neg q,if_neg (fun a => q ((isGrand_iff _).mp a))]
      omega

theorem width_eq (f : Formula (Fin m)) : Bound.width f=m+span (parts f) := by
  have z : span (parts f) = Bound.size (Col f) + 2*Bound.size (Grand f) :=
    tabulated f (parts f) (fun _ h => h)
  rw [Bound.width,BitSyntax.count,z]
  omega

end Foundations.Machine.SourceCols
