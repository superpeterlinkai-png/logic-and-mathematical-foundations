import LassoCursor
import BridgeSearch
import MachineKeys
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Lasso.Storage
open Bridge Recall Encoding Breakpoint Machine
attribute [local instance] Tableau.Enum.eqDec
variable {f : BForm} {I : Type} {u : Nat}

/-- 对指针逐位标出其唯一位置。 -/
def pointer (i : Fin u) : Word := Keys.vector (fun j => decide (i=j))

theorem pointer_inj (i j : Fin u) : pointer i=pointer j ↔ i=j := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  rw [pointer,pointer,Keys.vector_injective] at h
  have a := congrFun h j
  simpa using a

theorem pointer_len (i : Fin u) : (pointer i).length=u := by
  rw [pointer,Keys.vector,List.length_map]
  exact BitSyntax.count

def marked (x : Row f × Fin u) : Word := Keys.vector x.1 ++ pointer x.2

theorem marked_inj (x y : Row f × Fin u) : marked x=marked y ↔ x=y := by
  have a : (Keys.vector x.1).length=(Keys.vector y.1).length := by
    simp only [Keys.vector,List.length_map]
  rw [marked,marked,Keys.split_at a,Keys.vector_injective,pointer_inj]
  exact ⟨fun ⟨a,b⟩ => Prod.ext a b,fun h => h ▸ ⟨rfl,rfl⟩⟩

theorem wide (f : BForm) : nodes f+1 ≤ W f := by
  have a : 1 ≤ (Tableau.Enum.vals (A:=Row f)).length := by
    rw [row_count]
    exact Nat.pow_pos (by decide)
  unfold W width
  apply Nat.le_trans _ (Nat.le_add_left ..)
  have b := Nat.mul_le_mul_right (nodes f+1) (show 1 ≤ 2*(Tableau.Enum.vals (A:=Row f)).length by omega)
  rw [Nat.one_mul] at b
  exact b

def size : List Word → Nat
  | [] => 0
  | x::xs => x.length+size xs

theorem size_le {A : Type} (xs : List A) (k : Nat) (g : A → Word)
    (h : ∀ x, (g x).length≤k) : size (xs.map g) ≤ xs.length*k := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih =>
    rw [List.map_cons,size,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

variable (t : Tests (Row f))

/-- 固定宽度各行顺次存放。包括原始类型、带指针类型、每个类型的任务结果和时间边。 -/
def tables : Nat :=
  let q := (types (Row f) f).vals
  let m := (t.marks f).vals
  size (q.map Keys.vector) + size (m.map marked) +
    size (q.map (fun x => (t.slots f).map (fun g => g x))) +
    size (q.map (fun x => q.map (t.step x)))

theorem five (a : Nat) : a+(a+a)+a+a ≤ 5*a := by omega

theorem tables_fit : tables t ≤ 5*(W f*W f) := by
  let q := (types (Row f) f).vals
  let m := (t.marks f).vals
  have a : q.length≤W f := (types (Row f) f).fits
  have b : m.length≤W f := (t.marks f).fits
  have c (x : Row f) : (Keys.vector x).length≤W f := by
    rw [Keys.vector,List.length_map]
    exact (cols f).fits
  have d := t.schedule_size f
  have e := wide f
  have p : (t.slots f).length≤W f := by
    rw [Tests.schedule,List.length_map] at d
    omega
  have z (x : Mark (t.schedule f)) : (marked x).length ≤ W f+W f := by
    rw [marked,List.length_append,pointer_len]
    exact Nat.add_le_add (c x.1) (by omega)
  have one := Nat.le_trans (size_le q _ _ c) (Nat.mul_le_mul_right _ a)
  have two := Nat.le_trans (size_le m _ _ z) (Nat.mul_le_mul_right _ b)
  have three := Nat.le_trans (size_le q (W f) (fun x => (t.slots f).map (fun g => g x))
    (fun _ => by rw [List.length_map];exact p)) (Nat.mul_le_mul_right _ a)
  have four := Nat.le_trans (size_le q (W f) (fun x => q.map (t.step x))
    (fun _ => by rw [List.length_map];exact a)) (Nat.mul_le_mul_right _ a)
  rw [Nat.mul_add] at two
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one two) three) four)
    (five _)

def tail (v : Mask f) (x : Row f) : Peak :=
  (tests (fun _ _ => false) (fun u q => (first v x u q).out)).boundedRun f (base f)

theorem tail_eq (v : Mask f) (x : Row f) : tail v x=suffix v x := by
  rw [tail,Tests.boundedRun_eq,suffix]

/-- 两层都用有限游标，另预留两套表。 -/
def profile (f : BForm) : Peak :=
  let z := (tests (f:=f) (fun v x => (tail v x).1) (fun _ q => label q f)).boundedRun f (reserve f)
  (z.1,z.2+10*(W f*W f))

theorem profile_eq (f : BForm) :
    profile f=((solve f).1,(solve f).2+10*(W f*W f)) := by
  simp only [profile,tail_eq,Tests.boundedRun_eq,Bridge.solve]

theorem covers (s : Tests (Row f)) :
    (solve f).2+tables s+tables t ≤ (profile f).2 := by
  rw [profile_eq]
  have a := tables_fit s
  have b := tables_fit t
  dsimp only
  omega

theorem profile_peak (f : BForm) : (profile f).2 ≤ 2^(4*nodes f+16) := by
  have a := width_bound f
  have b := Nat.mul_le_mul a a
  rw [← Nat.pow_add,show 2*nodes f+2+(2*nodes f+2)=4*nodes f+4 by omega] at b
  have h := exponential f
  have d : 10*(W f*W f) ≤ 2^(4*nodes f+15) := by
    rw [show 4*nodes f+15=4*nodes f+4+11 by omega,Nat.pow_add _ _ 11,Nat.mul_comm 10]
    exact Nat.mul_le_mul b (by decide)
  rw [profile_eq,show 4*nodes f+16=4*nodes f+15+1 by omega,Nat.pow_succ]
  dsimp only
  omega

theorem two_result [DecidableEq I] [Tableau.Enum I] (i : I)
    (e : (BinaryTree.scopes f).length ≤ 2) :
    ((profile f).1=true ↔ Tableau.Sat (embed I f)) ∧ (profile f).2 ≤ 2^(4*nodes f+16) := by
  refine ⟨?_,profile_peak f⟩
  rw [profile_eq]
  exact (Bridge.two_result i e).1

end Foundations.Lasso.Storage
