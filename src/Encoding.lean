import Blocks
import Tableau
set_option autoImplicit false
namespace Foundations.Encoding
open Foundations.TraceGame Foundations.Blocks Foundations.Recall
open BForm
variable {k m : Nat} {I H : Type}

def embed (I : Type) : BForm → Agency.Formula I
 | .atom j => .atom j
 | .neg a => .neg (embed I a)
 | .conj a b => .both (embed I a) (embed I b)
 | .next a => .next (embed I a)
 | .box a => .modal .box (embed I a)
 | .untilF a b => .untilF (embed I a) (embed I b)

theorem embed_iff (M : Tableau.Model I H) (a : BForm) (h : H) (t : Nat) :
    M.Holds (embed I a) h t ↔ dst M.slice M.atom a t h := by
  induction a generalizing t h <;>
    simp_all only [embed,Tableau.Model.Holds,dst,Tableau.Model.Rel,Agency.Until]

theorem sat_tree [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    Tableau.Sat (embed I (encode f)) ↔ HasTree f := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,h,r⟩
    exact ⟨S,M.slice,M.atom,h,(encode_iff f (forget i M.frame)).mp ((embed_iff ..).mp r)⟩
  · rintro ⟨S,r,v,h,T⟩
    let M : Tableau.Model I S := ⟨r,extend I T.mem,v⟩
    exact ⟨S,M,h,(embed_iff ..).mpr ((encode_iff f T.mem).mpr T)⟩

def depth : BForm → Nat
  | .atom _ => 0
  | .box a => depth a+1
  | .next a | .neg a => depth a
  | .conj a b | .untilF a b => max (depth a) (depth b)

def nodes : BForm → Nat
  | .atom _ => 1
  | .box a | .next a | .neg a => nodes a+1
  | .conj a b | .untilF a b => nodes a+nodes b+1

def size : Finite k m → Nat
  | .play _ | .reply _ => 1
  | .neg a | .next a => size a+1
  | .conj a b | .untilF a b => size a+size b+1

theorem adv_depth (u : Nat) (a : BForm) : depth (adv u a) = depth a := by
  induction u <;> simp [adv,depth, *]

theorem adv_size (u : Nat) (a : BForm) : nodes (adv u a) = nodes a+u := by
  induction u <;> simp [adv,nodes, *,Nat.add_assoc]

theorem all_depth (n b : Nat) (f : Fin n → BForm)
    (h : ∀ j, depth (f j) ≤ b) : depth (allFin n f) ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [allFin,depth]
    have a := h (Fin.last n)
    have b := ih (fun j => f (Fin.castSucc j)) (fun j => h _)
    omega

theorem all_size (n b : Nat) (f : Fin n → BForm)
    (h : ∀ j, nodes (f j) ≤ b) : nodes (allFin n f) ≤ n*(b+1)+5 := by
  induction n with
  | zero => simp [allFin,truth,implies,nodes]
  | succ n ih =>
    have l := h (Fin.last n)
    have w := ih (fun j => f (Fin.castSucc j)) (fun j => h _)
    simp only [allFin,nodes,Nat.succ_mul]
    omega

theorem code_depth (f : Finite k m) : depth (code f)=0 := by
  induction f <;> simp [code,goal,Blocks.guard,implies,stop,depth,adv_depth, *]

theorem code_size (f : Finite k m) : nodes (code f) ≤ size f*(k+25) := by
  induction f <;>
    simp only [code,goal,Blocks.guard,implies,stop,nodes,adv_size,size,Nat.add_mul,Nat.one_mul] <;> omega

theorem depth_two (f : Finite k m) : depth (encode f) = 2 := by
  have c := all_depth k 0 (fun j => neg (adv (j.val+1) (atom 1))) (by simp [depth,adv_depth])
  have d := all_depth m 1 (fun j => binary (atom (j.val+2))) (by simp [binary,implies,depth])
  simp only [binary,implies] at d
  simp only [encode,clockRule,always,sometimes,body,truth,stop,implies,binary,either,
    depth,code_depth,adv_depth]
  omega

theorem quadratic (f : Finite k m) :
    nodes (encode f) ≤ size f*(k+25) + k*(k+3) + m*20 + 4*k + 120 := by
  have c := all_size k (k+2) (fun j => neg (adv (j.val+1) (atom 1)))
    (by intro j; simp only [nodes,adv_size];omega)
  have d := all_size m 19 (fun j => binary (atom (j.val+2)))
    (by intro j; simp only [binary,implies,nodes];decide)
  rw [show k+2+1=k+3 from rfl] at c
  have e := code_size f
  simp only [binary,implies] at d
  simp only [encode,clockRule,always,sometimes,body,truth,stop,implies,binary,either,
    nodes,adv_size]
  omega

end Foundations.Encoding
