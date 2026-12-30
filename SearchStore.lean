import SearchStack
import SearchBits
set_option autoImplicit false
namespace Foundations.Breakpoint.Stack
open Bits
variable {w : Nat}

def count (n : Fin (2^w+1)) : Fin (2^(w+1)) :=
  ⟨n.val,by rw [Nat.pow_succ];have := room w;omega⟩

theorem count_inj (m n : Fin (2^w+1)) : count m=count n ↔ m=n :=
  ⟨fun h => Fin.ext (show (count m).val = (count n).val from congrArg Fin.val h),congrArg _⟩

def save : List (Wait w) → List Bool
  | [] => []
  | r::rs => r.right :: (digits r.depth ++ (encode r.x ++
      (encode r.y ++ (encode r.z ++ save rs))))

def code : State w → List Bool
  | (.ret b,l) => false::b::save l
  | (.call d x y,l) => true::false::(digits d ++ (encode x ++ (encode y ++ save l)))
  | (.loop d x y n,l) => true::true::(digits d ++ (encode x ++
      (encode y ++ (encode (count n) ++ save l))))

theorem digit_eq (x y : Fin (w+1)) (a b : List Bool) :
    digits x ++ a = digits y ++ b ↔ x=y ∧ a=b := by
  rw [Bits.split ((digits_length x).trans (digits_length y).symm),digits_inj]

theorem vertex_eq (x y : Vertex w) (a b : List Bool) :
    encode x ++ a = encode y ++ b ↔ x=y ∧ a=b := by
  rw [Bits.split ((Bits.length x).trans (Bits.length y).symm),inj]

theorem save_inj (l r : List (Wait w)) : save l=save r ↔ l=r := by
  refine ⟨?_,congrArg _⟩
  induction l generalizing r with
  | nil => cases r <;> simp [save]
  | cons a l ih =>
    cases r with
    | nil => simp [save]
    | cons b r =>
      cases a;cases b
      simp only [save,List.cons.injEq,digit_eq,vertex_eq,Wait.mk.injEq]
      rintro ⟨rfl,rfl,rfl,rfl,rfl,h⟩
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ih r h⟩

theorem code_inj (s t : State w) : code s=code t ↔ s=t := by
  rcases s with ⟨q,l⟩
  rcases t with ⟨p,r⟩
  cases q <;> cases p <;>
    simp [code,digit_eq,vertex_eq,count_inj,save_inj,and_assoc]

theorem save_length (l : List (Wait w)) : (save l).length=l.length*(4*w+2) := by
  induction l with
  | nil => simp [save]
  | cons a l ih =>
    simp only [save,List.length_cons,List.length_append,digits_length,Bits.length,ih,Nat.succ_mul]
    omega

theorem fits (s : State w) (h : s.2.length ≤ w) :
    (code s).length ≤ (w+1)*frame w := by
  rcases s with ⟨q,l⟩
  have u : l.length*(4*w+2) ≤ w*frame w :=
    Nat.mul_le_mul h (by unfold frame;omega)
  rw [Nat.succ_mul]
  cases q <;> simp only [code,List.length_cons,List.length_append,Bits.length,digits_length,
    save_length] <;> unfold frame at * <;> omega

end Foundations.Breakpoint.Stack
