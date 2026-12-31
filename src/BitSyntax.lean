import TotalCost
import Definitions
import Integration
set_option autoImplicit false
namespace Foundations.BitSyntax
open Agency Tableau Definitions TotalCost
variable {m : Nat}
abbrev Bits := List Bool

def agentsList : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => Fin.last n :: (agentsList n).map Fin.castSucc

theorem cover (i : Fin m) : i ∈ agentsList m := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases e : i.val = n
    · have h : i = Fin.last n := Fin.ext e
      rw [h,agentsList];exact List.Mem.head _
    · have l := i.isLt
      let j : Fin n := ⟨i.val,by omega⟩
      rw [agentsList]
      exact List.Mem.tail _ (List.mem_map.mpr ⟨j,ih j,Fin.ext rfl⟩)

instance indices : Enum (Fin m) := ⟨agentsList m,cover⟩

theorem count : Bound.size (Fin m) = m := by
  change (agentsList m).length = m
  induction m <;> simp [agentsList, *]

def unary : Nat → Bits → Bits
  | 0,xs => false::xs
  | n+1,xs => true::unary n xs

theorem unary_eq (n k : Nat) (xs ys : Bits) :
    unary n xs = unary k ys ↔ n=k ∧ xs=ys := by
  induction n generalizing k with
  | zero => cases k <;> simp [unary]
  | succ n ih => cases k <;> simp [unary,ih]

theorem unary_length (n : Nat) (xs : Bits) :
    (unary n xs).length = n+1+xs.length := by
  induction n <;> simp [unary, *] <;> omega

def put (n : Nat) (xs : Bits) : Bits :=
  if h : n = 0 then false::xs else
    true :: decide (n % 2 = 1) :: put (n/2) xs
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem put_eq (n k : Nat) (xs ys : Bits) :
    put n xs = put k ys ↔ n=k ∧ xs=ys := by
  refine ⟨?_,fun ⟨a,b⟩ => by rw [a,b]⟩
  induction n using Nat.strongInductionOn generalizing k with
  | ind n ih =>
    conv => lhs;lhs;rw [put]
    conv => lhs;rhs;rw [put]
    split <;> split <;> simp [decide_eq_decide]
    · intro e; exact ⟨by omega,e⟩
    · intro a b
      obtain ⟨z,t⟩ := ih _ (Nat.div_lt_self (by omega) (by decide : 1<2)) _ b
      exact ⟨by omega,t⟩

theorem put_length (n : Nat) (xs : Bits) :
    1+xs.length ≤ (put n xs).length ∧ (put n xs).length ≤ 2*n+1+xs.length := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    rw [put]
    split
    · simp;omega
    · have z := ih _ (Nat.div_lt_self (by omega) (by decide : 1 < 2))
      simp only [List.length_cons]
      omega

theorem put_log (k n : Nat) (lt : n < 2^k) (xs : Bits) :
    (put n xs).length ≤ 2*k+1+xs.length := by
  induction k generalizing n with
  | zero =>
    simp at lt
    have hn : n=0 := by omega
    subst n;rw [put];simp;omega
  | succ k ih =>
    rw [put]
    split
    · simp;omega
    · rw [Nat.pow_succ] at lt
      have z := ih (n/2) (by omega)
      simp only [List.length_cons]
      omega

def mode : Mode (Fin m) → Nat
  | .box => 0
  | .grand => 1
  | .stit i => 2*i.val+2
  | .ought i => 2*i.val+3

theorem mode_eq (a b : Mode (Fin m)) : mode a = mode b ↔ a=b := by
  refine ⟨?_,fun h => h ▸ rfl⟩
  cases a <;> cases b <;> simp only [mode] <;> intro e <;> try rfl
  all_goals first | exact e | omega | (congr 1 <;> apply Fin.ext <;> omega)

theorem mode_bound (a : Mode (Fin m)) : mode a ≤ 2*m+1 := by
  cases a <;> simp only [mode] <;> omega

def write : Formula (Fin m) → Bits → Bits
  | .atom p,xs => unary 0 (put p xs)
  | .neg f,xs => unary 1 (write f xs)
  | .both f g,xs => unary 2 (write f (write g xs))
  | .modal a f,xs => unary 3 (put (mode a) (write f xs))
  | .next f,xs => unary 4 (write f xs)
  | .untilF f g,xs => unary 5 (write f (write g xs))

theorem unique (f g : Formula (Fin m)) (xs ys : Bits) :
    write f xs = write g ys ↔ f=g ∧ xs=ys := by
  induction f generalizing g xs ys <;> cases g <;>
    simp [write,unary_eq,put_eq,mode_eq, *,and_assoc]

theorem bytes (f : Formula (Fin m)) (xs : Bits) {b : Nat} (e : limit f ≤ b) :
    (parts f).length + xs.length ≤ (write f xs).length ∧
    (write f xs).length ≤ (parts f).length * (2*b + 4*m + 7) + xs.length := by
  induction f generalizing xs with
  | atom p =>
    have z := put_length p xs
    simp only [limit] at e
    simp [parts,write,unary_length];omega
  | modal a f ih =>
    have z := put_length (mode a) (write f xs)
    have h := mode_bound a
    have t := ih xs e
    simp only [parts,write,unary_length,List.length_cons]; rw [Nat.succ_mul];omega
  | neg f ih | next f ih =>
    have t := ih xs e
    simp only [parts,write,unary_length,List.length_cons]; rw [Nat.succ_mul];omega
  | both f g ih jh | untilF f g ih jh =>
    have h := Nat.max_le.mp (show max (limit f) (limit g) ≤ b from e)
    have t := ih (write g xs) h.1
    have u := jh xs h.2
    simp only [parts,write,unary_length,List.length_cons,List.length_append]
    rw [Nat.succ_mul,Nat.add_mul];omega

def packet (f : Formula (Fin m)) := unary m (write f [])

theorem injective (f g : Formula (Fin m)) : packet f = packet g ↔ f=g := by
  simp [packet,unary_eq,unique]

theorem header {k : Nat} (f : Formula (Fin m)) (g : Formula (Fin k))
    (e : packet f = packet g) : m=k := ((unary_eq ..).mp e).1

theorem encoded (i : Fin m) (f : Formula (Fin m)) :
    ((program (holders i) f).1=true ↔ Sat f) ∧
    (program (holders i) f).2 ≤ tower (6*(packet f).length+7) := by
  apply input
  rw [count,packet,unary_length]
  have z := (bytes f [] (Nat.le_refl _)).1
  omega

open TraceGame Blocks Encoding Recall Recall.BForm
variable {k : Nat}

def extent (a : BForm) := limit (embed (Fin 1) a)

theorem adv_bound (j : Nat) (a : BForm) : extent (adv j a) = extent a := by
  induction j <;> simp [adv,extent,embed,limit] at * <;> assumption

theorem all_bound (n b : Nat) (hb : 1 ≤ b) (g : Fin n → BForm)
    (h : ∀ j, extent (g j) ≤ b) : extent (allFin n g) ≤ b := by
  induction n with
  | zero => simpa [allFin,extent,truth,implies,embed,limit] using hb
  | succ n ih =>
    exact Nat.max_le.mpr ⟨h (Fin.last n),ih (fun j => g (Fin.castSucc j)) (fun j => h _)⟩

theorem adv_limit (j : Nat) (a : BForm) :
    limit (embed (Fin 1) (adv j a)) = limit (embed (Fin 1) a) := adv_bound j a

theorem code_bound (f : Finite k m) : extent (code f) ≤ m+2 := by
  induction f <;>
    simp only [extent,Blocks.code,goal,Blocks.guard,implies,stop,embed,limit,adv_limit] at * <;> omega

theorem names (f : Finite k m) : limit (embed (Fin 1) (encode f)) ≤ m+2 := by
  have c := all_bound k (m+2) (by omega) (fun j => neg (adv (j.val+1) (atom 1)))
    (by intro j; simp only [extent,embed,limit,adv_limit];omega)
  have d := all_bound m (m+2) (by omega) (fun j => binary (atom (j.val+2)))
    (by intro j; simp only [extent,binary,implies,embed,limit];omega)
  have z := code_bound f
  unfold extent at c d z
  simp only [binary,implies] at d
  simp only [encode,clockRule,always,sometimes,body,truth,stop,implies,binary,Blocks.either,
    embed,limit,adv_limit]
  omega

theorem reduction (f : Finite k m) :
    let a := embed (Fin 1) (encode f)
    (Realizable f ↔ ¬Sat a) ∧ depth (encode f) = 2 ∧
    (packet a).length ≤ 2 + (size f*(k+25)+k*(k+3)+m*20+4*k+120)*(2*(m+2)+4*1+7) := by
  refine ⟨?_,depth_two f,?_⟩
  · rw [← Integration.negative (0 : Fin 1),← Tableau.decideDTDS_iff (0 : Fin 1)]
    cases Tableau.decideDTDS (0 : Fin 1) (embed (Fin 1) (encode f)) <;> decide
  · have z := (bytes _ [] (names f)).2
    rw [Integration.embed_size,List.length_nil] at z
    have q := Nat.mul_le_mul_right (2*(m+2)+4*1+7) (quadratic f)
    rw [packet,unary_length]
    omega
end Foundations.BitSyntax
