import FrontColumnStep
set_option autoImplicit false
namespace Foundations.Machine.Front
open Tableau BitSyntax Agency Link
open Retain (Port zero add)
open Fetch (act_eq save)
variable {I : Type} {m : Nat}

theorem pack_append {A : Type} (key : A → Word) (xs ys : List A) :
    Sweep.pack key (xs ++ ys) = Sweep.pack key xs ++ Sweep.pack key ys := by
  induction xs <;> simp [Sweep.pack,List.append_assoc, *]

theorem minimum (xs : Word) : 256 ≤ scale xs ∧ xs.length ≤ scale xs := by
  have h : 2^8 ≤ TotalCost.tower (6*xs.length+8) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (by omega : 8 ≤ 6*xs.length+8)
      (Bound.two_pow _))
  refine ⟨h,Nat.le_trans (Bound.two_pow _) (Nat.pow_le_pow_right (by decide) ?_)⟩
  exact Nat.le_trans (by omega : xs.length ≤ 6*xs.length+8) (Bound.two_pow _)

namespace Column

theorem ordered (d : Data I) (N : Nat) (f : Formula (Fin m)) (s a : Word)
    (hm : m ≤ N) (le : (write f s).length ≤ N) :
    Span traverse (row d m (write f s) a)
      (row d m s ((Sweep.pack Keys.key (parts f)).reverse ++ a)) ((parts f).length * fee N) := by
  have z := visit_run d s a N f hm le
  have q := token_length f s
  induction f generalizing s a with
  | atom k =>
    simp only [parts,Sweep.pack,List.append_nil,List.length_cons,List.length_nil,Nat.one_mul]
    exact z
  | neg f ih | next f ih | modal _ f ih =>
    simp only [rest] at q z
    simp only [parts,Sweep.pack,List.reverse_append,List.append_assoc,List.length_cons,
      Nat.succ_mul]
    rw [Nat.add_comm _ (fee N)]
    exact Span.trans z (ih _ _ (by omega) (visit_run _ _ _ _ _ hm (by omega)) (token_length ..))
  | both f g ih jh | untilF f g ih jh =>
    simp only [rest] at q z
    have l := Keys.key_size f (write g s)
    simp only [parts,Sweep.pack,pack_append,List.reverse_append,List.append_assoc,
      List.length_cons,List.length_append,Nat.succ_mul,Nat.add_mul]
    rw [Nat.add_comm _ (fee N)]
    exact Span.trans z (Span.trans (ih _ _ (by omega) (visit_run _ _ _ _ _ hm (by omega)) (token_length ..)) (jh _ _ (by omega) (visit_run _ _ _ _ _ hm (by omega)) (token_length ..)))

def start : Cmd (P I) := .seq (wires.link header) eraseHist

theorem started (d : Data I) (s : Word) (n : Nat) :
    Within start (state d 0 0 (unary (n+1) s) [] [] []) (row d (n+1) s [])
      (2*(unary (n+1) s).length+2*(n+1)+7) := by
  obtain ⟨k,ys,g,b,w,_,z,u⟩ := header_run (Fin 0) 0 (unary (n+1) s) []
  obtain ⟨rfl,rfl,rfl⟩ := (u (fun p zs => p=n+1 ∧ zs=s)).mpr
    ⟨n+1,s,rfl,by omega,Nat.zero_add _,rfl⟩
  have a := z.bound
  simp only [unary_length,List.length_nil] at a
  exact ((linked d [] w).seq (erased d ys g [] (n+1) 1).within).weaken (by omega)

def finish : Cmd (P I) := .seq clearClock (.seq
  (.loop (fun v => (v (reg .old)).isSome)
    (.act fun _ i => match i with | .pad (some Sweep.Reg.old) => .pop | _ => .keep))
  (.loop (fun v => (v (.pad none)).isSome)
    (.act fun v i => match i with
      | .pad none => .pop
      | .out => save (v (.pad none))
      | _ => .keep)))

theorem blank (d : Data I) (a : Word) :
    state d 0 0 [] [] [] a = Retain.bank d (add (zero (S:=Reg)) a) [] := by
  funext i;cases i with
  | pad r => cases r with
    | none => rfl
    | some j => cases j <;> rfl
  | _ => rfl

theorem finished (d : Data I) (n : Nat) (a : Word) :
    Exec finish (row d n [] a) (Retain.bank d zero a.reverse) (2*n+2*a.length+7) := by
  unfold finish
  rw [show 2*n+2*a.length+7=3+(2*n+1+(2*a.length+1)+1)+1 by omega]
  refine .seq (cleared d [] a n 1) (.seq (u:=state d 0 0 [] [] [] a) ?_ ?_)
  · induction n with
    | zero => exact .done rfl
    | succ n ih =>
      rw [show 2*(n+1)+1=1+(2*n+1)+1 by omega]
      refine .more rfl ?_ ih
      apply act_eq;intro i;cases i with
      | pad r => cases r with
        | none => rfl
        | some j => cases j <;> rfl
      | _ => rfl
  · rw [blank]
    suffices ∀ x : Word, Exec
        (.loop (fun v : View (P I) => (v (.pad none)).isSome)
          (.act fun v i => match i with
            | .pad none => .pop
            | .out => save (v (.pad none))
            | _ => .keep))
        (Retain.bank d (add (zero (S:=Reg)) a) x)
        (Retain.bank d zero (a.reverse ++ x)) (2*a.length+1) by
      simpa using this []
    induction a with
    | nil =>
      intro x
      have z : add (zero (S:=Reg)) [] = zero := by funext i; cases i <;> rfl
      rw [z]
      exact .done rfl
    | cons b a ih =>
      intro x
      rw [List.reverse_cons,List.append_assoc,List.length_cons,
        show 2*(a.length+1)+1=1+(2*a.length+1)+1 by omega]
      refine .more rfl ?_ (ih (b::x))
      apply act_eq;intro i;cases i with
      | pad r => cases r <;> rfl
      | _ => rfl

end Column

open Column
variable [DecidableEq I]

def columns (k : I) : Retain.Test I :=
  ⟨S,inferInstance,inferInstance,.seq
    (Retain.copy k (some Sweep.Reg.tmp) (some Sweep.Reg.src) (by intro e;cases e))
    (.seq start (.seq traverse Column.finish))⟩


theorem column_length (f : Formula (Fin m)) :
    (Sweep.pack Keys.key (parts f)).length ≤ (parts f).length * (2*(Keys.key f).length+1) := by
  suffices ∀ ps : List (Formula (Fin m)), (∀ j ∈ ps, j ∈ parts f) →
      (Sweep.pack Keys.key ps).length ≤ ps.length*(2*(Keys.key f).length+1) from
    this _ (fun _ h => h)
  intro ps
  induction ps with
  | nil => simp [Sweep.pack]
  | cons p ps ih =>
    intro h
    have z := ih (fun j e => h j (.tail _ e))
    have u := Keys.part_size p f (h p (.head _))
    rw [Sweep.pack,List.length_append,Fetch.width,List.length_cons,Nat.succ_mul ps.length]
    omega

theorem column_bound (N r m p L T : Nat) (h : 256 ≤ T) (a : N ≤ T) (b : r ≤ N)
    (c : m ≤ N) (e : p ≤ N) (l : L ≤ r*(2*p+1)) :
    4*N+3 + (2*N+2*m+7+(r*fee N+1+(2*m+2*L+7)+1)+1)+1 ≤ T^10 := by
  have big (k : Nat) : 256*T^k ≤ T^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ h
  have mono (i j : Nat) (ij : i ≤ j) : T^i ≤ T^j := Nat.pow_le_pow_right (by omega) ij
  have t2 : 256*T ≤ T^2 := by simpa using big 1
  have t3 : 256*T^2 ≤ T^3 := big 2
  have t4 : 256*T^3 ≤ T^4 := big 3
  have t5 : 256*T^4 ≤ T^5 := big 4
  have t6 : 256*T^5 ≤ T^6 := big 5
  have e1 : L ≤ T^3 := by
    refine Nat.le_trans l ?_
    rw [show 3=2+1 by decide,Nat.pow_succ,Nat.mul_comm (T^2)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have e2 : N*(34*N+61) ≤ T^3 := by
    rw [show 3=2+1 by decide,Nat.pow_succ,Nat.mul_comm (T^2)]
    exact Nat.mul_le_mul a (by omega)
  have e3 : fee N ≤ T^4 := by unfold fee;omega
  have e4 : r*fee N ≤ T^5 := by
    rw [show 5=4+1 by decide,Nat.pow_succ,Nat.mul_comm (T^4)]
    exact Nat.mul_le_mul (by omega) e3
  exact Nat.le_trans (by omega) (mono 6 10 (by decide))

theorem columns_run (d : Data I) (k : I) (f : Formula (Fin (m+1))) (h : d k = packet f) :
    Writes (columns k) d (Sweep.pack Keys.key (parts f)) (Keys.limit f ^ 10) := by
  let N := (packet f).length
  have hn : N = (m+1)+1+(write f []).length := unary_length _ _
  have hp : (parts f).length ≤ N := by
    have z := (bytes f [] (Nat.le_refl _)).1;omega
  have a : Exec (Retain.copy k (some (Sweep.Reg.tmp : Reg)) (some Sweep.Reg.src)
      (by intro e;cases e)) (Retain.bank d zero []) (state d 0 0 (packet f) [] [] [])
      (4*N+3) := by
    rw [show N=(d k).length by rw [h]]
    apply Retain.copy_run
    · rfl
    · rw [h];exact (List.append_nil _).symm
    · intro j ne
      cases j with
      | none => rfl
      | some r => cases r <;> first | rfl | contradiction
  have b := started d (write f []) m
  have c := ordered d N f [] [] (by omega) (by omega)
  rw [List.append_nil] at c
  have z := c _ 1 ⟨1,.done rfl,Nat.le_refl _⟩
  have u := finished d (m+1) (Sweep.pack Keys.key (parts f)).reverse
  rw [List.reverse_reverse,List.length_reverse] at u
  have w := a.within.seq (b.seq (z.seq u.within))
  have j := minimum (packet f)
  exact w.weaken (column_bound N _ (m+1) _ _ _ j.1 j.2 hp (by omega)
    (by unfold Keys.key;omega) (column_length f))

end Foundations.Machine.Front

