import FrontFlat
import FrontColumns
set_option autoImplicit false

namespace Foundations.Machine.Front.Masks
open Tableau Sweep
open Fetch (act_eq save)
open Retain (zero)
variable {I A : Type}

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

def packed (n : Nat) := pack id (words n)

theorem count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ];omega

theorem width (n : Nat) (x : Word) (h : x ∈ words n) : x.length = n := by
  induction n generalizing x with
  | zero => simp [words] at h;rw [h];rfl
  | succ n ih =>
    rw [words] at h
    rcases Cmd.split_mem h with e|e
    all_goals
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp e
      rw [List.length_cons,ih y m]

theorem length (n : Nat) : (packed n).length ≤ 2^n * (2*n+1) := by
  have z : ∀ xs : List Word, (∀ x ∈ xs, x.length = n) →
      (pack id xs).length = xs.length * (2*n+1) := by
    intro xs
    induction xs with
    | nil => simp [pack]
    | cons x xs ih =>
      intro a
      rw [pack,List.length_append,Fetch.width,List.length_cons,
        Nat.succ_mul xs.length,ih (fun _ h => a _ (.tail _ h)),id_eq,a x (.head _),Nat.add_comm]
  rw [packed,z _ (width n),count];exact Nat.le_refl _

def prepend (b : Bool) : Cmd (Reg I) := .act fun _ i => match i with
  | .ans => .push true
  | .query => .push b
  | _ => .keep

def pass (b : Bool) : Cmd (Reg I) := .loop source
  (.seq next (.seq (prepend b) (.seq send endKey)))

def clearHist : Cmd (Reg I) := .loop (fun v => (v .hist).isSome)
  (.act fun _ i => match i with | .hist => .pop | _ => .keep)

def reverseTo (out : Bool) : Cmd (Reg I) := .loop (fun v => (v .dst).isSome)
  (.act fun v i => match i with
    | .dst => .pop
    | .src => if out then .keep else save (v .dst)
    | .ans => if out then save (v .dst) else .keep
    | _ => .keep)

def expand : Cmd (Reg I) :=
  .seq (pass false) (.seq (restore false) (.seq (pass true) (.seq clearHist (reverseTo false))))

def generate : Cmd (Reg I) := .loop (fun v => (v .clock).isSome) (.seq tick expand)

def start : Cmd (Reg I) := .seq countAll (.seq clearHist
  (.act fun _ i => match i with | .src => .push false | _ => .keep))

def endPass : Cmd (Reg I) := .seq
  (.loop source (.act fun v i => match i with
    | .src => .pop
    | .dst => save (v .src)
    | _ => .keep))
  (reverseTo true)

def program : Cmd (Reg I) := .seq start (.seq generate endPass)

variable (u : Data I) (c s h t k : Word)

theorem prepended (b : Bool) :
    Exec (prepend b) (mem u c [] s h [] t k []) (mem u c [] s h [] t (b::k) [true]) 1 := by
  apply act_eq; intro i; cases i <;> rfl

theorem passed (b : Bool) (xs : List Word) :
    Within (pass b) (mem u c [] (pack id xs) h [] t [] [])
      (mem u c [] [] ((pack id xs).reverse ++ h) []
        ((pack id (xs.map (List.cons b))).reverse ++ t) [] []) (16*(pack id xs).length+1) := by
  induction xs generalizing h t with
  | nil => exact ⟨1,.done rfl,Nat.le_add_left _ _⟩
  | cons x xs ih =>
    let g := (Fetch.field x).reverse ++ h
    let v := (Fetch.field (b::x)).reverse ++ t
    obtain ⟨n,w,l⟩ := ih g v
    have r := sent_key u c [] (pack id xs) g t (b::x) true
    simp only [if_true,List.length_cons] at r
    rw [List.map_cons,pack,pack,List.reverse_append,List.reverse_append,List.append_assoc,
      List.append_assoc,List.length_append,Fetch.width,id_eq]
    exact ⟨_,.more (Fetch.nonempty _ _) (.seq (next_key ..) (.seq (prepended ..) r)) w,
      by omega⟩

theorem cleared :
    Exec clearHist (mem u c [] [] h [] t [] []) (mem u c [] [] [] [] t [] []) (2*h.length+1) := by
  induction h with
  | nil => exact .done rfl
  | cons x h ih =>
    rw [List.length_cons,show 2*(h.length+1)+1=1+(2*h.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq;intro i;cases i <;> rfl

theorem reversed (b : Bool) (a : Word) :
    Exec (reverseTo b) (mem u c [] s [] [] t [] a)
      (mem u c [] (if b then s else t.reverse ++ s) [] [] [] [] (if b then t.reverse ++ a else a))
      (2*t.length+1) := by
  induction t generalizing s a with
  | nil => cases b <;> exact .done rfl
  | cons x t ih =>
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.length_cons,
      show 2*(t.length+1)+1=1+(2*t.length+1)+1 by omega]
    cases b with
    | false =>
      refine .more rfl ?_ (ih (x::s) a)
      apply act_eq;intro i;cases i <;> rfl
    | true =>
      refine .more rfl ?_ (ih s (x::a))
      apply act_eq;intro i;cases i <;> rfl

theorem expanded (n : Nat) :
    Within expand (mem u c [] (packed n) [] [] [] [] [])
      (mem u c [] (packed (n+1)) [] [] [] [] [])
      (36*(packed n).length+2*(packed (n+1)).length+9) := by
  let t := (pack id ((words n).map (List.cons false))).reverse
  have a := passed u c [] [] false (words n)
  have b := restored u c [] [] (packed n).reverse t false
  have z := passed u c [] t true (words n)
  have e := cleared u c (packed n).reverse (packed (n+1)).reverse
  have f := reversed u c [] (packed (n+1)).reverse false []
  have key : (pack id ((words n).map (List.cons true))).reverse ++ t =
      (packed (n+1)).reverse := by
    rw [packed,words,pack_append,List.reverse_append]
  rw [key] at z
  simp only [List.append_nil,if_true,Bool.false_eq_true,if_false,List.reverse_reverse,
    List.length_reverse] at a b z e f
  exact (a.seq (b.within.seq (z.seq (e.within.seq f.within)))).weaken
    (by unfold packed;omega)

theorem generated (n j N : Nat) (a : j+n ≤ N) :
    Within generate (mem u (marks n) [] (packed j) [] [] [] [] [])
      (mem u [] [] (packed (j+n)) [] [] [] [] [])
      (n*(38*(2^N*(2*N+1))+12)+1) := by
  induction n generalizing j with
  | zero => exact ⟨1,.done rfl,by simp⟩
  | succ n ih =>
    have z (k : Nat) (h : k ≤ N) : (packed k).length ≤ 2^N*(2*N+1) :=
      Nat.le_trans (length k) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (by omega))
    obtain ⟨_,w,l⟩ := ih (j+1) (by omega)
    obtain ⟨_,v,e⟩ := expanded u (marks n) j
    have r : Exec tick (mem u (marks (n+1)) [] (packed j) [] [] [] [] [])
        (mem u (marks n) [] (packed j) [] [] [] [] []) 1 := by
      apply act_eq;intro i;cases i <;> rfl
    rw [show j+(n+1)=j+1+n by omega,Nat.succ_mul n]
    have y := z j (by omega)
    have f := z (j+1) (by omega)
    exact ⟨_,.more rfl (.seq r v) w,by omega⟩


theorem ending (w : Word) :
    Exec endPass (mem u [] [] w [] [] [] [] []) (mem u [] [] [] [] [] [] [] w)
      (4*w.length+3) := by
  have v := reversed u [] [] w.reverse true []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,if_true] at v
  rw [show 4*w.length+3=2*w.length+1+(2*w.length+1)+1 by omega]
  refine .seq ?_ v
  suffices ∀ t : Word, Exec
      (.loop source (.act fun v i => match i with
        | .src => .pop
        | .dst => save (v .src)
        | _ => .keep))
      (mem u [] [] w [] [] t [] []) (mem u [] [] [] [] [] (w.reverse ++ t) [] [])
      (2*w.length+1) by simpa using this []
  clear v
  induction w with
  | nil => intro t;exact .done rfl
  | cons x w ih =>
    intro t
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*(w.length+1)+1=1+(2*w.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::t))
    apply act_eq;intro i;cases i <;> rfl

def cost (L n : Nat) := 6*L + n*(38*(2^n*(2*n+1))+12) + 4*(packed n).length + 11

theorem prog_run (key : A → Word) (xs : List A) :
    Within program (mem u [] [] (pack key xs) [] [] [] [] [])
      (mem u [] [] [] [] [] [] [] (packed xs.length)) (cost (pack key xs).length xs.length) := by
  have a := counted u [] key xs 0
  rw [Nat.zero_add,List.append_nil] at a
  have b := cleared u (marks xs.length) (pack key xs).reverse []
  rw [List.length_reverse] at b
  have s : Within start (mem u [] [] (pack key xs) [] [] [] [] [])
      (mem u (marks xs.length) [] (packed 0) [] [] [] [] []) (6*(pack key xs).length+5) := by
    obtain ⟨_,z,h⟩ := a
    refine ⟨_,.seq z (.seq b (m:=1) ?_),by omega⟩
    apply act_eq;intro i;cases i <;> rfl
  have z := generated u xs.length 0 xs.length (by omega)
  rw [Nat.zero_add] at z
  exact (s.seq (z.seq (ending u (packed xs.length)).within)).weaken (by unfold cost;omega)

variable [DecidableEq I]

def raw (k : I) : Retain.Test I :=
  ⟨Reg (Fin 0),inferInstance,inferInstance,
    .seq (Retain.copy k .tmp .src (by intro e;cases e))
      (Retain.frame.link program)⟩

theorem raw_run (d : Data I) (k : I) (key : A → Word) (xs : List A)
    (a : d k = pack key xs) :
    Writes (raw k) d (packed xs.length) (cost (d k).length xs.length + 4*(d k).length+4) := by
  have x : Exec (Retain.copy k (Reg.tmp (I:=Fin 0)) .src (by intro e;cases e))
      (Retain.bank d zero []) (Retain.bank d (Retain.scratch [] (d k)) []) (4*(d k).length+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  have b : Within program (Retain.state (S:=Fin 0) d [] (pack key xs) [])
      (Retain.state d [] [] (packed xs.length)) (cost (pack key xs).length xs.length) :=
    prog_run _ key xs
  have c := Retain.frame.bounded zero b
  rw [Retain.frame_eq,Retain.frame_eq,← a] at c
  have z : Retain.scratch (S:=Fin 0) [] [] = zero := by funext j;cases j <;> rfl
  rw [z] at c
  exact (x.within.seq c).weaken (by omega)

theorem cost_bound (L n T : Nat) (h : 256 ≤ T) (a : L ≤ T) (b : 2^n ≤ T) :
    cost L n + 4*L+4 ≤ T^6 := by
  have z := Bound.two_pow n
  have big (k : Nat) : 256*T^k ≤ T^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ h
  have t2 : 256*T ≤ T^2 := by simpa using big 1
  have t3 : 256*T^2 ≤ T^3 := big 2
  have t4 : 256*T^3 ≤ T^4 := big 3
  have t5 : 256*T^4 ≤ T^5 := big 4
  have t6 : 256*T^5 ≤ T^6 := big 5
  have e : 2^n*(2*n+1) ≤ T^3 := by
    rw [show 3=2+1 by decide,Nat.pow_succ,Nat.mul_comm (T^2)]
    exact Nat.mul_le_mul b (by omega)
  have f : n*(38*(2^n*(2*n+1))+12) ≤ T^5 := by
    rw [show 5=4+1 by decide,Nat.pow_succ,Nat.mul_comm (T^4)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have g := length n
  unfold cost
  omega

end Foundations.Machine.Front.Masks

