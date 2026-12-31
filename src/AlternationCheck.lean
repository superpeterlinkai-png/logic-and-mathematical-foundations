import AlternationCounter
import BitSyntax
set_option autoImplicit false
namespace Foundations.Alternation
open TurnOrder.Challenge Tableau
variable {A S : Type} {m : Nat}

/-- A looping leaf cannot justify its own acceptance. -/
theorem sink_iff (M : Alternating S) (s : S) (loop : ∀ b, M.next s b = s) :
    M.Accept s ↔ M.final s := by
  refine ⟨?_,.done⟩
  intro h
  induction h with
  | done f => exact f
  | someBranch _ b _ ih => exact (ih (fun c => by rw [loop,loop]))
      |> (fun a => by rw [loop] at a;exact a)
  | bothBranches _ _ ih =>
    have a := ih false (fun c => by rw [loop,loop])
    rwa [loop] at a

theorem one_of_two (M : Alternating S) (s : S) (f : ¬M.final s)
    (u : M.universal s = false) : M.Accept s ↔ M.Accept (M.next s false) ∨ M.Accept (M.next s true) := by
  constructor
  · intro h
    cases h with
    | done z => exact False.elim (f z)
    | someBranch _ b g => cases b; exact .inl g; exact .inr g
    | bothBranches e _ => simp [u] at e
  · rintro (h|h)
    · exact .someBranch u false h
    · exact .someBranch u true h

theorem both_of_two (M : Alternating S) (s : S) (f : ¬M.final s)
    (u : M.universal s = true) : M.Accept s ↔ M.Accept (M.next s false) ∧ M.Accept (M.next s true) := by
  constructor
  · intro h
    cases h with
    | done z => exact False.elim (f z)
    | someBranch e _ _ => simp [u] at e
    | bothBranches _ g => exact ⟨g false,g true⟩
  · exact fun ⟨l,r⟩ => .bothBranches u (fun b => by cases b;exact l;exact r)

/-- The cursor counts down a fixed finite list of triples. Its size depends
    on the simulated machine alone. "none" requests an output letter. -/
inductive Phase (A : Type) (m : Nat) where
  | probe (want : Option A) (cursor : Fin (m+1))
  | test (a : A)
  | triple (l c r : A)
  | pair (c r : A)
  | leaf (a : A)
  | dead
  deriving DecidableEq

theorem member_cat (a : A) (x y : List A) : a ∈ x ++ y ↔ a ∈ x ∨ a ∈ y := by
  induction x <;> simp [*,or_assoc]

instance phaseEnum [Enum A] : Enum (Phase A m) where
  vals := [Phase.dead] ++
    (Enum.vals (A:=Option A × Fin (m+1))).map (fun (a,k) => .probe a k) ++
    (Enum.vals (A:=A)).map Phase.test ++
    (Enum.vals (A:=A × A × A)).map (fun (a,b,c) => .triple a b c) ++
    (Enum.vals (A:=A × A)).map (fun (b,c) => .pair b c) ++
    (Enum.vals (A:=A)).map Phase.leaf
  all q := by
    simp only [member_cat,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
    cases q with
    | dead => exact .inl (.inl (.inl (.inl (.inl rfl))))
    | probe a k => exact .inl (.inl (.inl (.inl (.inr ⟨(a,k),Enum.all _,rfl⟩))))
    | test a => exact .inl (.inl (.inl (.inr ⟨a,Enum.all _,rfl⟩)))
    | triple a b c => exact .inl (.inl (.inr ⟨(a,b,c),Enum.all _,rfl⟩))
    | pair b c => exact .inl (.inr ⟨(b,c),Enum.all _,rfl⟩)
    | leaf a => exact .inr ⟨a,Enum.all _,rfl⟩

structure Check (A : Type) where
  blank : A
  rule : Rule A
  target : A → Bool
  choices : List (A × A × A)
  complete : ∀ w, w ∈ choices

namespace Check

variable (D : Check A) [DecidableEq A]

abbrev State := Phase A D.choices.length

def startProbe (want : Option A) : D.State := .probe want (Fin.last D.choices.length)

def acceptGuess (want : Option A) (edge : Bool) (w : A × A × A) : D.State :=
  match want with
  | none => if D.target w.1 then .test w.1 else .dead
  | some a => if D.rule edge w.1 w.2.1 w.2.2 = a then .triple w.1 w.2.1 w.2.2 else .dead

def probeStep (want : Option A) (edge b : Bool) (k : Fin (D.choices.length+1)) : D.State :=
  match k with
  | ⟨0,_⟩ => .dead
  | ⟨i+1,h⟩ =>
    if b then D.acceptGuess want edge (D.choices.get ⟨i,Nat.lt_of_succ_lt_succ h⟩)
    else .probe want ⟨i,Nat.lt_of_succ_lt h⟩

def control : Control D.State A where
  start := D.startProbe none
  blank := D.blank
  final q a := match q with
    | .leaf z => decide (z=a)
    | _ => false
  universal q := match q with
    | .triple .. | .pair .. => true
    | _ => false
  command q tz pz b := match q with
    | .probe w i => {state := D.probeStep w pz b i}
    | .test a =>
      if tz then
        if pz then {state := .leaf a}
        else {state := .test a,pos := .left,scroll := true}
      else {state := D.startProbe (some a)}
    | .triple l c r =>
      if b then {state := .pair c r}
      else {state := .test l,clock := .left,pos := .left}
    | .pair c r =>
      if b then {state := .test r,clock := .left,pos := if tz then .stay else .right}
      else {state := .test c,clock := .left}
    | .dead => {state := .dead}
    | .leaf a => {state := .leaf a}

theorem nonexpanding : D.control.Nonexpanding := by
  rintro ⟨q,t,j,o⟩ b
  cases q <;> simp only [Control.abstractStep,control,applyCmd,decide_eq_true_eq]
  all_goals repeat' split
  all_goals simp only [shift] <;> omega

variable (x : List A) (limit : Nat)

abbrev game := D.control.abstractGame x limit

def accepts (q : D.State) (t j o : Nat) : Prop :=
  (D.game x limit).Accept ⟨q,t,j,o⟩

theorem dead (t j o : Nat) : ¬ D.accepts x limit .dead t j o := by
  rw [accepts,sink_iff _ _ (fun _ => rfl)]
  exact Bool.false_ne_true

theorem leaf (a : A) (t j o : Nat) :
    D.accepts x limit (.leaf a) t j o ↔ a=read x D.blank o := by
  rw [accepts,sink_iff _ _ (fun _ => rfl)]
  exact decide_eq_true_eq (p:=a=read x D.blank o) ▸ Iff.rfl

theorem probe (w : Option A) (t j o : Nat) (i : Nat) (h : i < D.choices.length+1) :
    D.accepts x limit (.probe w ⟨i,h⟩) t j o ↔
      ∃ k : Fin D.choices.length, k.val < i ∧
        D.accepts x limit (D.acceptGuess w (decide (j=0)) (D.choices.get k)) t j o := by
  induction i with
  | zero =>
    rw [accepts,one_of_two (D.game x limit) ⟨.probe w ⟨_,h⟩,t,j,o⟩ Bool.false_ne_true rfl]
    change D.accepts x limit .dead t j o ∨ D.accepts x limit .dead t j o ↔ _
    simp [dead,Nat.not_lt_zero]
  | succ i ih =>
    rw [accepts,one_of_two (D.game x limit) ⟨.probe w ⟨_,h⟩,t,j,o⟩ Bool.false_ne_true rfl]
    change D.accepts x limit (.probe w ⟨i,by omega⟩) t j o ∨
      D.accepts x limit (D.acceptGuess w (decide (j=0)) (D.choices.get ⟨i,by omega⟩)) t j o ↔ _
    rw [ih]
    constructor
    · rintro (⟨k,l,g⟩|g)
      · exact ⟨k,by omega,g⟩
      · exact ⟨⟨i,by omega⟩,Nat.lt_succ_self i,g⟩
    · rintro ⟨k,l,g⟩
      by_cases z : k.val<i
      · exact .inl ⟨k,z,g⟩
      have e : k=⟨i,by omega⟩ := Fin.ext (show k.val=i by omega)
      rw [e] at g
      exact .inr g

theorem guess (w : Option A) (t j o : Nat) :
    D.accepts x limit (D.startProbe w) t j o ↔
      ∃ v, D.accepts x limit (D.acceptGuess w (decide (j=0)) v) t j o := by
  unfold startProbe
  rw [show Fin.last D.choices.length = ⟨D.choices.length,Nat.lt_succ_self _⟩ from rfl,probe]
  constructor
  · exact fun ⟨k,_,g⟩ => ⟨_,g⟩
  · rintro ⟨v,g⟩
    obtain ⟨k,e⟩ := List.mem_iff_get.mp (D.complete v)
    exact ⟨k,k.isLt,by rw [e]; exact g⟩

theorem at_zero (a : A) (j o : Nat) :
    D.accepts x limit (.test a) 0 j o ↔ a=read x D.blank (o+j) := by
  induction j generalizing o with
  | zero =>
    rw [accepts,one_of_two (D.game x limit) ⟨.test a,0,0,o⟩ Bool.false_ne_true rfl]
    change D.accepts x limit (.leaf a) 0 0 o ∨ D.accepts x limit (.leaf a) 0 0 o ↔ _
    rw [or_self,leaf,Nat.add_zero]
  | succ j ih =>
    rw [accepts,one_of_two (D.game x limit) ⟨.test a,0,j+1,o⟩ Bool.false_ne_true rfl]
    change D.accepts x limit (.test a) 0 j (o+1) ∨ D.accepts x limit (.test a) 0 j (o+1) ↔ _
    rw [or_self,ih,show o+1+j=o+(j+1) by omega]

theorem split_three (l c r : A) (t j : Nat) :
    D.accepts x limit (.triple l c r) (t+1) j 0 ↔
    D.accepts x limit (.test l) t (j-1) 0 ∧ D.accepts x limit (.test c) t j 0 ∧
    D.accepts x limit (.test r) t (j+1) 0 := by
  rw [accepts,both_of_two (D.game x limit) ⟨.triple l c r,t+1,j,0⟩ Bool.false_ne_true rfl]
  apply and_congr Iff.rfl
  exact both_of_two (D.game x limit) ⟨.pair c r,t+1,j,0⟩ Bool.false_ne_true rfl

theorem at_succ (a : A) (t j : Nat) :
    D.accepts x limit (.test a) (t+1) j 0 ↔
      ∃ l c r, D.rule (decide (j=0)) l c r = a ∧
        D.accepts x limit (.test l) t (j-1) 0 ∧ D.accepts x limit (.test c) t j 0 ∧
        D.accepts x limit (.test r) t (j+1) 0 := by
  rw [accepts,one_of_two (D.game x limit) ⟨.test a,t+1,j,0⟩ Bool.false_ne_true rfl]
  change D.accepts x limit (D.startProbe (some a)) (t+1) j 0 ∨
    D.accepts x limit (D.startProbe (some a)) (t+1) j 0 ↔ _
  rw [or_self,guess]
  constructor
  · rintro ⟨⟨l,c,r⟩,h⟩
    simp only [acceptGuess] at h
    split at h
    · exact ⟨l,c,r,by assumption,(D.split_three x limit l c r t j).mp h⟩
    · exact False.elim (D.dead x limit _ _ _ h)
  · rintro ⟨l,c,r,e,h⟩
    refine ⟨(l,c,r),?_⟩
    simp only [acceptGuess,e,if_true]
    exact (D.split_three x limit l c r t j).mpr h

theorem test_iff (a : A) (t j : Nat) :
    D.accepts x limit (.test a) t j 0 ↔ a = evolution D.rule (read x D.blank) t j := by
  induction t generalizing j a with
  | zero => rw [at_zero,Nat.zero_add];rfl
  | succ t ih =>
    simp only [at_succ,ih,evolution]
    constructor
    · rintro ⟨l,c,r,e,rfl,rfl,rfl⟩
      exact e.symm
    · exact fun e => ⟨_,_,_,e.symm,rfl,rfl,rfl⟩

theorem output_iff :
    (D.game x limit).Accept (D.game x limit).start ↔
      D.target (evolution D.rule (read x D.blank) limit 0) = true := by
  change D.accepts x limit (D.startProbe none) limit 0 0 ↔ _
  rw [guess]
  constructor
  · rintro ⟨⟨l,c,r⟩,h⟩
    simp only [acceptGuess] at h
    split at h
    · rw [← (D.test_iff x limit l limit 0).mp h]
      assumption
    · exact False.elim (D.dead x limit _ _ _ h)
  · intro h
    refine ⟨(evolution D.rule (read x D.blank) limit 0,D.blank,D.blank),?_⟩
    simp only [acceptGuess,h,if_true]
    exact (D.test_iff x limit _ limit 0).mpr rfl

theorem physical_iff {r : Nat} (hx : x.length ≤ 2^r) :
    (D.control.physical x r).Accept (D.control.physical x r).start ↔
      D.target (evolution D.rule (read x D.blank) (Control.horizon r) 0) = true :=
  (D.control.physical_iff x D.nonexpanding hx).symm.trans (D.output_iff x _)

end Check
end Foundations.Alternation
