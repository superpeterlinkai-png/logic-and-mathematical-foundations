import RetainCopy
set_option autoImplicit false

namespace Foundations.Machine.Retain
open Tableau Tableau.LocalCost.Storage
variable {I A : Type} [DecidableEq I]

def cable (k : I) : Wiring Fetch.Reg (Port I Fetch.Reg) where
  read i := match i with
    | .table => .arg k
    | .ans => .out
    | r => .pad r
  write i := match i with
    | .arg j => if j=k then some .table else none
    | .pad .table | .pad .ans => none
    | .pad r => some r
    | .out => some .ans
  law i := by cases i <;> simp

def work (q : Word) : Data Fetch.Reg := Fetch.start [] q

theorem work_zero : work [] = zero := by funext j;cases j <;> rfl

theorem wired (d : Data I) (k : I) (q : Word) (a : Cell) :
    (cable k).embed (bank d zero []) (Fetch.state (d k) q [] [] false a) =
      bank d (work q) (Fetch.slot a) := by
  funext i
  cases i with
  | arg j => by_cases e : j=k <;> simp [Wiring.embed,cable,e,Fetch.state,bank]
  | pad r => cases r <;> rfl
  | out => rfl

def relation (k i j : I) : Test I :=
  ⟨Fetch.Reg,inferInstance,inferInstance,
    .seq (copy j .tmp .query (by decide))
      (.seq (copy i .tmp .query (by decide))
        (.seq ((cable k).link Fetch.lookup) (erase .query)))⟩

theorem copied (d : Data I) (i : I) (q : Word) :
    Exec (copy i Fetch.Reg.tmp .query (by decide)) (bank d (work q) [])
      (bank d (work (d i ++ q)) []) (4*(d i).length+3) := by
  apply copy_run
  · rfl
  · rfl
  · intro j hj;cases j <;> first | rfl | contradiction

theorem relation_run [DecidableEq A] (d : Data I) (k i j : I) (key : A → Word)
    (inj : ∀ x y, key x = key y ↔ x=y) (xs : List (A × Bool)) (x : A)
    (h : d k = Fetch.encode key xs) (u : d i ++ d j = key x) :
    Eval (relation k i j) d (decode xs x)
      (8*(d k).length+6*(d i).length+6*(d j).length+15) := by
  have f := Fetch.correct key inj xs x
  rw [← h,← u] at f
  have a := (cable k).bounded (bank d zero []) f
  rw [Fetch.start,Fetch.result,wired,wired] at a
  have c := copied d j []
  rw [List.append_nil,work_zero] at c
  have b := copied d i (d j)
  let q := d i ++ d j
  have e : Exec (erase Fetch.Reg.query) (bank d (work q) [decode xs x])
      (bank d zero [decode xs x]) (2*q.length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  obtain ⟨t,hh,hl⟩ := a
  refine ⟨_,.seq c (.seq b (.seq hh e)),?_⟩
  dsimp only [q];rw [List.length_append];omega

def pair (a b : Word) (ok : Bool) : Data Fetch.Reg :=
  Fetch.state a b [] [] ok none

def compare : Cmd (Port I Fetch.Reg) :=
  .loop (fun v => (v (.pad .table)).isSome) (.act fun v i => match i with
    | .pad .table | .pad .query => .pop
    | .pad .bad => if (v (.pad .bad)).isNone &&
        decide (v (.pad .table) ≠ v (.pad .query)) then .push true else .keep
    | _ => .keep)

def equal (i j : I) : Test I :=
  ⟨Fetch.Reg,inferInstance,inferInstance,
    .seq (copy j .tmp .query (by decide))
      (.seq (copy i .tmp .table (by decide))
        (.seq compare (.act fun v r => match r with
          | .pad .bad => .pop
          | .out => .push (v (.pad .bad)).isNone
          | _ => .keep)))⟩

theorem compare_run (d : Data I) (a b : Word) (len : a.length = b.length) (m : Bool) :
    Exec compare (bank d (pair a b m) []) (bank d (pair [] [] (m || decide (a ≠ b))) [])
      (2*a.length+1) := by
  induction a generalizing b m with
  | nil =>
    cases b with
    | nil => cases m <;> exact .done rfl
    | cons => contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      have hm : (m || decide (x::a ≠ y::b)) =
          ((m || decide (x ≠ y)) || decide (a ≠ b)) := by
        by_cases e : x=y <;> simp [e]
      rw [hm,List.length_cons,show 2*a.length.succ+1=1+(2*a.length+1)+1 by omega]
      refine .more rfl ?_ (ih b (Nat.succ.inj len) (m || decide (x ≠ y)))
      apply Fetch.act_eq;intro r;cases r with
      | pad s => cases s <;> cases m <;> cases x <;> cases y <;> rfl
      | _ => rfl

theorem equal_run (d : Data I) (i j : I) (h : (d i).length = (d j).length) :
    Eval (equal i j) d (decide (d i = d j)) (10*(d i).length+11) := by
  have a := copied d j []
  rw [List.append_nil,work_zero] at a
  have b : Exec (copy i Fetch.Reg.tmp .table (by decide)) (bank d (work (d j)) [])
      (bank d (pair (d i) (d j) false) []) (4*(d i).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have c := compare_run d (d i) (d j) h false
  refine ⟨_,.seq a (.seq b (.seq c (m:=1) ?_)),by omega⟩
  apply Fetch.act_eq;intro r
  cases r with
  | pad s =>
    by_cases e : d i = d j <;> cases s <;> simp [e,bank,pair,Fetch.state,Fetch.flag,Fetch.slot,edit,zero]
  | arg => rfl
  | out => by_cases e : d i = d j <;> simp [e,bank,pair,view,Fetch.state,Fetch.flag,edit]

end Foundations.Machine.Retain
