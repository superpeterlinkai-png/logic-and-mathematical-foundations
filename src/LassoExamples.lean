import Lasso
set_option autoImplicit false
namespace Foundations.Lasso.Examples
open Recall Recall.BForm Breakpoint.Clock

/-- 初层要求两个类型都在。true 有自环，false 只能从出口离开。 -/
def primary : Tests Bool where
  lab q _ := q
  ok _ := true
  step x y := x && y
  exit _ x := !x
  start v q := v false && q

def layers : Nat → Bool → Prop
  | 0,_ => True
  | _+1,q => q=true

theorem exit_allowed (B : Nat) : (primary.run (atom 0) B).1=true := by
  rw [Tests.correct]
  have h : Prev (fun x y => primary.step x y=true) layers := by
    intro n y l
    change y=true at l
    subst y
    exact ⟨true,by cases n <;> first | trivial | rfl,rfl⟩
  have u : (graph (fun q a => primary.lab q a=true) _ layers h).Good
      (atom 0) (fun _ => true) 0 := by
    refine ⟨fun n _ => ⟨?_,rfl⟩,True.intro⟩
    cases n <;> first | trivial | rfl
  refine ⟨layers,h,fun _ => true,fun _ => rfl,?_,u,?_⟩
  · intro n q _
    cases q with
    | true => exact ⟨fun _ => true,rfl,.inr ⟨fun t _ => u.1 t (Nat.zero_le _),u.2⟩⟩
    | false => exact ⟨fun _ => false,rfl,.inl ⟨n,Nat.le_refl _,fun _ a b =>
        False.elim (Nat.not_lt_of_ge a b),rfl⟩⟩
  · simp only [primary,Bool.and_eq_true,asBool_iff,layers,and_true]

def abandoned : Tests Bool :=
  {primary with step := fun _ _ => false, exit := fun _ _ => true}

theorem root_stays (B : Nat) : (abandoned.run (atom 0) B).1=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,Tests.correct]
  rintro ⟨_,_,_,_,_,z,_⟩
  exact Bool.false_ne_true (z.1 0 (Nat.zero_le _)).2

def phase (all root : Bool) : State (primary.schedule (atom 0)) :=
  ⟨fun q => all || q,fun _ => false,(root,Fin.last _)⟩

def inOut :=
  let edge := primary.edge (atom 0) 5
  let initial := phase true true
  let later := phase false true
  ((edge initial later).out,(edge initial initial).out,
   (edge (phase true false) later).out,(edge later later).out)

/-- 直到目标永远未到达；局部方程可一直推迟目标。 -/
def delayed : BForm := untilF (atom 0) (atom 1)

def debt : Tests Bool where
  lab _ a := match a with | .atom 0 => false | _ => true
  ok _ := true
  step _ _ := true
  exit _ _ := false
  start _ _ := true

theorem delay_fails (B : Nat) : (debt.run delayed B).1=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,Tests.correct]
  rintro ⟨_,_,_,_,_,z,_⟩
  obtain ⟨_,_,u|u⟩ := z.2.2.2 0
  · exact u rfl
  · exact Bool.false_ne_true u

def delayState (waiting : Bool) : State (debt.schedule delayed) :=
  ⟨fun _ => true,fun x => waiting && decide (x.2.val=0),(true,⟨0,Nat.zero_lt_succ _⟩)⟩

def rounds :=
  let clean := delayState false
  let due := delayState true
  let edge := debt.edge delayed 5
  ((edge clean clean).out,(edge clean due).out,(edge due due).out,
   (debt.green delayed 5 due).out,(debt.clear delayed 5 due).out)

def decodeRound :=
  let state := delayState true
  let word := Code.pack (Code.fields state)
  let decoded := Code.decode (debt.schedule delayed) word
  (width Bool delayed,(Code.fields state).length,word,decoded.root.1,decoded.root.2.val,
    (debt.edge delayed 5 decoded decoded).trace)

end Foundations.Lasso.Examples
