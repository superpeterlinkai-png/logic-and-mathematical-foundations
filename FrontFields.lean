import MachineLink
set_option autoImplicit false

namespace Foundations.Machine.Front
open Fetch (act_eq flag save)
open Link (R)
variable {I : Type}

def bars : Nat → Word
  | 0 => []
  | n+1 => true :: bars n

theorem bars_len (n : Nat) : (bars n).length = n := by
  induction n <;> simp [bars, *]

def tape (I : Type) (m c : Nat) (xs h : Word) (q t : Nat) (bad : Bool) : Data (R I) :=
  Sweep.mem (fun _ => []) (bars c) (bars m) xs h (bars t) [] (bars q) (flag bad)

abbrev ready (I : Type) (m c : Nat) (xs h : Word) (bad : Bool) := tape I m c xs h 0 0 bad

def live (i : R I) : Test (R I) := fun v => (v i).isSome

def shifted (xs h ys g : Word) := g.reverse ++ ys = h.reverse ++ xs

theorem consumed (a : Bool) (xs h : Word) : shifted (a::xs) h xs (a::h) := by
  simp [shifted,List.reverse_cons,List.append_assoc]

theorem shifted.trans {x h y g z u : Word}
    (a : shifted x h y g) (b : shifted y g z u) : shifted x h z u := Eq.trans b a

theorem shifted.bound {x h y g : Word} (a : shifted x h y g) :
    g.length + y.length = h.length + x.length := by
  simpa using congrArg List.length a

theorem more {p : Cmd I} {b : Test I} {d u e : Data I} {a c : Nat}
    (hb : b (view d) = true) (h : Within p d u a) (g : Within (.loop b p) u e c) :
    Within (.loop b p) d e (a+c+1) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,g,g'⟩ := g
  exact ⟨_,.more hb h g,by omega⟩

theorem yes {p q : Cmd I} {b : Test I} {d e : Data I} {a : Nat}
    (hb : b (view d) = true) (h : Within p d e a) : Within (.branch b p q) d e (a+1) := by
  obtain ⟨_,h,h'⟩ := h
  exact ⟨_,.yes hb h,by omega⟩

theorem no {p q : Cmd I} {b : Test I} {d e : Data I} {a : Nat}
    (hb : b (view d) = false) (h : Within q d e a) : Within (.branch b p q) d e (a+1) := by
  obtain ⟨_,h,h'⟩ := h
  exact ⟨_,.no hb h,by omega⟩

/-- Copy the (unary) number of agents, double it and add two.
    The result is an exclusive upper bound on legal mode indices. -/
def copyCount : Cmd (R I) := .loop (live .old) (.seq
  (.act fun _ i => match i with
    | .old => .pop
    | .tmp | .query => .push true
    | _ => .keep)
  (.act fun _ i => match i with | .query => .push true | _ => .keep))

def transfer (toCount : Bool) : Cmd (R I) := .loop (live .tmp)
  (.act fun _ i => match i with
    | .tmp => .pop
    | .old => if toCount then .push true else .keep
    | .query => if toCount then .keep else .push true
    | _ => .keep)

def plusOne : Cmd (R I) := .act fun _ i => match i with
  | .query => .push true
  | _ => .keep

def init : Cmd (R I) :=
  .seq copyCount (.seq (transfer true) (.seq plusOne plusOne))

variable (I : Type) (m c : Nat) (xs h : Word) (q t : Nat) (bad : Bool)

theorem copied :
    Exec copyCount (tape I m c xs h q t bad) (tape I 0 c xs h (q+2*m) (t+m) bad)
      (4*m+1) := by
  induction m generalizing q t with
  | zero => exact .done rfl
  | succ m ih =>
    rw [show q+2*(m+1)=q+2+2*m by omega,show t+(m+1)=t+1+m by omega,
      show 4*(m+1)+1=3+(4*m+1)+1 by omega]
    refine .more rfl (.seq (n:=1) (m:=1) (u:=tape I m c xs h (q+1) (t+1) bad) ?_ ?_)
      (ih (q+2) (t+1))
    all_goals apply act_eq; intro i; cases i <;> rfl

theorem transferred (a : Bool) :
    Exec (transfer a) (tape I m c xs h q t bad)
      (tape I (if a then m+t else m) c xs h (if a then q else q+t) 0 bad) (2*t+1) := by
  induction t generalizing m q with
  | zero => cases a <;> exact .done rfl
  | succ t ih =>
    rw [show 2*(t+1)+1=1+(2*t+1)+1 by omega]
    cases a with
    | true =>
      rw [show m+(t+1)=m+1+t by omega]
      refine .more rfl ?_ (ih (m+1) q)
      apply act_eq; intro i; cases i <;> rfl
    | false =>
      rw [show q+(t+1)=q+1+t by omega]
      refine .more rfl ?_ (ih m (q+1))
      apply act_eq; intro i; cases i <;> rfl

theorem initialized :
    Exec init (ready I m c xs h false) (tape I m c xs h (2*m+2) 0 false) (6*m+7) := by
  have z := copied I m c xs h 0 0 false
  have w := transferred I 0 c xs h (2*m) m false true
  simp only [if_true,Nat.zero_add] at z w
  rw [show 6*m+7=4*m+1+(2*m+1+3+1)+1 by omega]
  refine .seq z (.seq (m:=3) w (.seq (n:=1) (m:=1) (u:=tape I m c xs h (2*m+1) 0 false) ?_ ?_))
  all_goals apply act_eq; intro i; cases i <;> rfl

/-- Remove pairs from the bound counter. An odd final bar forms a pair
    with a blank, so the new bound rounds up. -/
def halve {I : Type} : Cmd (R I) := .loop (live .query) (.seq
  (.act fun _ i => match i with
    | .query => .pop
    | .tmp => .push true
    | _ => .keep)
  (.act fun _ i => match i with | .query => .pop | _ => .keep))

theorem halved :
    Exec halve (tape I m c xs h q t bad) (tape I m c xs h 0 (t+(q+1)/2) bad)
      (4*((q+1)/2)+1) := by
  induction q using Nat.strongInductionOn generalizing t with
  | ind q ih =>
    cases q with
    | zero => exact .done rfl
    | succ q =>
      have z := ih (q-1) (by omega) (t+1)
      rw [show t+(q+1+1)/2 = t+1+(q-1+1)/2 by omega,
        show 4*((q+1+1)/2)+1=3+(4*((q-1+1)/2)+1)+1 by omega]
      refine .more rfl (.seq (n:=1) (m:=1) (u:=tape I m c xs h q (t+1) bad) ?_ ?_) z
      · apply act_eq; intro i; cases i <;> rfl
      · apply act_eq; intro i; cases i <;> try rfl
        cases q <;> rfl


def marker {I : Type} : Cmd (R I) := .act fun v i => match i with
  | .src | .ans => .pop
  | .hist => save (v .src)
  | _ => .keep

def payload {I : Type} : Cmd (R I) := .act fun v i => match i with
  | .src => .pop
  | .hist => save (v .src)
  | .query => if v .src = some true then .pop else .keep
  | .ans => if v .src = some true then .keep else .push true
  | _ => .keep

def digit {I : Type} : Cmd (R I) := .seq (.seq marker payload) (.seq halve (transfer false))

def discard {I : Type} : Cmd (R I) := .loop (live .query)
  (.act fun _ i => match i with | .query => .pop | _ => .keep)

def close {I : Type} (modal : Bool) : Cmd (R I) := .seq
  (.act fun v i => match i with
    | .src => .pop
    | .hist => save (v .src)
    | .ans => if (v .ans).isSome then .keep else
        if v .src = some false ∧ (modal = true → (v .query).isSome = true) then .keep
          else .push true
    | _ => .keep)
  discard

def digits {I : Type} : Cmd (R I) := .loop Sweep.marker digit

def read {I : Type} (modal : Bool) : Cmd (R I) := .seq digits (close modal)

/-- The bound of the remaining higher digits after consuming one bit. -/
def residual (q : Nat) (b : Bool) := (q + if b then 0 else 1) / 2

theorem residual_iff (n : Nat) (x : Bool) :
    n < residual q x ↔ 2*n+(if x then 1 else 0) < q := by
  cases x <;> simp [residual] <;> omega

theorem stepped (x : Bool) :
    Exec digit (tape I m c (true::x::xs) h q 0 bad)
      (tape I m c xs (x::true::h) (residual q x) 0 (!x)) (6*residual q x+7) := by
  let k := if x then q-1 else q
  have a : Exec (.seq marker payload) (tape I m c (true::x::xs) h q 0 bad)
      (tape I m c xs (x::true::h) k 0 (!x)) 3 := by
    refine .seq (n:=1) (m:=1) (u:=tape I m c (x::xs) (true::h) q 0 false) ?_ ?_
    · apply act_eq; intro i; cases i <;> cases bad <;> rfl
    · apply act_eq; intro i; cases i <;> cases x <;> try rfl
      cases q <;> rfl
  have e : (k+1)/2 = residual q x := by
    cases x <;> simp [k,residual] <;> omega
  have b := halved I m c xs (x::true::h) k 0 (!x)
  have z := transferred I m c xs (x::true::h) 0 (residual q x) (!x) false
  simp only [e,Nat.zero_add,Bool.false_eq_true,if_false] at b z
  rw [show 6*residual q x+7=3+(4*residual q x+1+(2*residual q x+1)+1)+1 by omega]
  exact .seq a (.seq b z)

theorem dangling :
    Exec digit (tape I m c [true] h q 0 bad)
      (tape I m c [] (true::h) ((q+1)/2) 0 true) (6*((q+1)/2)+7) := by
  have a : Exec (.seq marker payload) (tape I m c [true] h q 0 bad)
      (tape I m c [] (true::h) q 0 true) 3 := by
    refine .seq (n:=1) (m:=1) (u:=tape I m c [] (true::h) q 0 false) ?_ ?_
    all_goals apply act_eq; intro i; cases i <;> cases bad <;> rfl
  have b := halved I m c [] (true::h) q 0 true
  have z := transferred I m c [] (true::h) 0 ((q+1)/2) true false
  simp only [Nat.zero_add,Bool.false_eq_true,if_false] at b z
  rw [show 6*((q+1)/2)+7=3+(4*((q+1)/2)+1+(2*((q+1)/2)+1)+1)+1 by omega]
  exact .seq a (.seq b z)

theorem discarded :
    Exec discard (tape I m c xs h q 0 bad) (ready I m c xs h bad) (2*q+1) := by
  induction q with
  | zero => exact .done rfl
  | succ q ih =>
    rw [show 2*(q+1)+1 = 1+(2*q+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq; intro i; cases i <;> rfl

variable (modal : Bool)

def illegal (modal bad : Bool) (q : Nat) := bad || (modal && decide (q = 0))

theorem closed :
    Exec (close modal) (tape I m c (false::xs) h q 0 bad)
      (ready I m c xs (false::h) (illegal modal bad q)) (2*q+3) := by
  rw [show 2*q+3=1+(2*q+1)+1 by omega]
  refine .seq ?_ (discarded I m c xs (false::h) q (illegal modal bad q))
  apply act_eq; intro i; cases i <;> try rfl
  cases q <;> cases bad <;> cases modal <;> rfl

theorem missing :
    Exec (close modal) (tape I m c [] h q 0 bad) (ready I m c [] h true) (2*q+3) := by
  rw [show 2*q+3=1+(2*q+1)+1 by omega]
  refine .seq ?_ (discarded I m c [] h q true)
  apply act_eq; intro i; cases i <;> cases bad <;> rfl

def Check (modal bad : Bool) (q n : Nat) :=
  (n = 0 → bad = false) ∧ (modal = true → n < q)

theorem illegal_iff : illegal modal bad q = false ↔ Check modal bad q 0 := by
  cases modal <;> simp [illegal,Check] <;> omega

theorem check_join {k n : Nat} {x : Bool} (e : Parser.joinBit x n = some k) :
    Check modal bad q k ↔ Check modal (!x) (residual q x) n := by
  have a := (Parser.join_iff ..).mp e
  rw [Check,Check,residual_iff]
  cases x <;> cases bad <;> cases modal <;> simp at a ⊢ <;> omega


theorem loop_seq {J : Type} {p r : Cmd J} {b : Test J} {d u e : Data J} {a k : Nat}
    (hb : b (view d) = true) (h : Within p d u a)
    (g : Within (.seq (.loop b p) r) u e k) :
    Within (.seq (.loop b p) r) d e (a+k+1) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,g,g'⟩ := g
  cases g with
  | seq u v => exact ⟨_,.seq (.more hb h u) v,by omega⟩

def Prefix (xs : Word) (q : Nat) (bad modal : Bool) (P : Word → Prop) :=
  ∃ n ys, (Parser.takeNat xs).out = some (n,ys) ∧ Check modal bad q n ∧ P ys

theorem prefix_next (x : Bool) (P : Word → Prop) :
    Prefix (true::x::xs) q bad modal P ↔ Prefix xs (residual q x) (!x) modal P := by
  simp only [Prefix,Parser.takeNat,Parser.prefix_iff]
  constructor
  · rintro ⟨k,ys,⟨n,h,e⟩,a,z⟩
    exact ⟨n,ys,h,(check_join q bad modal e).mp a,z⟩
  · rintro ⟨n,ys,h,a,z⟩
    have b := a.1
    let k := 2*n+(if x then 1 else 0)
    have ne : k ≠ 0 := by cases x <;> simp [k] at b ⊢ <;> omega
    have e : Parser.joinBit x n = some k := if_neg ne
    exact ⟨k,ys,⟨n,h,e⟩,(check_join q bad modal e).mpr a,z⟩

/-- The unread suffix is passed on without a second parse. The bound is
    linear in the length of the input and the initial unary allowance. -/
theorem read_run :
    ∃ ys g b, Within (read modal) (tape I m c xs h q 0 bad)
      (ready I m c ys g b) (16*xs.length+6*q+8) ∧
      shifted xs h ys g ∧ ys.length ≤ xs.length ∧
      ∀ P : Word → Prop, b = false ∧ P ys ↔ Prefix xs q bad modal P := by
  induction xs using Parser.takeNat.induct generalizing h q bad with
  | case1 =>
    refine ⟨[],h,true,?_,rfl,Nat.le_refl _,?_⟩
    · have z : Exec digits (tape I m c [] h q 0 bad) (tape I m c [] h q 0 bad) 1 :=
        .done rfl
      exact (z.within.seq (missing I m c h q bad modal).within).weaken (by simp;omega)
    · intro P; simp [Prefix,Parser.takeNat]
  | case2 ys =>
    refine ⟨ys,false::h,illegal modal bad q,?_,consumed ..,by simp;omega,?_⟩
    · have z : Exec digits (tape I m c (false::ys) h q 0 bad)
          (tape I m c (false::ys) h q 0 bad) 1 := .done rfl
      exact (z.within.seq (closed I m c ys h q bad modal).within).weaken (by omega)
    · intro P; simp [Prefix,Parser.takeNat,illegal_iff,and_assoc]
  | case3 =>
    let p := (q+1)/2
    have z : Exec digits (tape I m c [] (true::h) p 0 true)
        (tape I m c [] (true::h) p 0 true) 1 := .done rfl
    have w := z.within.seq (missing I m c (true::h) p true modal).within
    refine ⟨[],true::h,true,?_,consumed ..,by simp,?_⟩
    · have a := loop_seq (b:=Sweep.marker) (d:=tape I m c [true] h q 0 bad) rfl (dangling I m c h q bad).within w
      exact a.weaken (by simp only [List.length_cons,List.length_nil,p];omega)
    · intro P; simp [Prefix,Parser.takeNat]
  | case4 x ys ih =>
    obtain ⟨zs,g,b,z,u,w,r⟩ := ih (x::true::h) (residual q x) (!x)
    refine ⟨zs,g,b,?_,(consumed ..).trans ((consumed ..).trans u),
      by simp only [List.length_cons];omega,?_⟩
    · have a := loop_seq (b:=Sweep.marker) (d:=tape I m c (true::x::ys) h q 0 bad) rfl (stepped I m c ys h q bad x).within z
      exact a.weaken (by cases x <;> simp [residual] <;> omega)
    · intro P; rw [prefix_next,r]

def field {I : Type} (modal : Bool) : Cmd (R I) := .seq init (read modal)

theorem field_run :
    ∃ ys g b, Within (field modal) (ready I m c xs h false)
      (ready I m c ys g b) (16*xs.length+18*m+28) ∧
      shifted xs h ys g ∧ ys.length ≤ xs.length ∧
      ∀ P : Word → Prop, b = false ∧ P ys ↔
        ∃ n zs, xs = BitSyntax.put n zs ∧ (modal = true → n < 2*m+2) ∧ P zs := by
  obtain ⟨ys,g,b,z,u,w,r⟩ := read_run I m c xs h (2*m+2) false modal
  exact ⟨ys,g,b,((initialized I m c xs h).within.seq z).weaken (by omega),u,w,by
    intro P; rw [r]
    constructor
    · rintro ⟨n,zs,t,a,p⟩
      exact ⟨n,zs,Parser.nat_sound _ _ _ t,a.2,p⟩
    · rintro ⟨n,zs,t,a,p⟩
      exact ⟨n,zs,t ▸ Parser.nat_roundtrip n zs,⟨fun _ => rfl,a⟩,p⟩⟩

end Foundations.Machine.Front

