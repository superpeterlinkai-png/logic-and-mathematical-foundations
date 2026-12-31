import RetainQuant
set_option autoImplicit false

namespace Foundations.Machine.Retain
variable {I : Type}

def select (p : Bool) : Word → Word → Word
  | [], w => w
  | _::_, [] => []
  | b::bs, x::xs => if b = p then x::select p bs xs else select p bs xs

def filter := select true

theorem select_split (p : Bool) (k w t : Word) (h : k.length = w.length) :
    select p k (w ++ t) = select p k w ++ t := by
  induction k generalizing w with
  | nil => rfl
  | cons b k ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      rw [List.cons_append,select,select,ih w (Nat.succ.inj h)]
      split <;> rfl

theorem select_size (p : Bool) (k a b : Word) (h : a.length = b.length) :
    (select p k a).length = (select p k b).length := by
  induction k generalizing a b with
  | nil => exact h
  | cons u k ih =>
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons => contradiction
    | cons x a =>
      cases b with
      | nil => contradiction
      | cons y b =>
        rw [select,select];split
        · exact Nat.succ.injEq _ _ |>.mpr (ih a b (Nat.succ.inj h))
        · exact ih a b (Nat.succ.inj h)

def triple (k a b : Word) (m : Bool) : Data Fetch.Reg := Fetch.state a b [] k m none

def compareMask (p : Bool) : Cmd (Port I Fetch.Reg) :=
  .loop (fun v => (v (.pad .table)).isSome) (.act fun v i => match i with
    | .pad .table | .pad .query | .pad .tmp => .pop
    | .pad .bad => if (v (.pad .bad)).isNone &&
        (v (.pad .tmp)).getD p == p &&
        decide (v (.pad .table) ≠ v (.pad .query)) then .push true else .keep
    | _ => .keep)

def mark (p : Bool) (k : Word) (x y m : Bool) :=
  m || (k.head?.getD p == p && decide (x ≠ y))

theorem compare_digit (d : Data I) (p : Bool) (k a b : Word) (x y m : Bool) :
    Exec (.act (fun v i => match i with
    | .pad .table | .pad .query | .pad .tmp => .pop
    | .pad .bad => if (v (.pad .bad)).isNone &&
        (v (.pad .tmp)).getD p == p &&
        decide (v (.pad .table) ≠ v (.pad .query)) then .push true else .keep
    | _ => .keep))
      (bank d (triple k (x::a) (y::b) m) [])
      (bank d (triple (k.drop 1) a b (mark p k x y m)) []) 1 := by
  apply Fetch.act_eq;intro r;cases r with
  | pad j =>
    cases j with
    | bad =>
      cases k with
      | nil => cases p <;> cases x <;> cases y <;> cases m <;> rfl
      | cons z k => cases p <;> cases z <;> cases x <;> cases y <;> cases m <;> rfl
    | tmp => cases k <;> rfl
    | _ => rfl
  | _ => rfl

theorem mask_step (p : Bool) (k a b : Word) (x y m : Bool) :
    (m || decide (select p k (x::a) ≠ select p k (y::b))) =
    (mark p k x y m || decide (select p (k.drop 1) a ≠ select p (k.drop 1) b)) := by
  cases k with
  | nil => by_cases e : x=y <;> simp [select,mark,e]
  | cons z k =>
    by_cases e : z=p
    · by_cases h : x=y <;> simp [e,h,select,mark]
    · have h : (z == p) = false := by cases z <;> cases p <;> first | rfl | contradiction
      simp [e,select,mark,h]

theorem mask_compare (d : Data I) (p : Bool) (k a b : Word) (h : a.length = b.length)
    (m : Bool) :
    Exec (compareMask p) (bank d (triple k a b m) [])
      (bank d (triple (k.drop a.length) [] []
        (m || decide (select p k a ≠ select p k b))) []) (2*a.length+1) := by
  induction a generalizing k b m with
  | nil =>
    cases b with
    | nil =>
      simp only [ne_eq,not_true_eq_false,decide_False,Bool.or_false,List.drop_zero]
      exact .done rfl
    | cons => contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      have e : k.drop (x::a).length = (k.drop 1).drop a.length := by cases k <;> simp
      rw [mask_step,e,List.length_cons,show 2*a.length.succ+1=1+(2*a.length+1)+1 by omega]
      exact .more rfl (compare_digit ..) (ih (k.drop 1) b (Nat.succ.inj h) _)

def sign : Cmd (Port I Fetch.Reg) := .act fun v r => match r with
  | .pad .bad => .pop
  | .out => .push (v (.pad .bad)).isNone
  | _ => .keep

theorem sign_run (d : Data I) (b : Bool) :
    Exec sign (bank d (triple [] [] [] b) []) (bank d zero [!b]) 1 := by
  apply Fetch.act_eq;intro r;cases r with
  | pad j => cases j <;> cases b <;> rfl
  | _ => cases b <;> rfl

variable [DecidableEq I]

def testMask (p : Bool) (k i j : I) : Test I :=
  ⟨Fetch.Reg,inferInstance,inferInstance,
    .seq (copy j .tmp .query (by decide))
      (.seq (copy i .tmp .table (by decide))
        (.seq (copy k .back .tmp (by decide))
          (.seq (compareMask p) (.seq (erase .tmp) sign))))⟩

def masked (k i j : I) := testMask true k i j

theorem testMask_run (d : Data I) (p : Bool) (k i j : I) (h : (d i).length = (d j).length) :
    Eval (testMask p k i j) d (decide (select p (d k) (d i) = select p (d k) (d j)))
      (6*(d k).length+10*(d i).length+20) := by
  have a := copied d j []
  rw [work_zero,List.append_nil] at a
  have b : Exec (copy i Fetch.Reg.tmp .table (by decide)) (bank d (work (d j)) [])
      (bank d (pair (d i) (d j) false) []) (4*(d i).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have c : Exec (copy k Fetch.Reg.back .tmp (by decide))
      (bank d (pair (d i) (d j) false) []) (bank d (triple (d k) (d i) (d j) false) [])
      (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have u := mask_compare d p (d k) (d i) (d j) h false
  let t := (d k).drop (d i).length
  let m := false || decide (select p (d k) (d i) ≠ select p (d k) (d j))
  have e : Exec (erase Fetch.Reg.tmp) (bank d (triple t [] [] m) [])
      (bank d (triple [] [] [] m) []) (2*t.length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  have f := sign_run d m
  have eq : (!m) = decide (select p (d k) (d i) = select p (d k) (d j)) := by
    simp [m]
  rw [eq] at f
  have le : t.length ≤ (d k).length := by dsimp [t];rw [List.length_drop];omega
  exact ⟨_,.seq a (.seq b (.seq c (.seq u (.seq e f)))),by omega⟩

theorem masked_run (d : Data I) (k i j : I) (h : (d i).length = (d j).length) :
    Eval (masked k i j) d (decide (filter (d k) (d i) = filter (d k) (d j)))
      (6*(d k).length+10*(d i).length+20) := testMask_run d true k i j h

end Foundations.Machine.Retain
