import RetainMask
import RetainBits
set_option autoImplicit false
namespace Foundations.Machine.Retain
variable {I : Type}

def compareBoth : Cmd (Port I Fetch.Reg) :=
  .loop (fun v => (v (.pad .table)).isSome || (v (.pad .query)).isSome)
    (.act fun v i => match i with
    | .pad .table | .pad .query => .pop
    | .pad .bad => if (v (.pad .bad)).isNone &&
        decide (v (.pad .table) ≠ v (.pad .query)) then .push true else .keep
    | _ => .keep)

theorem compare_nil (d : Data I) (b : Word) (m : Bool) :
    Within compareBoth (bank d (pair [] b m) [])
      (bank d (pair [] [] (m || decide ([] ≠ b))) []) (2*b.length+1) := by
  induction b generalizing m with
  | nil => cases m <;> exact ⟨1,.done rfl,Nat.le_refl _⟩
  | cons x b ih =>
    obtain ⟨t,w,l⟩ := ih true
    rw [Bool.true_or] at w
    rw [show (m || decide ([] ≠ x::b)) = true by simp,List.length_cons]
    refine ⟨_,.more rfl (n:=1) ?_ w,by omega⟩
    apply Fetch.act_eq;intro i;cases i with
    | pad j => cases j <;> cases m <;> rfl
    | _ => rfl

theorem compare_both (d : Data I) (a b : Word) (m : Bool) :
    Within compareBoth (bank d (pair a b m) [])
      (bank d (pair [] [] (m || decide (a ≠ b))) []) (2*a.length+2*b.length+1) := by
  induction a generalizing b m with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact compare_nil d b m
  | cons x a ih =>
    cases b with
    | nil =>
      obtain ⟨t,w,l⟩ := ih [] true
      rw [Bool.true_or] at w
      rw [show (m || decide (x::a ≠ [])) = true by simp,List.length_cons]
      refine ⟨_,.more rfl (n:=1) ?_ w,by omega⟩
      apply Fetch.act_eq;intro i;cases i with
      | pad j => cases j <;> cases m <;> rfl
      | _ => rfl
    | cons y b =>
      have hm : (m || decide (x::a ≠ y::b)) =
          ((m || decide (x ≠ y)) || decide (a ≠ b)) := by
        by_cases e : x=y <;> simp [e]
      rw [hm,List.length_cons,List.length_cons]
      obtain ⟨t,w,l⟩ := ih b (m || decide (x ≠ y))
      refine ⟨_,.more rfl (n:=1) ?_ w,by omega⟩
      apply Fetch.act_eq;intro i;cases i with
      | pad j => cases j <;> cases m <;> cases x <;> cases y <;> rfl
      | _ => rfl

def tag : Word → Cmd (Port I Fetch.Reg)
  | [] => .act fun _ _ => .keep
  | b::bs => .seq (tag bs) (.act fun _ i => match i with
    | .pad .query => .push b
    | _ => .keep)

theorem tag_run (d : Data I) (w q : Word) :
    Exec (tag w) (bank d (work q) []) (bank d (work (w ++ q)) []) (2*w.length+1) := by
  induction w with
  | nil => exact .act _ _
  | cons b w ih =>
    rw [List.length_cons,show 2*w.length.succ+1=2*w.length+1+1+1 by omega]
    refine .seq (m:=1) ih ?_
    apply Fetch.act_eq;intro i;cases i with
    | pad j => cases j <;> rfl
    | _ => rfl

def optional (d : Data I) (j : Option I) := (j.map d).getD []

variable [DecidableEq I]

def copyOpt : Option I → Cmd (Port I Fetch.Reg)
  | none => .act fun _ _ => .keep
  | some j => copy j .tmp .query (by decide)

theorem opt_run (d : Data I) (j : Option I) :
    Within (copyOpt j) (bank d zero []) (bank d (work (optional d j)) [])
      (4*(optional d j).length+3) := by
  cases j with
  | none =>
    change Within _ _ (bank d (work []) []) 3
    rw [work_zero];exact ⟨1,.act _ _,by decide⟩
  | some j =>
    have c := copied d j []
    rw [List.append_nil,work_zero] at c;exact c.within

def shape (head : Word) (k i : I) (j : Option I) : Test I :=
  ⟨Fetch.Reg,inferInstance,inferInstance,.seq (copyOpt j)
    (.seq (copy i .tmp .query (by decide))
      (.seq (tag head) (.seq (copy k .tmp .table (by decide)) (.seq compareBoth sign))))⟩

theorem shape_run (d : Data I) (head : Word) (k i : I) (j : Option I) :
    Eval (shape head k i j) d (decide (d k = head ++ (d i ++ optional d j)))
      (6*(d k).length+6*(d i).length+6*(optional d j).length+4*head.length+17) := by
  let q := head ++ (d i ++ optional d j)
  obtain ⟨m,a,e⟩ := opt_run d j
  have b := copied d i (optional d j)
  have c := tag_run d head (d i ++ optional d j)
  have u : Exec (copy k Fetch.Reg.tmp .table (by decide)) (bank d (work q) [])
      (bank d (pair (d k) q false) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  obtain ⟨n,w,l⟩ := compare_both d (d k) q false
  have f := sign_run d (false || decide (d k ≠ q))
  rw [show (!(false || decide (d k ≠ q))) = decide (d k = q) by simp] at f
  dsimp only [q] at l
  rw [List.length_append,List.length_append] at l
  exact ⟨_,.seq a (.seq b (.seq c (.seq u (.seq w f)))),by omega⟩

end Foundations.Machine.Retain
