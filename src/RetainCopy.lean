import RetainPorts
set_option autoImplicit false
namespace Foundations.Machine.Retain
variable {I S : Type}

inductive Trio where | src | tmp | dst

def trio (x y z : Word) : Data Trio
  | .src => x
  | .tmp => y
  | .dst => z

def pull : Cmd Trio := .loop (fun v => (v .src).isSome) (.act fun v i => match i with
  | .src => .pop
  | .tmp => Fetch.save (v .src)
  | .dst => .keep)

def returnCopy : Cmd Trio := .loop (fun v => (v .tmp).isSome) (.act fun v i => match i with
  | .tmp => .pop
  | _ => Fetch.save (v .tmp))

theorem pulled (x y z : Word) : Exec pull (trio x y z) (trio [] (x.reverse ++ y) z)
    (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact .done rfl
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,
      show 2*x.length.succ+1 = 1+(2*x.length+1)+1 by omega]
    refine .more rfl ?_ (ih (b::y))
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem returned (x y z : Word) : Exec returnCopy (trio x y z)
    (trio (y.reverse ++ x) [] (y.reverse ++ z)) (2*y.length+1) := by
  induction y generalizing x z with
  | nil => exact .done rfl
  | cons b y ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      show 2*y.length.succ+1 = 1+(2*y.length+1)+1 by omega]
    refine .more rfl ?_ (ih (b::x) (b::z))
    apply Fetch.act_eq;intro i;cases i <;> rfl

theorem duplicate (x z : Word) : Exec (.seq pull returnCopy)
    (trio x [] z) (trio x [] (x ++ z)) (4*x.length+3) := by
  have a := pulled x [] z
  have b := returned [] x.reverse z
  rw [List.append_nil] at a
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  rw [show 4*x.length+3=2*x.length+1+(2*x.length+1)+1 by omega]
  exact .seq a b

variable [DecidableEq I] [DecidableEq S]

def wires (k : I) (t u : S) (ne : u ≠ t) : Wiring Trio (Port I S) where
  read i := match i with
    | .src => .arg k
    | .tmp => .pad t
    | .dst => .pad u
  write i := match i with
    | .arg j => if j=k then some .src else none
    | .pad j => if j=t then some .tmp else if j=u then some .dst else none
    | .out => none
  law i := by cases i <;> simp [ne]

def copy (k : I) (t u : S) (ne : u ≠ t) : Cmd (Port I S) :=
  (wires k t u ne).link (.seq pull returnCopy)

theorem copy_run (d : Data I) (s r : Data S) (a : Word) (k : I) (t u : S)
    (ne : u ≠ t) (e : s t = []) (w : r u = d k ++ s u)
    (z : ∀ j, j ≠ u → s j = r j) :
    Exec (copy k t u ne) (bank d s a) (bank d r a) (4*(d k).length+3) := by
  have h := (wires k t u ne).run (bank d s a) (duplicate (d k) (s u))
  have align (m : Data S) (v : Word) (b : m u = v)
      (c : ∀ j, j ≠ u → s j = m j) :
      (wires k t u ne).embed (bank d s a) (trio (d k) [] v) = bank d m a := by
    funext i
    cases i with
    | arg j => by_cases hj : j=k <;> simp [Wiring.embed,wires,hj,trio,bank]
    | pad j =>
      by_cases ht : j=t
      · subst j; simp [Wiring.embed,wires,trio,bank,← c t (Ne.symm ne),e]
      · by_cases hu : j=u
        · subst j;simp [Wiring.embed,wires,trio,bank,ne,b]
        · simp [Wiring.embed,wires,trio,bank,ht,hu,c j hu]
    | out => rfl
  rw [align s _ rfl (fun _ _ => rfl),align r _ w z] at h
  exact h

def erase (u : S) : Cmd (Port I S) :=
  .loop (fun v => (v (.pad u)).isSome) (.act fun _ i => match i with
    | .pad j => if j=u then .pop else .keep
    | _ => .keep)

theorem erase_run (d : Data I) (s r : Data S) (a : Word) (u : S) (e : r u = [])
    (z : ∀ j, j ≠ u → s j = r j) :
    Exec (erase u) (bank d s a) (bank d r a) (2*(s u).length+1) := by
  generalize h : s u = y
  induction y generalizing s with
  | nil =>
    have eq : s = r := by
      funext j;by_cases hj : j=u
      · subst j;exact h.trans e.symm
      · exact z j hj
    subst s
    apply Exec.done
    change (r u).head?.isSome = false
    rw [e];rfl
  | cons b y ih =>
    let t : Data S := fun j => if j=u then y else r j
    rw [List.length_cons,show 2*y.length.succ+1=1+(2*y.length+1)+1 by omega]
    refine .more ?_ ?_ (ih t (by intro j hj; simp [t,hj]) (by simp [t]))
    · change (s u).head?.isSome = true
      rw [h];rfl
    · apply Fetch.act_eq;intro i;cases i with
      | pad j =>
        by_cases hj : j=u
        · subst j;simp [bank,h,t,edit]
        · simp [bank,t,hj,edit,z j hj]
      | _ => rfl

end Foundations.Machine.Retain
