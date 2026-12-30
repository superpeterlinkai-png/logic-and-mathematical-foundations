import Machine
set_option autoImplicit false

namespace Foundations.Machine
open Tableau
variable {I A : Type}

abbrev Test (I : Type) := View I → Bool
abbrev Ops (I : Type) := View I → I → Op

/-- Only the scanned symbols are accessible to an action or a guard. -/
inductive Cmd (I : Type) where
  | act (f : Ops I)
  | seq (p q : Cmd I)
  | branch (b : Test I) (p q : Cmd I)
  | loop (b : Test I) (p : Cmd I)

inductive Exec : Cmd I → Data I → Data I → Nat → Prop where
  | act (f : Ops I) (d : Data I) : Exec (.act f) d (update (f (view d)) d) 1
  | seq {p q : Cmd I} {d u e : Data I} {n m : Nat} :
      Exec p d u n → Exec q u e m → Exec (.seq p q) d e (n+m+1)
  | yes {b : Test I} {p q : Cmd I} {d e : Data I} {n : Nat} :
      b (view d) = true → Exec p d e n → Exec (.branch b p q) d e (n+1)
  | no {b : Test I} {p q : Cmd I} {d e : Data I} {n : Nat} :
      b (view d) = false → Exec q d e n → Exec (.branch b p q) d e (n+1)
  | done {b : Test I} {p : Cmd I} {d : Data I} :
      b (view d) = false → Exec (.loop b p) d d 1
  | more {b : Test I} {p : Cmd I} {d u e : Data I} {n m : Nat} :
      b (view d) = true → Exec p d u n → Exec (.loop b p) u e m →
      Exec (.loop b p) d e (n+m+1)

def Within (p : Cmd I) (d e : Data I) (k : Nat) : Prop := ∃ n, Exec p d e n ∧ n ≤ k

theorem Within.weaken {p : Cmd I} {d e : Data I} {k l : Nat}
    (h : Within p d e k) (hk : k ≤ l) : Within p d e l := by
  obtain ⟨n,ex,b⟩ := h
  exact ⟨n,ex,Nat.le_trans b hk⟩

theorem Within.seq {p q : Cmd I} {d u e : Data I} {k l : Nat}
    (h : Within p d u k) (g : Within q u e l) : Within (.seq p q) d e (k+l+1) := by
  obtain ⟨n,hn,s⟩ := h
  obtain ⟨m,hm,t⟩ := g
  exact ⟨_,.seq hn hm,by omega⟩

theorem Exec.within {p : Cmd I} {d e : Data I} {k : Nat}
    (h : Exec p d e k) : Within p d e k := ⟨k,h,Nat.le_refl _⟩

namespace Cmd
abbrev Code (I : Type) := List (Cmd I)

def dispatch : Code I → View I → Code I × (I → Op)
  | [],_ => ([],fun _ => .keep)
  | .act f::r,v => (r,f v)
  | .seq p q::r,_ => (p::q::r,fun _ => .keep)
  | .branch b p q::r,v => ((if b v then p else q)::r,fun _ => .keep)
  | .loop b p::r,v => (if b v then p::.loop b p::r else r,fun _ => .keep)

/-- All possible nonterminal continuations of p, followed by r. -/
def sites : Cmd I → Code I → List (Code I)
  | .act f,r => [.act f::r]
  | .seq p q,r => (.seq p q::r)::(sites p (q::r) ++ sites q r)
  | .branch b p q,r => (.branch b p q::r)::(sites p r ++ sites q r)
  | .loop b p,r => (.loop b p::r)::sites p (.loop b p::r)

theorem start_mem (p : Cmd I) (r : Code I) : p::r ∈ sites p r := by
  cases p <;> exact .head _

theorem split_mem {a : A} {l r : List A} (h : a ∈ l ++ r) : a ∈ l ∨ a ∈ r := by
  induction l with
  | nil => exact .inr h
  | cons b l ih =>
    rw [List.cons_append,List.mem_cons] at h
    exact h.elim (fun e => .inl (List.mem_cons.mpr (.inl e)))
      (fun t => (ih t).imp (List.Mem.tail _) id)

theorem closed (p : Cmd I) (r l : Code I) (h : l ∈ sites p r) (v : View I) :
    (dispatch l v).1 ∈ sites p r ∨ (dispatch l v).1 = r := by
  induction p generalizing r with
  | act f =>
    rw [sites,List.mem_cons] at h
    rcases h with e|e
    · subst l; exact .inr rfl
    · cases e
  | seq p q hp hq =>
    rw [sites,List.mem_cons] at h
    rcases h with e|e
    · subst l
      exact .inl (.tail _ (List.mem_append_of_mem_left _ (start_mem p _)))
    · rcases split_mem e with u|u
      · rcases hp _ u with m|m
        · exact .inl (.tail _ (List.mem_append_of_mem_left _ m))
        · rw [m];exact .inl (.tail _ (List.mem_append_of_mem_right _ (start_mem q _)))
      · exact (hq _ u).imp (fun m => .tail _ (List.mem_append_of_mem_right _ m)) id
  | branch b p q hp hq =>
    rw [sites,List.mem_cons] at h
    rcases h with e|e
    · subst l
      simp only [dispatch]
      split
      · exact .inl (.tail _ (List.mem_append_of_mem_left _ (start_mem p _)))
      · exact .inl (.tail _ (List.mem_append_of_mem_right _ (start_mem q _)))
    · rcases split_mem e with u|u
      · exact (hp _ u).imp (fun m => .tail _ (List.mem_append_of_mem_left _ m)) id
      · exact (hq _ u).imp (fun m => .tail _ (List.mem_append_of_mem_right _ m)) id
  | loop b p hp =>
    rw [sites,List.mem_cons] at h
    rcases h with e|e
    · subst l
      simp only [dispatch]
      split
      · exact .inl (.tail _ (start_mem p _))
      · exact .inr rfl
    · rcases hp _ e with m|m
      · exact .inl (.tail _ m)
      · rw [m];exact .inl (.head _)

def members : (xs : List A) → Enum {x // x ∈ xs}
  | [] => ⟨[],by rintro ⟨x,h⟩;cases h⟩
  | a::xs =>
    let f := fun y : {x // x ∈ xs} => (⟨y.val,List.Mem.tail a y.property⟩ :
      {x // x ∈ a::xs})
    ⟨⟨a,.head _⟩::(members xs).vals.map f,by
      rintro ⟨x,h⟩
      rcases List.mem_cons.mp h with e|e
      · subst x;exact .head _
      · exact .tail _ (List.mem_map.mpr ⟨⟨x,e⟩,(members xs).all _,rfl⟩)⟩

def PC (p : Cmd I) := {l // l ∈ ([] : Code I)::sites p []}

instance pcs (p : Cmd I) : Enum p.PC := members _

def entry (p : Cmd I) : p.PC := ⟨[p],.tail _ (start_mem _ _)⟩
def exit (p : Cmd I) : p.PC := ⟨[],.head _⟩

theorem pc_step (p : Cmd I) (q : p.PC) (v : View I) :
    (dispatch q.val v).1 ∈ ([] : Code I)::sites p [] := by
  obtain ⟨l,h⟩ := q
  rcases List.mem_cons.mp h with e|e
  · subst l;exact .head _
  · exact List.mem_cons.mpr (Or.symm (closed p [] l e v))

def raw (x : Code I × Data I) : Code I × Data I :=
  let f := dispatch x.1 (view x.2)
  (f.1,update f.2 x.2)

theorem update_id (d : Data I) : update (fun _ => .keep) d = d := rfl

theorem run_raw {p : Cmd I} {d e : Data I} {n : Nat} (h : Exec p d e n) (r : Code I) :
    iter raw n (p::r,d) = (r,e) := by
  induction h generalizing r with
  | act => rfl
  | seq _ _ hp hq => rw [iter,iter_add];exact (congrArg (iter raw _) (hp _)).trans (hq _)
  | yes b _ ih =>
    rw [iter]
    simp only [raw,dispatch,b,if_true,update_id]
    exact ih r
  | no b _ ih =>
    rw [iter]
    simp only [raw,dispatch,b,Bool.false_eq_true,if_false,update_id]
    exact ih r
  | done b => simp only [iter,raw,dispatch,b,Bool.false_eq_true,if_false,update_id]
  | more b _ _ hp hq =>
    rw [iter,iter_add]
    simp only [raw,dispatch,b,if_true,update_id]
    rw [hp,hq]

variable [Enum I] (p : Cmd I)

def stack : Stacks I p.PC where
  halt := fun q => q.val.isEmpty
  delta := fun q v => (⟨(dispatch q.val v).1,pc_step p q v⟩,(dispatch q.val v).2)

def forget (x : p.PC × Data I) : Code I × Data I := (x.1.val,x.2)

theorem forget_step (x : p.PC × Data I) :
    p.forget (p.stack.step x) = raw (p.forget x) := by
  obtain ⟨⟨l,_⟩,d⟩ := x
  cases l <;> rfl

theorem forget_iter (x : p.PC × Data I) (n : Nat) :
    p.forget (iter p.stack.step n x) = iter raw n (p.forget x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter,ih,forget_step,iter]

theorem correct {d e : Data I} {n : Nat} (h : Exec p d e n) :
    iter p.stack.step n (p.entry,d) = (p.exit,e) := by
  have z := (forget_iter p (p.entry,d) n).trans (run_raw h [])
  have h₁ := congrArg Prod.fst z
  have h₂ := congrArg Prod.snd z
  exact Prod.ext (Subtype.eq h₁) h₂

variable [DecidableEq I]

def machine := p.stack.compile

theorem to_tm {d e : Data I} {n : Nat} (h : Exec p d e n) :
    iter p.machine.step (2*n) (Stacks.lift (p.entry,d)) = Stacks.lift (p.exit,e) := by
  rw [machine,Stacks.simulation,p.correct h]

theorem terminal (e : Data I) : p.machine.halt (Stacks.lift (p.exit,e)).1 = true := rfl

theorem bounded {d e : Data I} {k : Nat} (h : Within p d e k) :
    iter p.machine.step (2*k) (Stacks.lift (p.entry,d)) = Stacks.lift (p.exit,e) := by
  obtain ⟨n,ex,le⟩ := h
  rw [show 2*k = 2*n + (2*k-2*n) by omega,iter_add,p.to_tm ex]
  exact iter_fixed _ _ rfl _

end Cmd
end Foundations.Machine
