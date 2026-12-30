import CellChecks
import CellTape
import CellHistory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Single
open Tableau Alternation

theorem untouched {Q Γ : Type} (M : Program Q Γ) (x : Word) (t j : Nat)
    (h : ∀ u, u<t → (M.run x u).head≠j) :
    (M.run x t).tape j=(M.initial x).tape j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Program.run,Program.step,if_neg (h t (Nat.lt_succ_self _))]
    exact ih (fun u l => h u (Nat.lt_succ_of_lt l))

/-- The compiled command reads each initial input cell and the first blank
    before it can halt at the origin, including when the word is empty. -/
theorem first_pass {I : Type} [Enum I] [DecidableEq I] (c : Cmd I) (src out : I)
    (x : Word) (t : Nat) (b : Bool) :
    let T := compile c.stack c.entry src out
    First T x t b → (freeze T x t).head=0 → x.length<t ∧
      ∀ j, j≤x.length → (freeze T x j).head=j ∧
        (freeze T x j).tape j=((x.get? j).map T.letter).getD T.blank := by
  intro T h z
  have reads (j : Nat) (l : j≤x.length) : (T.run x j).head=j :=
    visits_input c.stack c.entry src out x rfl j l
  have e : x.length<t := by
    apply Nat.lt_of_not_ge
    intro l
    rw [before_answer _ h.2 (Nat.le_refl _),reads _ l] at z
    subst t
    have no : T.answer (freeze T x 0).state=none := rfl
    exact Option.noConfusion (no.symm.trans h.1)
  refine ⟨e,fun j l => ?_⟩
  rw [before_answer _ h.2 (Nat.le_trans l (Nat.le_of_lt e)),reads _ l]
  refine ⟨rfl,untouched T x j j ?_⟩
  intro u k
  rw [reads _ (Nat.le_trans (Nat.le_of_lt k) l)]
  exact Nat.ne_of_lt k

/-- A single witness joins the alphabet, first pass, space bound and
    full final contents, so these guarantees refer to the same computation. -/
def CleanSpace (L : Language) : Prop :=
  ∃ (Q R : Type) (_ : Enum Q) (_ : Enum R) (_ : DecidableEq Q) (_ : DecidableEq R)
    (T : Program Q (Symbol (Retain.Port Unit R))) (p : Nat → Nat),
    Separate T ∧ IsPoly p ∧ FirstSpace T p L ∧
    T.blank=(false,noneAt) ∧
    (∀ b, T.letter b=(false,fun i => Retain.bank (fun _ => [b]) Retain.zero [] i |>.head?)) ∧
    ∀ x, (∀ i j, 2^(p x.length) ≤ j →
          (freeze T x i).head<j ∧ (freeze T x i).tape j=T.blank) ∧
      ∃ t, x.length<t ∧ First T x t (L x) ∧ (freeze T x t).head=0 ∧
        (∀ j, j≤x.length → (freeze T x j).head=j ∧
          (freeze T x j).tape j=((x.get? j).map T.letter).getD T.blank) ∧
        ∀ j, ((freeze T x t).tape j).1=false ∧
          ((freeze T x t).tape j).2 (.arg ())=x.get? j ∧
          ((freeze T x t).tape j).2 .out=[L x].get? j ∧
          ∀ r, ((freeze T x t).tape j).2 (.pad r)=none

attribute [local instance] Enum.eqDec

theorem CleanSpace.standard {L : Language} (e : CleanSpace L) : StandardSpace L := by
  obtain ⟨Q,R,i,j,u,v,T,p,s,h,b,_⟩ := e
  letI : Enum Unit := ⟨[()],fun _ => .head _⟩
  exact ⟨Q,_,i,inferInstance,u,inferInstance,T,p,s,h,b⟩

end Foundations.Machine.Single

namespace Foundations.Machine.Bounded
open Tableau Alternation Single
attribute [local instance] Enum.eqDec

theorem Bit.tape {L : Language} (h : Bit List.length (fun x : Word => x) L) :
    CleanSpace L := by
  obtain ⟨p,q,poly,w⟩ := K.fixed h
  letI := p.enum
  letI := p.dec
  letI : Enum Unit := ⟨[()],fun _ => .head _⟩
  let T := compile p.code.stack p.code.entry (.arg ()) .out
  have b : FirstSpace T (fun n => q n + 1) L := by
    apply firstSpace_program
    intro x
    exact ⟨Retain.bank (fun _ => x) Retain.zero [L x],(w x).raw,rfl⟩
  refine ⟨_,p.Space,inferInstance,inferInstance,stateEq p.code,inferInstance,T,_,
    compiled_separate ..,.add poly (.const 1),b,rfl,?_,?_⟩
  · intro d
    refine Prod.ext rfl (funext ?_)
    intro i
    cases i with
    | arg u => cases u;rfl
    | _ => rfl
  · intro x
    obtain ⟨t,z,a,e⟩ := (w x).tape
    obtain ⟨lt,f⟩ := first_pass p.code (.arg ()) .out x t (L x) z a
    exact ⟨b.blank_suffix x,t,lt,z,a,f,e⟩

theorem tape_of (h : OnFragment) : CleanSpace language := (algorithm_of h).tape

theorem History.tape_of (h : OnFragment) : CleanSpace History.language :=
  (History.algorithm_of h).tape

end Foundations.Machine.Bounded
