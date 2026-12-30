import CellCmd

set_option autoImplicit false
namespace Foundations.Machine
open Single Tableau
variable {A I : Type} {f : A → A} {P : A → Prop} {x : A} {m n N : Nat}

/-- The observation holds at all times from zero through n inclusive. -/
def Along (f : A → A) (P : A → Prop) (x : A) (n : Nat) : Prop :=
  ∀ j, j ≤ n → P (iter f j x)

theorem Along.start (a : Along f P x n) : P x := a 0 (Nat.zero_le _)
theorem Along.finish (a : Along f P x n) : P (iter f n x) := a n (Nat.le_refl _)

theorem along_zero : Along f P x 0 ↔ P x := by
  refine ⟨Along.start,?_⟩
  intro a i h
  rw [Nat.eq_zero_of_le_zero h]
  exact a

theorem along_succ : Along f P x (n+1) ↔ P x ∧ Along f P (f x) n := by
  refine ⟨fun a => ⟨a.start,fun j h => a (j+1) (Nat.succ_le_succ h)⟩,?_⟩
  rintro ⟨a,b⟩ i h
  cases i with
  | zero => exact a
  | succ i => exact b i (Nat.le_of_succ_le_succ h)

theorem along_add : Along f P x (m+n) ↔
    Along f P x m ∧ Along f P (iter f m x) n := by
  constructor
  · intro a
    refine ⟨fun j h => a j (by omega),?_⟩
    intro j h
    rw [← iter_add]
    exact a _ (by omega)
  · rintro ⟨a,b⟩ i h
    by_cases z : i ≤ m
    · exact a i z
    · have e := b (i-m) (by omega)
      rw [← iter_add,Nat.add_sub_of_le (by omega : m≤i)] at e
      exact e

namespace Cmd
variable {p q : Cmd I} {d e u : Data I} {b : Test I}

def Bounded (p : Cmd I) (r : Code I) (d : Data I) (n N : Nat) :=
  Along raw (fun x => Fits x.2 N) (p::r,d) n

theorem seq_bound (r : Code I) (h : Exec p d u n) :
    Bounded (.seq p q) r d (n+m+1) N ↔
      Bounded p (q::r) d n N ∧ Bounded q r u m N := by
  rw [Bounded,along_succ]
  change Fits d N ∧ Along raw (fun x => Fits x.2 N) (p::q::r,d) (n+m) ↔ _
  rw [along_add,run_raw h]
  exact ⟨fun z => z.2,fun z => ⟨z.1 0 (Nat.zero_le _),z⟩⟩

theorem more_bound (r : Code I) (g : b (view d) = true) (h : Exec p d u n) :
    Bounded (.loop b p) r d (n+m+1) N ↔
      Bounded p (.loop b p::r) d n N ∧ Bounded (.loop b p) r u m N := by
  rw [Bounded,along_succ]
  have start : raw (.loop b p::r,d) = (p::.loop b p::r,d) := by
    simp only [raw,dispatch,g,if_true,update_id]
  rw [start,along_add,run_raw h]
  exact ⟨fun z => z.2,fun z => ⟨z.1 0 (Nat.zero_le _),z⟩⟩

theorem yes_bound (r : Code I) (g : b (view d) = true) :
    Bounded (.branch b p q) r d (n+1) N ↔ Bounded p r d n N := by
  rw [Bounded,along_succ]
  have start : raw (.branch b p q::r,d) = (p::r,d) := by
    simp only [raw,dispatch,g,if_true,update_id]
  rw [start]
  exact ⟨fun z => z.2,fun z => ⟨z 0 (Nat.zero_le _),z⟩⟩

theorem no_bound (r : Code I) (g : b (view d) = false) :
    Bounded (.branch b p q) r d (n+1) N ↔ Bounded q r d n N := by
  rw [Bounded,along_succ]
  have start : raw (.branch b p q::r,d) = (q::r,d) := by
    simp only [raw,dispatch,g,Bool.false_eq_true,if_false,update_id]
  rw [start]
  exact ⟨fun z => z.2,fun z => ⟨z 0 (Nat.zero_le _),z⟩⟩

end Cmd

variable {p : Cmd I} {d e : Data I}

/-- A structural space derivation bounds every intermediate stack tuple of
    the compiled interpreter. The continuation need not itself terminate. -/
theorem Space.trace (a : Space p d e N) :
    ∃ n, Exec p d e n ∧ ∀ r, Cmd.Bounded p r d n N := by
  induction a with
  | act f d h z =>
    exact ⟨_,.act f d,fun _ => along_succ.mpr ⟨h,along_zero.mpr z⟩⟩
  | seq _ _ x y =>
    obtain ⟨_,a,h⟩ := x
    obtain ⟨_,z,w⟩ := y
    exact ⟨_,.seq a z,fun r => (Cmd.seq_bound r a).mpr ⟨h _,w _⟩⟩
  | yes g _ x =>
    obtain ⟨_,a,h⟩ := x
    exact ⟨_,.yes g a,fun r => (Cmd.yes_bound r g).mpr (h r)⟩
  | no g _ x =>
    obtain ⟨_,a,h⟩ := x
    exact ⟨_,.no g a,fun r => (Cmd.no_bound r g).mpr (h r)⟩
  | done g h => exact ⟨_,.done g,fun _ => along_succ.mpr ⟨h,along_zero.mpr h⟩⟩
  | more g _ _ x y =>
    obtain ⟨_,a,h⟩ := x
    obtain ⟨_,z,w⟩ := y
    exact ⟨_,.more g a z,fun r => (Cmd.more_bound r g a).mpr ⟨h _,w _⟩⟩

theorem Exec.space_of_trace (a : Exec p d e n) (r : Cmd.Code I) (t : Cmd.Bounded p r d n N) :
    Space p d e N := by
  induction a generalizing r with
  | act f d => exact .act f d (t 0 (Nat.zero_le _)) (t 1 (Nat.le_refl _))
  | seq a _ x y =>
    obtain ⟨h,w⟩ := (Cmd.seq_bound r a).mp t
    exact .seq (x _ h) (y _ w)
  | yes g _ x => exact .yes g (x _ ((Cmd.yes_bound r g).mp t))
  | no g _ x => exact .no g (x _ ((Cmd.no_bound r g).mp t))
  | done g => exact .done g (t 0 (Nat.zero_le _))
  | more g a _ x y =>
    obtain ⟨h,w⟩ := (Cmd.more_bound r g a).mp t
    exact .more g (x _ h) (y _ w)

variable [Enum I]

/-- The finite control forgets to exactly the continuation semantics.
    In particular, bounding only the initial and final data is insufficient. -/
theorem stack_space_iff : Space p d e N ↔
    ∃ n, Exec p d e n ∧ ∀ j, j ≤ n → Fits (iter p.stack.step j (p.entry,d)).2 N := by
  have eq (j : Nat) :
      (iter p.stack.step j (p.entry,d)).2 = (iter Cmd.raw j ([p],d)).2 :=
    congrArg Prod.snd (p.forget_iter (p.entry,d) j)
  constructor
  · intro a
    obtain ⟨k,h,w⟩ := a.trace
    exact ⟨k,h,fun j l => by rw [eq];exact w [] j l⟩
  · rintro ⟨k,h,w⟩
    refine h.space_of_trace [] ?_
    intro j l
    have a := w j l
    rw [eq] at a
    exact a

theorem Space.stack_run (a : Space p d e N) :
    ∃ n, iter p.stack.step n (p.entry,d) = (p.exit,e) ∧
      ∀ j, j ≤ n → Fits (iter p.stack.step j (p.entry,d)).2 N := by
  obtain ⟨k,h,w⟩ := stack_space_iff.mp a
  exact ⟨k,p.correct h,w⟩

end Foundations.Machine
