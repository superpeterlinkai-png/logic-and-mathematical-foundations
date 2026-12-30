import Meter
set_option autoImplicit false
namespace Foundations.SearchCost
open Meter Agency Elim Tableau
variable {A J : Type}

structure Graph (A J : Type) where
  xs : List A
  jobs : List J
  equal : A → A → Bit
  same : A → A → Bit
  arc : A → A → Bit
  goal : J → A → Bit
  root : A → Bit

namespace Graph
variable (g : Graph A J)

def mem (p : List A) (x : A) := someB (g.equal x) p
def within (p : List A) (x y : A) :=
  both (g.mem p x) (both (g.mem p y) (g.arc x y))

def extend (p v : List A) : Run (List A) :=
  keep (fun x => either (g.mem v x)
    (someB (fun y => both (g.within p x y) (g.mem v y)) g.xs)) g.xs

def flood (p : List A) (j : J) :=
  repeatN (keep (g.goal j) g.xs) (g.extend p) g.xs.length

def works (p : List A) (x : A) :=
  both (someB (g.within p x) g.xs)
    (allB (fun j => seq (g.flood p j) (fun v => g.mem v x)) g.jobs)

def delete (p : List A) :=
  keep (fun x => allB (fun y => either (inv (g.same x y))
    (both (g.mem p y) (g.works p y))) g.xs) g.xs

def survivors (n : Nat) := repeatN (g.xs,1) g.delete n
def run := seq (g.survivors g.xs.length) (someB g.root)

structure Represents (c : Cells A) (R : A → A → Prop) (P : J → A → Prop)
    (target : A → Prop) : Prop where
  points : ∀ x, x ∈ g.xs
  goals : ∀ j, j ∈ g.jobs
  eq : ∀ x y, (g.equal x y).1=true ↔ x=y
  together : ∀ x y, (g.same x y).1=true ↔ c.same x y
  edge : ∀ x y, (g.arc x y).1=true ↔ R x y
  finish : ∀ j x, (g.goal j x).1=true ↔ P j x
  accept : ∀ x, (g.root x).1=true ↔ target x

section
variable {g} {c : Cells A} {R : A → A → Prop} {P : J → A → Prop} {target : A → Prop}


theorem mem_iff (ok : g.Represents c R P target) (p : List A) (x : A) : (g.mem p x).1=true ↔ x ∈ p := by
  rw [mem,some_iff]
  exact ⟨fun ⟨y,e,a⟩ => ((ok.eq x y).mp a).symm ▸ e,fun e => ⟨x,e,(ok.eq x x).mpr rfl⟩⟩

theorem within_iff (ok : g.Represents c R P target) (p : List A) (x y : A) :
    (g.within p x y).1=true ↔ Within R (fun z => z ∈ p) x y := by
  simp [within,Within,both,mem_iff ok,ok.edge]

theorem flood_iff (ok : g.Represents c R P target) (p : List A) (j : J) (x : A) :
    x ∈ (g.flood p j).1 ↔ Reach (Within R (fun z => z ∈ p)) (P j) x := by
  letI : Enum A := ⟨g.xs,ok.points⟩
  letI : DecidableEq A := Classical.typeDecidableEq A
  letI : DecidableRel (Within R (fun z => z ∈ p)) := fun _ _ => Classical.propDecidable _
  letI : DecidablePred (P j) := fun _ => Classical.propDecidable _
  let W := Within R (fun z => z ∈ p)
  have e : ∀ n y, y ∈ (repeatN (keep (g.goal j) g.xs) (g.extend p) n).1 ↔
      y ∈ Search.grow W (P j) n := by
    intro n
    induction n with
    | zero =>
      intro y
      simp only [repeatN,keep_iff,ok.points,ok.finish,true_and,Search.grow,Search.scan_iff]
    | succ n ih =>
      intro y
      rw [Search.grow_step]
      simp only [repeatN,seq,extend,keep_iff,either,both,Bool.or_eq_true,
        Bool.and_eq_true,some_iff,mem_iff ok,within_iff ok,ok.points,true_and,ih,W]
  exact (e g.xs.length x).trans (Search.grow_exact W (P j) x)

theorem works_iff (ok : g.Represents c R P target) (p : List A) (x : A) :
    (g.works p x).1=true ↔ Works R P (fun z => z ∈ p) x := by
  simp only [works,Works,both,Bool.and_eq_true,some_iff,all_iff,seq,within_iff ok,
    mem_iff ok,flood_iff ok,ok.points,ok.goals,true_and,true_implies]

theorem delete_iff (ok : g.Represents c R P target) (p : List A) (x : A) :
    x ∈ (g.delete p).1 ↔ Prune c R P (fun z => z ∈ p) x := by
  simp only [delete,keep_iff,all_iff,either,inv,both,Bool.or_eq_true,
    Bool.and_eq_true,ok.points,true_and,true_implies,works_iff ok,mem_iff ok,Prune]
  constructor
  · intro h y e
    exact (h y).resolve_left (by rw [(ok.together x y).mpr e];decide)
  · intro h y
    cases e : (g.same x y).1 with
    | false => exact .inl rfl
    | true => exact .inr (h y ((ok.together ..).mp e))

theorem survivors_iff (ok : g.Represents c R P target) (n : Nat) (x : A) : x ∈ (g.survivors n).1 ↔ Stage c R P n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => True.intro,fun _ => ok.points x⟩
  | succ n ih =>
    have eq : (fun z => z ∈ (g.survivors n).1) = Stage c R P n := funext fun z => propext (ih z)
    change x ∈ (g.delete (g.survivors n).1).1 ↔ _
    rw [delete_iff ok,eq];exact Iff.rfl

theorem run_iff (ok : g.Represents c R P target) : g.run.1=true ↔ ∃ x, Stage c R P g.xs.length x ∧ target x := by
  simp only [run,seq,some_iff,survivors_iff ok,ok.accept]

theorem live_iff (ok : g.Represents c R P target) : g.run.1=true ↔ ∃ Q, (∃ x, Q x ∧ target x) ∧
    c.Whole Q ∧ ∀ y, Q y → Works R P Q y := by
  rw [run_iff ok]
  obtain ⟨k,le,fixed⟩ := finite_stop c R P g.xs ok.points
  have h : ∀ x, Stage c R P g.xs.length x → Stage c R P (g.xs.length+1) x := by
    generalize g.xs.length = n at le ⊢
    induction le with
    | refl => exact fixed
    | step _ ih => exact prune_mono _ _ _ ih
  constructor
  · rintro ⟨x,w,b⟩
    obtain ⟨Q,z,u⟩ := (survivor_iff _ _ _ h x).mp w
    exact ⟨Q,⟨x,z,b⟩,u⟩
  · rintro ⟨Q,⟨x,z,b⟩,u⟩
    exact ⟨x,(survivor_iff _ _ _ h x).mpr ⟨Q,z,u⟩,b⟩
end

structure Budget (n : Nat) : Prop where
  large : 2 ≤ n
  count : g.xs.length ≤ n
  tasks : g.jobs.length ≤ n
  eq : ∀ x y, Fits n 16 (g.equal x y)
  same : ∀ x y, Fits n 16 (g.same x y)
  arc : ∀ x y, Fits n 16 (g.arc x y)
  goal : ∀ j x, Fits n 16 (g.goal j x)
  root : ∀ x, Fits n 16 (g.root x)

variable {g} {n : Nat}

theorem mem_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) (x : A) :
    Fits n 19 (g.mem p x) := (scan_le b.large l (b.eq x)).1

theorem within_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) (x y : A) :
    Fits n 23 (g.within p x y) :=
  both_le b.large (widen b.large (by decide : 19 ≤ 21) (mem_bound b p l x))
    (both_le b.large (mem_bound b p l y) (widen b.large (by decide) (b.arc x y)))

theorem extend_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) (v : List A)
    (u : v.length ≤ n) : (g.extend p v).1.length ≤ n ∧ Fits n 33 (g.extend p v) := by
  unfold extend
  refine ⟨Nat.le_trans (keep_length ..) b.count,?_⟩
  refine (scan_le (k:=30) b.large b.count (fun x => either_le b.large
    (widen b.large (by decide : 19 ≤ 28) (mem_bound b v u x)) ?_)).2.2
  exact (scan_le b.large b.count fun y => both_le b.large (within_bound b p l x y)
    (widen b.large (by decide) (mem_bound b v u y))).1

theorem flood_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) (j : J) :
    (g.flood p j).1.length ≤ n ∧ Fits n 37 (g.flood p j) :=
  repeat_le (init:=keep (g.goal j) g.xs) (step:=g.extend p) b.large b.count
    (fun v => v.length ≤ n) (Nat.le_trans (keep_length ..) b.count)
    (widen b.large (by decide : 19 ≤ 33) (scan_le b.large b.count (b.goal j)).2.2)
    (extend_bound b p l)

theorem works_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) (x : A) :
    Fits n 44 (g.works p x) := by
  unfold works
  refine both_le (k:=42) b.large (widen b.large (by decide : 26 ≤ 42)
    (scan_le b.large b.count (within_bound b p l x)).1) ?_
  refine (scan_le (k:=39) b.large b.tasks (fun j => ?_)).2.1
  have a := flood_bound b p l j
  exact seq_le b.large a.2 (widen b.large (by decide) (mem_bound b _ a.1 x))

theorem delete_bound (b : g.Budget n) (p : List A) (l : p.length ≤ n) :
    (g.delete p).1.length ≤ n ∧ Fits n 54 (g.delete p) := by
  unfold delete
  refine ⟨Nat.le_trans (keep_length ..) b.count,?_⟩
  refine (scan_le (k:=51) b.large b.count fun x =>
    (scan_le (k:=48) b.large b.count fun y => ?_).2.1).2.2
  exact either_le b.large (widen b.large (by decide : 18 ≤ 46) (inv_le b.large (b.same x y)))
    (both_le b.large (widen b.large (by decide : 19 ≤ 44) (mem_bound b p l y))
      (works_bound b p l y))

theorem survivors_bound (b : g.Budget n) :
    (g.survivors g.xs.length).1.length ≤ n ∧ Fits n 58 (g.survivors g.xs.length) :=
  repeat_le (init:=(g.xs,1)) (step:=g.delete) b.large b.count (fun p => p.length ≤ n)
    b.count (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.large)) (delete_bound b)

theorem run_bound (b : g.Budget n) : Fits n 60 g.run :=
  seq_le b.large (survivors_bound b).2 (widen b.large (by decide : 19 ≤ 58)
    (scan_le b.large (survivors_bound b).1 b.root).1)
end Graph
end Foundations.SearchCost
