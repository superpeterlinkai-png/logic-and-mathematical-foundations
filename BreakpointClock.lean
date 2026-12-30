import Breakpoint
import TwoTypes
set_option autoImplicit false
namespace Foundations.Breakpoint
open Tableau Recall Recall.BForm Encoding
variable {Q C : Type}

namespace Clock
abbrev Jobs (Q : Type) := List (Q → Prop)
abbrev Index (L : Jobs Q) := Fin (L.length+1)

/-- The last position is an explicit green sentinel. With no jobs the
    clock stays there permanently. -/
def Green (L : Jobs Q) (i : Index L) := i.val = L.length

def Step (L : Jobs Q) (q : Q) (i j : Index L) : Prop :=
  (Green L i → j.val=0) ∧
  ∀ b : i.val < L.length, (L.get ⟨i.val,b⟩ q → j.val=i.val+1) ∧
    (¬ L.get ⟨i.val,b⟩ q → j.val=i.val)

def Tracks (L : Jobs Q) (x : Nat → Q) (p : Nat → Index L) (t : Nat) :=
  ∀ n, t ≤ n → Step L (x n) (p n) (p (n+1))

def Repeats (L : Jobs Q) (x : Nat → Q) :=
  ∀ a, a ∈ L → ∀ k, ∃ n, k ≤ n ∧ a (x n)

def Cycles (L : Jobs Q) (p : Nat → Index L) :=
  ∀ k, ∃ n, k ≤ n ∧ Green L (p n)

theorem next (L : Jobs Q) (q : Q) (i : Index L) : ∃ j, Step L q i j := by
  by_cases h : i.val < L.length
  · by_cases e : L.get ⟨i.val,h⟩ q
    · refine ⟨⟨i.val+1,by omega⟩,fun u => False.elim ((Nat.ne_of_lt h) u),?_⟩
      exact fun _ => ⟨fun _ => rfl,fun a => False.elim (a e)⟩
    · refine ⟨i,fun u => False.elim ((Nat.ne_of_lt h) u),?_⟩
      exact fun _ => ⟨fun a => False.elim (e a),fun _ => rfl⟩
  · exact ⟨⟨0,Nat.zero_lt_succ _⟩,fun _ => rfl,fun l => False.elim (h l)⟩

theorem start (L : Jobs Q) (x : Nat → Q) (t : Nat) (i : Index L) :
    ∃ p, p t=i ∧ Tracks L x p t := by
  let f : Policy (Index L) := fun n j => Classical.choose (next L (x n) j)
  refine ⟨Layers.follow f t i,Layers.begin_follow ..,?_⟩
  intro n h
  rw [Layers.step_follow f t i n h]
  exact Classical.choose_spec (next L (x n) _)

variable {L : Jobs Q} {x : Nat → Q} {p : Nat → Index L} {t : Nat}

theorem cross (h : Tracks L x p t) (i : Fin L.length)
    (n m : Nat) (tn : t ≤ n) (l : n ≤ m) (a : (p n).val ≤ i.val)
    (b : i.val < (p m).val) :
    ∃ j, n ≤ j ∧ L.get i (x j) := by
  induction l with
  | refl => omega
  | @step k nk ih =>
    change i.val < (p (k+1)).val at b
    by_cases u : i.val < (p k).val
    · exact ih u
    have y : (p k).val < L.length := by omega
    have r := (h k (Nat.le_trans tn nk)).2 y
    by_cases ok : L.get ⟨(p k).val,y⟩ (x k)
    · have z := r.1 ok
      have e : i=⟨(p k).val,y⟩ := Fin.ext (show i.val=(p k).val by omega)
      exact ⟨k,nk,by rw [e];exact ok⟩
    · have z := r.2 ok
      omega

theorem repeats (h : Tracks L x p t) (r : Cycles L p) : Repeats L x := by
  intro a ha k
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨n,d,e⟩ := r (t+k)
  have z := (h n (by omega)).1 e
  obtain ⟨m,b,y⟩ := r (n+1)
  have u : (p m).val=L.length := y
  obtain ⟨j,l,v⟩ := cross h i (n+1) m (by omega) b (by omega) (by omega)
  exact ⟨j,by omega,v⟩

theorem cycles (h : Tracks L x p t) (r : Repeats L x) : Cycles L p := by
  intro k
  apply Classical.byContradiction
  intro bad
  have lt (j : Nat) (l : t+k ≤ j) : (p j).val < L.length := by
    have e : (p j).val ≠ L.length := fun g => bad ⟨j,by omega,g⟩
    have b := (p j).isLt
    omega
  have mono (i j : Nat) (b : t+k ≤ i) (l : i ≤ j) : (p i).val ≤ (p j).val := by
    induction l with
    | refl => exact Nat.le_refl _
    | @step j u ih =>
      have e := (h j (Nat.le_trans (Nat.le_add_right t k) (Nat.le_trans b u))).2
        (lt j (Nat.le_trans b u))
      by_cases a : L.get ⟨(p j).val,lt j (Nat.le_trans b u)⟩ (x j)
      · rw [e.1 a];exact Nat.le_succ_of_le ih
      · rw [e.2 a];exact ih
  have attained (i : Nat) (b : i ≤ L.length) : ∃ n, t+k ≤ n ∧ i ≤ (p n).val := by
    induction i with
    | zero => exact ⟨t+k,Nat.le_refl _,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨n,u,z⟩ := ih (by omega)
      let a : Fin L.length := ⟨i,b⟩
      obtain ⟨j,l,d⟩ := r (L.get a) (List.mem_iff_get.mpr ⟨a,rfl⟩) n
      have w := Nat.le_trans u l
      have g := Nat.le_trans z (mono n j u l)
      by_cases f : i=(p j).val
      · have e : a=⟨(p j).val,lt j w⟩ := Fin.ext f
        rw [e] at d
        have s := ((h j (by omega)).2 (lt j w)).1 d
        exact ⟨j+1,by omega,by omega⟩
      · exact ⟨j,w,by omega⟩
  obtain ⟨n,z,u⟩ := attained L.length (Nat.le_refl _)
  exact Nat.not_lt_of_ge u (lt _ z)

theorem equivalent (h : Tracks L x p t) : Repeats L x ↔ Cycles L p :=
  ⟨cycles h,repeats h⟩

theorem append (a b : Jobs Q) (x : Nat → Q) :
    Repeats (a++b) x ↔ Repeats a x ∧ Repeats b x := by
  constructor
  · exact fun g => ⟨fun e h => g e (List.mem_append_of_mem_left _ h),
      fun e h => g e (List.mem_append_of_mem_right _ h)⟩
  · rintro ⟨l,r⟩ e h
    have z (c : Jobs Q) : e ∈ c++b ↔ e ∈ c ∨ e ∈ b := by
      induction c <;> simp [*,or_assoc]
    exact ((z a).mp h).elim (l e) (r e)

theorem cons (a : Q → Prop) (L : Jobs Q) (x : Nat → Q) :
    Repeats (a::L) x ↔ Repeats L x ∧ ∀ k, ∃ n, k≤n ∧ a (x n) := by
  constructor
  · exact fun g => ⟨fun e b => g e (.tail _ b),g a (.head _)⟩
  · rintro ⟨l,r⟩ e h
    rcases List.mem_cons.mp h with rfl|h
    · exact r
    exact l e h

end Clock
end Foundations.Breakpoint

namespace Foundations.Layers.Graph
open Tableau Recall Recall.BForm Encoding Breakpoint.Clock
variable {Q C : Type} (G : Graph C Q)

/-- One job per syntactic occurrence of strong until. -/
def jobs : BForm → Jobs Q
  | .atom _ => []
  | .neg a | .next a | .box a => jobs a
  | .conj a b => jobs a ++ jobs b
  | .untilF b a =>
    (fun q => ¬G.lab q (untilF b a) ∨ G.lab q b) :: (jobs b ++ jobs a)

theorem jobs_size (a : BForm) : (G.jobs a).length ≤ nodes a := by
  induction a <;> simp only [jobs,nodes,List.length_nil,List.length_cons,List.length_append] <;> omega

theorem fair_jobs (x : Nat → Q) (a : BForm) : G.Fair x a ↔ Repeats (G.jobs a) x := by
  induction a with
  | atom _ => simp [jobs,Repeats,Fair]
  | neg _ ih | next _ ih | box _ ih => exact ih
  | conj a b i j => rw [jobs,Fair,append,i,j]
  | untilF b a i j => rw [jobs,Fair,cons,append,i,j,and_assoc]

theorem fair_clock (a : BForm) (x : Nat → Q) (p : Nat → Index (G.jobs a)) (t : Nat)
    (h : Tracks (G.jobs a) x p t) : G.Fair x a ↔ Cycles (G.jobs a) p :=
  (G.fair_jobs x a).trans (equivalent h)

abbrev Timed (a : BForm) := Q × Index (G.jobs a)

def watch (a : BForm) (exit : Nat → Q → Prop) : Breakpoint.Layers (G.Timed a) where
  live t q := G.live t q.1
  green _ q := Green (G.jobs a) q.2
  exit t q := exit t q.1
  edge t q p := G.edge t q.1 p.1 ∧ Breakpoint.Clock.Step (G.jobs a) q.1 q.2 p.2

/-- A finite primary prefix can finish by using an already verified
    exit. Its final state's successor in the new component is external. -/
def Finishes (exit : Nat → Q → Prop) (t : Nat) (x : Nat → Q) :=
  ∃ j, t ≤ j ∧ (∀ i, t ≤ i → i < j → G.edge i (x i) (x (i+1)) ∧ G.live (i+1) (x (i+1))) ∧
    exit j (x j)

def ExitCover (a : BForm) (exit : Nat → Q → Prop) :=
  ∀ t q, G.live t q → ∃ x : Nat → Q, x t=q ∧ (G.Finishes exit t x ∨ G.Good a x t)

theorem lift_forever (a : BForm) (exit : Nat → Q → Prop) (x : Nat → Q) (t : Nat)
    (i : Index (G.jobs a)) (e : G.Good a x t) :
    ∃ y : Nat → G.Timed a, y t=(x t,i) ∧ (G.watch a exit).Forever y t := by
  obtain ⟨p,h,r⟩ := start (G.jobs a) x t i
  exact ⟨fun n => (x n,p n),congrArg (Prod.mk (x t)) h,fun k b =>
    ⟨⟨(e.1 k b).2,r k b⟩,(e.1 (k+1) (by omega)).1⟩,(G.fair_clock a x p t r).mp e.2⟩

theorem drop_forever (a : BForm) (exit : Nat → Q → Prop) (y : Nat → G.Timed a) (t : Nat)
    (l : G.live t (y t).1) (h : (G.watch a exit).Forever y t) :
    G.Good a (fun n => (y n).1) t := by
  have k : Tracks (G.jobs a) (fun n => (y n).1) (fun n => (y n).2) t :=
    fun n b => (h.1 n b).1.2
  refine ⟨?_,(G.fair_clock a _ _ _ k).mpr h.2⟩
  intro n b
  refine ⟨?_,(h.1 n b).1.1⟩
  by_cases e : t=n
  · subst n
    exact l
  · have u := (h.1 (n-1) (by omega)).2
    rw [show n-1+1=n by omega] at u
    exact u

theorem watch_iff (a : BForm) (exit : Nat → Q → Prop) :
    (G.watch a exit).AllFair ↔ G.ExitCover a exit := by
  constructor
  · intro all t q h
    obtain ⟨y,k,g⟩ := all t (q,Fin.last _) h
    refine ⟨fun n => (y n).1,congrArg Prod.fst k,?_⟩
    rcases g with ⟨j,b,l,e⟩|g
    · exact .inl ⟨j,b,fun n u v => ⟨(l n u v).1.1,(l n u v).2⟩,e⟩
    · exact .inr (G.drop_forever a exit y t (by rw [k];exact h) g)
  · rintro cover t ⟨q,i⟩ h
    obtain ⟨x,rfl,e|e⟩ := cover t q h
    · obtain ⟨j,b,d,g⟩ := e
      obtain ⟨p,z,r⟩ := start (G.jobs a) x t i
      exact ⟨fun n => (x n,p n),congrArg (Prod.mk (x t)) z,.inl ⟨j,b,fun n u v =>
        ⟨⟨(d n u v).1,r n u⟩,(d n u v).2⟩,g⟩⟩
    · obtain ⟨y,z,h⟩ := G.lift_forever a exit x t i e
      exact ⟨y,z,.inr h⟩

theorem root_clock (a : BForm) (exit : Nat → Q → Prop) (q : Q) (h : G.live 0 q)
    (i : Index (G.jobs a)) :
    (∃ x : Nat → Q, x 0=q ∧ G.Good a x 0) ↔
      ∃ y : Nat → G.Timed a, y 0=(q,i) ∧ (G.watch a exit).Forever y 0 := by
  constructor
  · rintro ⟨x,rfl,e⟩
    exact G.lift_forever a exit x 0 i e
  · rintro ⟨y,e,u⟩
    exact ⟨fun n => (y n).1,congrArg Prod.fst e,G.drop_forever a exit y 0 (by rw [e];exact h) u⟩

theorem exit_criterion [Enum Q] (a : BForm) (exit : Nat → Q → Prop) :
    G.ExitCover a exit ↔ (G.watch a exit).Total ∧ ∃ O, (G.watch a exit).Round O :=
  (G.watch_iff a exit).symm.trans (G.watch a exit).criterion

theorem cover_criterion [Enum Q] (a : BForm) :
    G.Cover a ↔ (G.watch a (fun _ _ => False)).Total ∧
      ∃ O, (G.watch a (fun _ _ => False)).Round O := by
  rw [← exit_criterion]
  constructor
  · intro c n q h
    obtain ⟨x,u,z⟩ := c n q h
    exact ⟨x,z,.inr u⟩
  · intro c n q h
    obtain ⟨x,z,e|e⟩ := c n q h
    · obtain ⟨_,_,_,u⟩ := e
      exact False.elim u
    · exact ⟨x,e,z⟩

end Foundations.Layers.Graph
