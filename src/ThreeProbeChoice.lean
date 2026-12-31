import ThreeProbeBase
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.ThreeProbe
open Recall Recall.BForm FibExt FoundationsCheck Layers Classical
variable {H : Type} {s : Slice H} {h x : H} {k n i : Nat}

abbrev Tests (H : Type) := List (BForm × Val H)

def Knows (l : Tests H) (v : Val H) (f : BForm) :=
  ∀ a, a ∈ parts f → (a,v) ∈ l

theorem inventory {P : List BForm} (u : Pass s h P) :
    ∃ l : Tests H, ∀ f ∈ P, ∃ v, dst s v f 0 h ∧ Knows l v f := by
  induction P with
  | nil => exact ⟨[],fun _ b => by cases b⟩
  | cons f p ih =>
    obtain ⟨v,e⟩ := u f (.head _)
    obtain ⟨l,b⟩ := ih (fun g r => u g (.tail _ r))
    refine ⟨((parts f).map (fun a => (a,v))) ++ l,fun g d => ?_⟩
    cases d with
    | head => exact ⟨v,e,fun a r => List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨a,r,rfl⟩)⟩
    | tail _ r =>
      obtain ⟨w,z,c⟩ := b g r
      exact ⟨w,z,fun a p => List.mem_append_of_mem_right _ (c a p)⟩

variable (l : Tests H)
/-- Each observation contributes at most one chosen witness at a given stem node. -/
noncomputable def witness (m : Memory s) (h : H) (n : Nat) (p : BForm × Val H) :=
  (FoundationsCheck.pick p.2 m n h (some p.1)).choose

theorem witness_spec (m : Memory s) (h : H) (n : Nat) (p : BForm × Val H) :
    s n h (witness m h n p) ∧
    (dst s p.2 p.1 n (witness m h n p) → dst s p.2 (box p.1) n h) := by
  have u := (FoundationsCheck.pick p.2 m n h (some p.1)).choose_spec
  exact ⟨u.1,u.2.2 _ rfl⟩

/-- Previously chosen witnesses still on the stem at n. Repetitions count. -/
noncomputable def pending (m : Memory s) (h : H) : Nat → List H
  | 0 => []
  | n+1 => (pending m h n ++ l.map (witness m h n)).filter (fun x => decide (s (n+1) h x))

noncomputable def leaving (m : Memory s) (h : H) (n : Nat) :=
  (pending l m h n ++ l.map (witness m h n)).filter (fun x => !(decide (s (n+1) h x)))

theorem pending_mem (m : Memory s) {p : BForm × Val H} (d : p ∈ l)
    (a : i<n) (z : s n h (witness m h i p)) : witness m h i p ∈ pending l m h n := by
  induction a with
  | refl =>
    rw [pending]
    exact List.mem_filter.mpr ⟨List.mem_append_of_mem_right _
      (List.mem_map.mpr ⟨p,d,rfl⟩),decide_eq_true z⟩
  | step _ ih =>
    rw [pending]
    exact List.mem_filter.mpr ⟨List.mem_append_of_mem_left _ (ih (m.back _ _ _ z)),decide_eq_true z⟩

theorem charged (m : Memory s) {p : BForm × Val H} (d : p ∈ l)
    (z : Leaves s h (witness m h i p) n) : witness m h i p ∈ leaving l m h n := by
  have b : i≤n := Nat.le_of_not_lt fun a => z.2 (earlier m (witness_spec m h i p).1 a)
  refine List.mem_filter.mpr ⟨?_,by simp [z.2]⟩
  rcases Nat.eq_or_lt_of_le b with rfl|r
  · exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨p,d,rfl⟩)
  exact List.mem_append_of_mem_left _ (pending_mem l m d r z.1)

theorem partition_length (f : H → Bool) (a : List H) :
    (a.filter f).length + (a.filter fun x => !(f x)).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases z : f x <;> simp only [List.filter_cons,z,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

theorem balance (m : Memory s) (h : H) (n : Nat) :
    (pending l m h (n+1)).length + (leaving l m h n).length =
      (pending l m h n).length + l.length := by
  rw [pending,leaving,partition_length,List.length_append,List.length_map]

theorem sparse (m : Memory s) (h : H) (k : Nat) :
    ∃ n, k≤n ∧ (leaving l m h n).length≤l.length := by
  apply Classical.byContradiction
  intro b
  have a (i : Nat) : (pending l m h (k+i)).length + i ≤ (pending l m h k).length := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have z := balance l m h (k+i)
      have y : ¬ (leaving l m h (k+i)).length≤l.length := fun e => b ⟨_,Nat.le_add_right ..,e⟩
      rw [←Nat.add_assoc k i 1]
      omega
  have q := a ((pending l m h k).length+1)
  omega

/-- At entry, record all tested subformulas, for each of the chosen valuations. -/
abbrev Signature (l : Tests H) := Fin l.length → Bool

noncomputable def signature (s : Slice H) (n : Nat) (x : H) : Signature l :=
  fun j => decide (dst s (l.get j).2 (l.get j).1 (n+1) x)

noncomputable def profile (s : Slice H) (h : H) (n : Nat) : Signature l → Bool :=
  fun q => decide (∃ x, Leaves s h x n ∧ signature l s n x=q)

theorem read_sig {x y : H} {p : BForm × Val H}
    (e : signature l s n x=signature l s k y) (u : p ∈ l) :
    dst s p.2 p.1 (n+1) x ↔ dst s p.2 p.1 (k+1) y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
  have d := Bool.eq_iff_iff.mp (congrFun e i)
  simp only [signature,decide_eq_true_eq] at d
  exact d

theorem matching (e : profile l s h n=profile l s h k) (b : Leaves s h x n) :
    ∃ y, Leaves s h y k ∧ signature l s k y=signature l s n x := by
  have z : profile l s h n (signature l s n x)=true := decide_eq_true ⟨x,b,rfl⟩
  rw [e] at z
  exact of_decide_eq_true z

theorem visit {A : Type} (xs : List A) (f : Nat → A) (P : Nat → Prop)
    (e : ∀ k, ∃ n, k≤n ∧ P n ∧ f n ∈ xs) :
    ∃ y, ∀ k, ∃ n, k≤n ∧ P n ∧ f n=y := by
  induction xs with
  | nil =>
    obtain ⟨_,_,_,u⟩ := e 0
    cases u
  | cons x xs ih =>
    by_cases b : ∀ k, ∃ n, k≤n ∧ P n ∧ f n=x
    · exact ⟨x,b⟩
    have u : ∃ k, ¬ ∃ n, k≤n ∧ P n ∧ f n=x :=
      Classical.byContradiction fun a => b fun k => Classical.byContradiction fun q => a ⟨k,q⟩
    obtain ⟨k,z⟩ := u
    apply ih
    intro j
    obtain ⟨n,d,r,p⟩ := e (k+j)
    exact ⟨n,by omega,r,(List.mem_cons.mp p).resolve_left (fun h => z ⟨n,by omega,r,h⟩)⟩

theorem cut (m : Memory s) (h : H) (b : ∀ k, ∃ u, Bound s h k u) :
    ∃ k n u, k<n ∧ Bound s h k u ∧ u * (l.length+1)<n+1 ∧
      profile l s h k=profile l s h n ∧ (leaving l m h n).length≤l.length := by
  obtain ⟨q,a⟩ := visit Tableau.Enum.vals (profile l s h)
    (fun i => (leaving l m h i).length≤l.length) (fun j => by
      obtain ⟨i,d,r⟩ := sparse l m h j
      exact ⟨i,d,r,Tableau.Enum.all _⟩)
  obtain ⟨k,_,_,e⟩ := a 0
  obtain ⟨u,z⟩ := b k
  obtain ⟨n,g,r,d⟩ := a (k+1+u*(l.length+1))
  exact ⟨k,n,u,Nat.le_trans (Nat.le_add_right ..) g,z,
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left ..) g),e.trans d.symm,r⟩

end Foundations.ThreeProbe