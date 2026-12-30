import Breakpoint
set_option autoImplicit false
namespace Foundations.Breakpoint
open Tableau
variable {S : Type}

/-- A finite graph with two independent recurring requirements, such as
    a green root pointer and an empty set of pending states. -/
structure Search (S : Type) where
  start : S → Prop
  edge : S → S → Prop
  first : S → Prop
  second : S → Prop

theorem distinct_bound (xs : List S) (p : Nat → S) (n : Nat)
    (mem : ∀ i, i<n → p i ∈ xs)
    (inj : ∀ i j, i<j → j<n → p i ≠ p j) : n ≤ xs.length := by
  induction xs generalizing p n with
  | nil =>
    by_cases h : 0<n
    · exact False.elim (List.not_mem_nil _ (mem 0 h))
    exact Nat.le_of_not_lt h
  | cons x xs ih =>
    rw [List.length_cons]
    by_cases e : ∃ j, j<n ∧ p j=x
    · obtain ⟨j,l,rfl⟩ := e
      let s := fun i => if i<j then i else i+1
      have bound (i : Nat) (h : i<n-1) : s i<n := by dsimp only [s];split <;> omega
      have strict (i k : Nat) (h : i<k) : s i<s k := by dsimp only [s];split <;> split <;> omega
      have a (i : Nat) (h : i<n-1) : p (s i) ∈ xs := by
        apply (List.mem_cons.mp (mem (s i) (bound _ h))).resolve_left
        by_cases b : i<j
        · exact inj _ _ (by dsimp only [s];rw [if_pos b];exact b) l
        · exact Ne.symm (inj _ _ (by dsimp only [s];rw [if_neg b];omega) (bound _ h))
      have z := ih (fun i => p (s i)) (n-1) a (fun i k u v =>
        inj (s i) (s k) (strict _ _ u) (bound _ v))
      omega
    · have a (i : Nat) (h : i<n) : p i ∈ xs :=
        (List.mem_cons.mp (mem i h)).resolve_left (fun z => e ⟨i,h,z⟩)
      exact Nat.le_succ_of_le (ih p n a inj)

theorem recurring [Enum S] (p : Nat → S) (P : S → Prop)
    (r : ∀ n, ∃ i, n ≤ i ∧ P (p i)) :
    ∃ a, P a ∧ ∀ n, ∃ i, n ≤ i ∧ p i=a := by
  apply Classical.byContradiction
  intro no
  have bound (a : S) : ∃ n, P a → ∀ i, n ≤ i → p i≠a := by
    by_cases h : P a
    · apply Classical.byContradiction
      intro u
      apply no
      refine ⟨a,h,fun n => ?_⟩
      apply Classical.byContradiction
      intro g
      exact u ⟨n,fun _ i l e => g ⟨i,l,e⟩⟩
    exact ⟨0,fun z => False.elim (h z)⟩
  obtain ⟨m,d⟩ := finite_max (fun a => Classical.choose (bound a))
  obtain ⟨j,b,w⟩ := r m
  exact Classical.choose_spec (bound (p j)) w j (Nat.le_trans (d _) b) rfl

namespace Search
variable (G : Search S)

def Accept := ∃ p : Nat → S, G.start (p 0) ∧ (∀ i, G.edge (p i) (p (i+1))) ∧
  (∀ k, ∃ i, k ≤ i ∧ G.first (p i)) ∧ (∀ k, ∃ i, k ≤ i ∧ G.second (p i))

def Segment (p : Nat → S) (n : Nat) := ∀ i, i<n → G.edge (p i) (p (i+1))
def Walk (x y : S) (n : Nat) := ∃ p, p 0=x ∧ p n=y ∧ G.Segment p n

def glue (p : Nat → S) (n : Nat) (q : Nat → S) :=
  fun i => if i<n then p i else q (i-n)

theorem before {p q : Nat → S} {n : Nat} (e : p n=q 0) (i : Nat) (u : i ≤ n) :
    glue p n q i=p i := by
  unfold glue
  split
  · rfl
  · rw [show i=n by omega,Nat.sub_self,e]

theorem after (p q : Nat → S) (n i : Nat) (b : n ≤ i) : glue p n q i=q (i-n) :=
  if_neg (Nat.not_lt_of_ge b)

theorem joined {p q : Nat → S} {n m : Nat} (a : G.Segment p n) (b : G.Segment q m)
    (e : p n=q 0) : G.Segment (glue p n q) (n+m) := by
  intro i u
  by_cases l : i<n
  · rw [before e i (by omega),before e (i+1) l]
    exact a i l
  · rw [after _ _ _ _ (by omega),after _ _ _ _ (by omega),show i+1-n=i-n+1 by omega]
    exact b _ (by omega)

theorem shortest {x y : S} {n : Nat} (h : G.Walk x y n)
    (min : ∀ k, G.Walk x y k → n ≤ k) (xs : List S) (cover : ∀ a, a ∈ xs) :
    n ≤ xs.length := by
  obtain ⟨p,e,b,g⟩ := h
  apply distinct_bound xs p n (fun _ _ => cover _)
  intro i j l u s
  let q := fun k => p (j+k)
  have z : p i=q 0 := s
  have a : G.Segment p i := fun k d => g k (by omega)
  have d : G.Segment q (n-j) := fun k v => g (j+k) (by omega)
  have bad : n ≤ i+(n-j) := by
    apply min
    refine ⟨_,(before z 0 (Nat.zero_le _)).trans e,?_,G.joined a d z⟩
    rw [after _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    dsimp only [q]
    rw [Nat.add_sub_of_le (Nat.le_of_lt u),b]
  omega

variable [Enum S]

def Short (x y : S) := ∃ n, n ≤ (Enum.vals (A:=S)).length ∧ G.Walk x y n

theorem short (p : Nat → S) (s : ∀ i, G.edge (p i) (p (i+1))) (i j : Nat)
    (l : i ≤ j) : G.Short (p i) (p j) := by
  have u : G.Walk (p i) (p j) (j-i) :=
    ⟨fun k => p (i+k),rfl,congrArg p (Nat.add_sub_of_le l),fun k _ => s (i+k)⟩
  obtain ⟨n,e,g⟩ := least (G.Walk (p i) (p j)) ⟨_,u⟩
  exact ⟨n,G.shortest e g _ Enum.all,e⟩

/-- The last part contains an explicit edge, also when the two marked
    states coincide. This prevents a path of length zero acting as a loop. -/
def Lasso :=
  ∃ s a b c, G.start s ∧ G.first a ∧ G.second b ∧ G.Short s a ∧ G.Short a b ∧
    G.edge b c ∧ G.Short c a

theorem lasso_of_accept (h : G.Accept) : G.Lasso := by
  obtain ⟨p,i,d,r,u⟩ := h
  obtain ⟨a,y,f⟩ := recurring p G.first r
  obtain ⟨j,_,e⟩ := f 0
  obtain ⟨k,l,b⟩ := u j
  obtain ⟨m,z,w⟩ := f (k+1)
  refine ⟨p 0,a,p k,p (k+1),i,y,b,?_,?_,d k,?_⟩
  · rw [← e];exact G.short p d _ _ (Nat.zero_le _)
  · rw [← e];exact G.short p d _ _ l
  · rw [← w];exact G.short p d _ _ z

def loop (p : Nat → S) (n : Nat) := fun i => p (i%n)

theorem looping {p : Nat → S} {n : Nat} (a : G.Segment p n) (l : 0<n) (e : p n=p 0) :
    ∀ i, G.edge (loop p n i) (loop p n (i+1)) := by
  intro i
  have b := Nat.mod_lt i l
  have d := a _ b
  unfold loop
  rw [← Nat.mod_add_mod]
  by_cases u : i%n+1<n
  · rw [Nat.mod_eq_of_lt u]
    exact d
  · have z : i%n+1=n := by omega
    rw [z,e] at d
    rw [z,Nat.mod_self]
    exact d

theorem repeats (q p : Nat → S) (k n i : Nat) (h : i<n) :
    ∀ m, ∃ j, m ≤ j ∧ glue q k (loop p n) j=p i := by
  intro m
  have b := Nat.le_mul_of_pos_left m (by omega : 0<n)
  refine ⟨k+(i+n*m),by omega,?_⟩
  rw [after q _ k _ (by omega),Nat.add_sub_cancel_left,loop,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h]

theorem accept_of_lasso (h : G.Lasso) : G.Accept := by
  obtain ⟨s,a,b,c,i,u,v,⟨k,_,p,p0,p1,z⟩,⟨m,_,q,q0,q1,w⟩,edge,⟨n,_,r,r0,r1,g⟩⟩ := h
  let tail := fun j => if j=0 then b else r (j-1)
  have startTail : tail 0=b := rfl
  have endTail : tail (n+1)=a := by simp [tail,r1]
  have tail_ok : G.Segment tail (n+1) := by
    intro j h
    cases j with
    | zero => simpa [tail,r0] using edge
    | succ j => simpa [tail] using g j (by omega)
  let y := glue q m tail
  have e : q m=tail 0 := q1.trans startTail.symm
  have y0 : y 0=a := (before e 0 (Nat.zero_le _)).trans q0
  have ym : y m=b := (before e m (Nat.le_refl _)).trans q1
  have last : y (m+(n+1))=a := by
    dsimp only [y]
    rw [after _ _ _ _ (by omega),Nat.add_sub_cancel_left,endTail]
  let L := m+(n+1)
  have pos : 0<L := by dsimp only [L];omega
  have body : G.Segment y L := G.joined w tail_ok e
  have cyc := G.looping body pos (last.trans y0.symm)
  have connect : p k=loop y L 0 := by rw [loop,Nat.zero_mod,y0,p1]
  refine ⟨glue p k (loop y L),?_,?_,?_,?_⟩
  · rw [before connect _ (Nat.zero_le _),p0]
    exact i
  · intro d
    exact G.joined z (m:=d+1) (fun j _ => cyc j) connect d (by omega)
  · intro d
    obtain ⟨j,b',s'⟩ := repeats p y k L 0 pos d
    exact ⟨j,b',by rw [s',y0];exact u⟩
  · intro d
    obtain ⟨j,b',s'⟩ := repeats p y k L m (by dsimp only [L];omega) d
    exact ⟨j,b',by rw [s',ym];exact v⟩

theorem criterion : G.Accept ↔ G.Lasso := ⟨G.lasso_of_accept,G.accept_of_lasso⟩

end Search
end Foundations.Breakpoint
