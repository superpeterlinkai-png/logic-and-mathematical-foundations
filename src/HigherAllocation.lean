import HigherStore
/-!
# Finite allocation at a branching node

For k+1 colours and N available positions per child, keep N old entries
and k new entries. An old entry either retains its position on the
zero edge or receives a strictly lower number. While every child still
has space, one child per colour suffices. Once a child is full, fewer
than N+k entries imply that some other child has not been used at all.
-/
set_option autoImplicit false
namespace Foundations.QuadStore
open Classical
variable {H : Type} {k N n : Nat} {e : Nat → Fin (k+1)} {p : Nat → Nat}
  {c : Nat → Fin (k+1)}

def flip (d i : Fin (k+1)) : Fin (k+1) :=
  if i=d then 0 else if i=0 then d else i

theorem twice (d i : Fin (k+1)) : flip d (flip d i)=i := by
  by_cases b : i=d
  · subst i;by_cases a : d=0 <;> simp [flip,a]
  by_cases a : i=0
  · subst i;simp [flip,b]
  simp [flip,a,b]

theorem flip_inj (d i j : Fin (k+1)) (u : flip d i=flip d j) : i=j := by
  have y := congrArg (flip d) u
  rw [twice,twice] at y
  exact y

def Full (N n : Nat) (e : Nat → Fin (k+1)) (p : Nat → Nat) :=
  ∃ d, ∀ i, i<N → ∃ j, j<n ∧ e j=d ∧ p j=i

theorem vacant (b : n<N+k) (q : Full N n e p) :
    ∃ d, ∀ i, i<n → e i≠d := by
  obtain ⟨d,u⟩ := q
  apply Classical.byContradiction
  intro bad
  have all (j : Fin (k+1)) : ∃ i, i<n ∧ e i=j :=
    Classical.byContradiction fun t => bad ⟨j,fun i l w => t ⟨i,l,w⟩⟩
  let y (j : Fin (N+k)) : Fin (k+1) :=
    if _l : j.val<N then 0 else ⟨j.val-N+1,by omega⟩
  let a (j : Fin (N+k)) : Fin n :=
    if l : j.val<N then ⟨(u _ l).choose,(u _ l).choose_spec.1⟩
    else ⟨(all (flip d (y j))).choose,(all (flip d (y j))).choose_spec.1⟩
  have lo (j : Fin (N+k)) (l : j.val<N) : e (a j).val=d ∧ p (a j).val=j.val := by
    simp only [a,dif_pos l]
    exact (u _ l).choose_spec.2
  have hi (j : Fin (N+k)) (l : ¬j.val<N) : e (a j).val=flip d (y j) ∧ e (a j).val≠d := by
    have f : e (a j).val=flip d (y j) := by
      simp only [a,dif_neg l]
      exact (all _).choose_spec.2
    refine ⟨f,?_⟩
    rw [f]
    intro v
    have w := (twice d (y j)).symm
    rw [v,show flip d d=0 by simp [flip]] at w
    have r := congrArg Fin.val w
    simp [y,l] at r
  have inj (i j : Fin (N+k)) (u : a i=a j) : i=j := by
    by_cases v : i.val<N
    · have t := lo i v
      rw [u] at t
      by_cases l : j.val<N
      · exact Fin.ext (t.2.symm.trans (lo j l).2)
      exact False.elim ((hi j l).2 t.1)
    have t := hi i v
    rw [u] at t
    by_cases l : j.val<N
    · exact False.elim (t.2 (lo j l).1)
    have g := congrArg Fin.val (flip_inj _ _ _ (t.1.symm.trans (hi j l).1))
    simp only [y,dif_neg l,dif_neg v] at g
    exact Fin.ext (by omega)
  exact Nat.not_le_of_lt b (LinearSplit.limit_of_injection a inj)

structure Packed (k N n : Nat) (c e : Nat → Fin (k+1)) (p : Nat → Nat) : Prop where
  bound : ∀ i, i<n → p i<N
  lower : ∀ i, i<n → p i<i ∨ (e i=0 ∧ p i=i)
  inj : ∀ i j, i<n → j<n → e i=e j → p i=p j → i=j
  same : ∀ i j, i<n → j<n → e i=e j → c i=c j
  policy : (∀ i, i<n → e i=flip (c 0) (c i)) ∨ Full N n e p

theorem append (q : Packed k N n c e p) (d : Fin (k+1)) (j : Nat)
    (a : j<N) (r : j<n ∨ (d=0 ∧ j=n))
    (u : ∀ i, i<n → e i=d → p i≠j)
    (g : ∀ i, i<n → e i=d → c i=c n)
    (l : ((∀ i, i<n → e i=flip (c 0) (c i)) ∧ d=flip (c 0) (c n)) ∨ Full N n e p) :
    ∃ e' p', Packed k N (n+1) c e' p' := by
  let E := fun i => if i<n then e i else d
  let P := fun i => if i<n then p i else j
  refine ⟨E,P,?_,?_,?_,?_,?_⟩
  · intro i _
    by_cases z : i<n
    · simpa [P,z] using q.bound _ z
    simpa [P,z] using a
  · intro i b
    by_cases z : i<n
    · simpa [E,P,z] using q.lower _ z
    rw [show i=n by omega]
    simpa [E,P] using r
  · intro i t b f h w
    by_cases z : i<n <;> by_cases x : t<n <;> simp [E,P,z,x] at h w
    · exact q.inj _ _ z x h w
    · exact False.elim (u _ z h w)
    · exact False.elim (u _ x h.symm w.symm)
    omega
  · intro i t b f h
    by_cases z : i<n <;> by_cases x : t<n <;> simp [E,z,x] at h
    · exact q.same _ _ z x h
    · rw [show t=n by omega];exact g _ z h
    · rw [show i=n by omega];exact (g _ x h.symm).symm
    rw [show i=t by omega]
  · rcases l with ⟨l,w⟩|⟨b,v⟩
    · left
      intro i t
      by_cases z : i<n
      · exact (if_pos z).trans (l _ z)
      rw [show i=n by omega]
      simp [E,w]
    right
    refine ⟨b,fun i t => ?_⟩
    obtain ⟨x,y,h,f⟩ := v i t
    exact ⟨x,Nat.lt_succ_of_lt y,(if_pos y).trans h,(if_pos y).trans f⟩

theorem pack (N : Nat) (a : 0<N) (c : Nat → Fin (k+1)) (n : Nat) (b : n≤N+k) :
    ∃ e p, Packed k N n c e p := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,(fun _ h => by cases h),(fun _ h => by cases h),
      (fun _ _ h => by cases h),(fun _ _ h => by cases h),.inl (fun _ h => by cases h)⟩
  | succ n ih =>
    obtain ⟨e,p,q⟩ := ih (by omega)
    by_cases u : Full N n e p
    · obtain ⟨d,z⟩ := vacant b u
      have l : 0<n := by
        obtain ⟨_,r⟩ := u
        obtain ⟨_,h,_⟩ := r _ a
        omega
      exact append q d 0 a (.inl l) (fun i t f => False.elim (z i t f))
        (fun i t f => False.elim (z i t f)) (.inr u)
    have o := q.policy.resolve_right u
    let d := flip (c 0) (c n)
    have same (i : Nat) (l : i<n) (g : e i=d) : c i=c n :=
      flip_inj _ _ _ ((o i l).symm.trans g)
    have fits : ∃ j, j<N ∧ (j<n ∨ (d=0 ∧ j=n)) ∧ ∀ i, i<n → e i=d → p i≠j := by
      by_cases x : n<N
      · by_cases l : d=0
        · refine ⟨n,x,.inr ⟨l,rfl⟩,fun i t _ => ?_⟩
          have w := q.lower i t;omega
        have f : n≠0 := by
          intro g;apply l;simp [d,g,flip]
        refine ⟨n-1,by omega,.inl (by omega),fun i t z => ?_⟩
        have w := (q.lower i t).resolve_right (fun a => l (z.symm.trans a.1))
        omega
      apply Classical.byContradiction
      intro none
      apply u
      refine ⟨d,fun i t => ?_⟩
      exact Classical.byContradiction fun f => none ⟨i,t,.inl (by omega),
        fun j v w r => f ⟨j,v,w,r⟩⟩
    obtain ⟨j,t,w,r⟩ := fits
    exact append q d j t w r same (.inl ⟨o,rfl⟩)

structure Divide (k N : Nat) (a : Nat → H) (color : H → Fin (k+1))
    (f : Fin (k+1) → Nat → H) : Prop where
  zero : f 0 0=a 0
  homogeneous : ∀ d i, color (f d i)=color (f d 0)
  keep : ∀ j, j<N+k → (j<N ∧ f 0 j=a j) ∨ ∃ d i, i<N ∧ i<j ∧ f d i=a j
  source : ∀ d i, ∃ j, j<N+k ∧ f d i=a j

theorem divide (N : Nat) (n : 0<N) (a : Nat → H) (c : H → Fin (k+1)) :
    ∃ f, Divide k N a c f := by
  obtain ⟨e,p,q⟩ := pack N n (fun i => c (a i)) (N+k) (Nat.le_refl _)
  let has := fun (d : Fin (k+1)) (i : Nat) => ∃ j, j<N+k ∧ e j=d ∧ p j=i
  let used := fun (d : Fin (k+1)) => ∃ j, j<N+k ∧ e j=d
  let pos := fun (d : Fin (k+1)) (i : Nat) =>
    if h : has d i then h.choose else if u : used d then u.choose else 0
  let f := fun d i => a (pos d i)
  have kept (j : Nat) (h : j<N+k) : f (e j) (p j)=a j := by
    have t : has (e j) (p j) := ⟨j,h,rfl,rfl⟩
    dsimp only [f,pos];rw [dif_pos t]
    exact congrArg a (q.inj _ j t.choose_spec.1 h t.choose_spec.2.1 t.choose_spec.2.2)
  have at_pos (d i) : pos d i<N+k ∧ (used d → e (pos d i)=d) := by
    dsimp only [pos]
    split
    · next h => exact ⟨h.choose_spec.1,fun _ => h.choose_spec.2.1⟩
    split
    · next u => exact ⟨u.choose_spec.1,fun _ => u.choose_spec.2⟩
    next u => exact ⟨by omega,fun v => False.elim (u v)⟩
  refine ⟨f,?_,?_,?_,fun d i => ⟨_,(at_pos d i).1,rfl⟩⟩
  · have l : 0<N+k := by omega
    obtain ⟨v,w⟩ := (q.lower _ l).resolve_left (Nat.not_lt_zero _)
    simpa [v,w] using kept 0 l
  · intro d i
    by_cases u : used d
    · exact q.same _ _ (at_pos d i).1 (at_pos d 0).1
        (((at_pos d i).2 u).trans ((at_pos d 0).2 u).symm)
    have b (i : Nat) : ¬has d i := fun ⟨j,l,t,_⟩ => u ⟨j,l,t⟩
    simp [f,pos,b,u]
  intro j l
  rcases q.lower j l with w|⟨d,t⟩
  · exact .inr ⟨_,_,q.bound j l,w,kept j l⟩
  exact .inl ⟨by rw [←t];exact q.bound j l,by simpa [d,t] using kept j l⟩

end Foundations.QuadStore
