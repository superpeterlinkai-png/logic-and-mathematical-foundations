import ThreeProbeJoin
import ThreeProbeDemand
set_option autoImplicit false
namespace Foundations.ThreeProbe
open Recall Recall.BForm FibExt FoundationsCheck Layers
variable {H : Type} {s : Slice H} {h : H} {t k n c : Nat}
  {l : Tests H} {m : Memory s} {f : Graft s h k n c → H}

theorem reflect (u : Assigned l m h k n c f) (d : t≤n)
    (x : Graft s h k n c) {a : BForm} {v : Val H} (p : (a,v) ∈ l)
    (e : ∀ y, s t (f x) (f y) → dst s v a t (f y)) : dst s v (box a) t (f x) := by
  by_cases b : s t h (f x)
  · obtain ⟨z,r⟩ := u.keep t (a,v) p
    have y := witness_spec m h t (a,v)
    have g : s t h (f z) := by rw [r];exact y.1
    have w := e z ((m.eqv _).trans ((m.eqv _).symm b) g)
    rw [r] at w
    exact (FoundationsCheck.equal m b a v).mp (y.2 w)
  intro y r
  have g : ¬Leaves s h y n := fun p =>
    b ((m.eqv _).trans (earlier m p.1 d) ((m.eqv _).symm r))
  let z : Outside s h n := ⟨y,g⟩
  have w : f (.inl z)=y := u.out z
  exact w ▸ e (.inl z) (by rw [w];exact r)

def Holds (l : Tests H) (f : Graft s h k n c → H) (t : Nat) :=
  ∀ (v : Val H) (a : BForm), Knows l v a → ∀ x,
    dst (graft s h k n c) (splice v f) a t x ↔ dst s v a t (f x)

theorem step (u : Assigned l m h k n c f) (d : t≤n) (r : Holds l f (t+1)) :
    Holds l f t := by
  intro v a
  induction a with
  | atom j => exact fun _ _ => by simp only [dst,splice,if_pos d]
  | neg a ih => exact fun p x => not_congr (ih (fun _ e => p _ (.tail _ e)) x)
  | next a _ => exact fun p x => r v a (fun _ e => p _ (.tail _ e)) x
  | conj a b ih jh =>
    exact fun p x => and_congr (ih (fun _ e => p _ (.tail _ (List.mem_append_of_mem_left _ e))) x)
      (jh (fun _ e => p _ (.tail _ (List.mem_append_of_mem_right _ e))) x)
  | untilF a b ih jh =>
    intro p x
    let g := graft s h k n c
    let w := splice v f
    have z := unfold_until (fun i => dst g w a i x) (fun i => dst g w b i x) t
    have q := unfold_until (fun i => dst s v a i (f x)) (fun i => dst s v b i (f x)) t
    exact z.trans ((or_congr (ih (fun _ e => p _ (.tail _ (List.mem_append_of_mem_left _ e))) x)
      (and_congr (jh (fun _ e => p _ (.tail _ (List.mem_append_of_mem_right _ e))) x)
        (r _ _ p x))).trans q.symm)
  | box a ih =>
    intro p x
    have e : Knows l v a := fun _ b => p _ (.tail _ b)
    have q : (a,v) ∈ l := e _ (own (Bridge.whole a))
    exact ⟨fun b => reflect u d x q (fun y w =>
      (ih e y).mp (b y ((u.early_rel d x y).mpr w))),
      fun b y w => (ih e y).mpr (b _ ((u.early_rel d x y).mp w))⟩

theorem prefix_truth (u : Assigned l m h k n c f) (d : t≤n+1) : Holds l f t := by
  have g (i : Nat) : ∀ t, t≤n+1 → n+1≤t+i → Holds l f t := by
    induction i with
    | zero =>
      intro t a b
      have eq : t=n+1 := by omega
      subst t
      exact fun _ x e y => cross u (e x (own (Bridge.whole x))) y
    | succ i ih =>
      intro t a b
      rcases Nat.eq_or_lt_of_le a with eq|w
      · subst t
        exact fun _ x e y => cross u (e x (own (Bridge.whole x))) y
      exact step u (by omega) (ih (t+1) (by omega) (by omega))
  exact g (n+1) t d (by omega)

theorem keep_root (u : Assigned l m h k n c f) {v : Val H} {a : BForm} (p : Knows l v a) :
    dst (graft s h k n c) (splice v f) a 0 (base m h k n c) ↔ dst s v a 0 h := by
  rw [prefix_truth u (Nat.zero_le _) v a p,base,u.out]

/-- Any finite list of observations on a binary memory frame with a finite
    name bound at each single departure date also holds on a binary frame
    failing a satisfiable one-letter formula with three boxes. -/
theorem splice_failure (m : Memory s) (z : Binary s) (b : ∀ k, ∃ u, Bound s h k u)
    (l : Tests H) :
    ∃ (K : Type) (r : Slice K) (o : K) (p : Val H → Val K),
      Memory r ∧ Binary r ∧ ¬Universal r o ∧
      ∀ v a, Knows l v a → (dst r (p v) a 0 o ↔ dst s v a 0 h) := by
  obtain ⟨k,n,u,_,e,g,q,d⟩ := cut l m h b
  obtain ⟨f,w⟩ := assign m q d
  let y := graft_mem m h k n l.length
  let x := graft_binary m z h k n l.length
  exact ⟨_,_,_,fun v => splice v f,y,x,fails y x (graft_bound m e n l.length) g,
    fun _ _ a => keep_root w a⟩

theorem checked (m : Memory s) (z : Binary s) (b : ∀ k, ∃ u, Bound s h k u)
    {P : List BForm} (e : Pass s h P) :
    ∃ (K : Type) (r : Slice K) (o : K), Memory r ∧ Binary r ∧ ¬Universal r o ∧ Pass r o P := by
  obtain ⟨l,q⟩ := inventory e
  obtain ⟨K,r,o,p,d,g,w,b⟩ := splice_failure m z b l
  refine ⟨K,r,o,d,g,w,fun a y => ?_⟩
  obtain ⟨v,t,j⟩ := q _ y
  exact ⟨p v,(b v a j).mpr t⟩

end Foundations.ThreeProbe