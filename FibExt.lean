import FibExtFrame
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree LinearSplit SampleThreshold
variable {H : Type} {s : Slice H} {v : Val H} {h g : H} {t k : Nat}
  {a : BForm} {b : Nat → Nat}

/-- Excess over the diagonal tends to infinity. Infinite levels need no
    separate cardinal-number convention. -/
def Extra (s : Slice H) (h : H) := ∀ k, ∃ t, ∀ u, t≤u → ¬AtMost s h u (u+k)

/-- k representatives in the class of g at time 1. -/
def Branch (s : Slice H) (g : H) (t k : Nat) :=
  ∃ f : Fin k → H, (∀ i, s 1 g (f i)) ∧ ∀ i j, s t (f i) (f j) → i=j

theorem offshoot (m : Memory s) (e : Sharp.Splits s h) (p : s 0 h g) (k : Nat) :
    ∃ t, 1≤t ∧ Branch s g t (k+1) := by
  induction k with
  | zero => exact ⟨1,Nat.le_refl _,fun _ => g,fun _ => (m.eqv _).refl _,
      fun _ _ _ => Fin.ext (by omega)⟩
  | succ k ih =>
    obtain ⟨t,l,f,c,r⟩ := ih
    obtain ⟨u,w,d,v,z⟩ := e (f 0) (FibSplit.root m p (c 0)) t
    have y : s 1 g w := (m.eqv _).trans (c 0) (past m _ _ _ _ l v)
    have q (i : Fin (k+1)) : ¬s u (f i) w := by
      intro a
      have b : i=0 := r i 0 ((m.eqv _).trans (past m _ _ _ _ d a) ((m.eqv _).symm v))
      exact z (b ▸ a)
    let F (i : Fin (k+1+1)) := if b : i.val<k+1 then f ⟨i.val,b⟩ else w
    refine ⟨u,by omega,F,fun i => ?_,fun i j a => ?_⟩
    · dsimp only [F]
      split
      · exact c _
      exact y
    · dsimp only [F] at a
      split at a <;> split at a
      · exact Fin.ext (congrArg (@Fin.val (k+1)) (r _ _ (past m _ _ _ _ d a)))
      · exact False.elim (q _ a)
      · exact False.elim (q _ ((m.eqv _).symm a))
      exact Fin.ext (by omega)

theorem disjoint (m : Memory s) (e : Strict s h) (p : s 0 h g) (z : ¬s 1 h g)
    (q : Branch s g t (k+1)) {u : Nat} (l : 1≤u) (d : t≤u) : ¬AtMost s h u (u+k) := by
  obtain ⟨f,c,r⟩ := q
  let tail : Slice H := fun n => s (n+1)
  have a : Memory tail := ⟨fun n => m.eqv (n+1),fun n => m.back (n+1)⟩
  have x : Strict tail h := fun n => e (n+1)
  have b : ∃ y : Fin u → H, (∀ i, s 1 h (y i)) ∧ ∀ i j, s u (y i) (y j) → i=j := by
    cases u with
    | zero => omega
    | succ n =>
      obtain ⟨y,o,w⟩ := LinearSplit.lower a x n
      exact ⟨y,o,fun i j => (w i j).mp⟩
  obtain ⟨y,o,w⟩ := b
  have apart (i : Fin u) (j : Fin (k+1)) : ¬s u (y i) (f j) :=
    fun v => z ((m.eqv _).trans (o i) ((m.eqv _).trans
      (past m _ _ _ _ l v) ((m.eqv _).symm (c j))))
  let F (i : Fin (u+(k+1))) := if b : i.val<u then y ⟨i.val,b⟩ else f ⟨i.val-u,by omega⟩
  have origin (i : Fin (u+(k+1))) : s 0 h (F i) := by
    dsimp only [F]
    split
    · exact past m _ 1 _ _ (Nat.zero_le _) (o _)
    exact FibSplit.root m p (c _)
  have inj (i j : Fin (u+(k+1))) (v : s u (F i) (F j)) : i=j := by
    dsimp only [F] at v
    split at v <;> split at v
    · exact Fin.ext (congrArg (@Fin.val u) (w _ _ v))
    · exact False.elim (apart _ _ v)
    · exact False.elim (apart _ _ ((m.eqv _).symm v))
    have h := congrArg Fin.val (r _ _ (past m _ _ _ _ d v))
    dsimp only at h
    exact Fin.ext (by omega)
  rintro ⟨code,i⟩
  have bad := limit_of_injection (fun j => code (F j)) (fun j k h =>
    inj j k ((i _ _ (origin j) (origin k)).mpr h))
  omega

/-- The first departing class eventually supplies arbitrarily many
    representatives, in addition to the u representatives in the stem
    from time 1 onwards. -/
theorem excess (m : Memory s) (e : Strict s h) (q : Sharp.Splits s h) : Extra s h := by
  intro k
  obtain ⟨g,p,z⟩ := e 0
  obtain ⟨t,l,r⟩ := offshoot m q p k
  exact ⟨t,fun u d => disjoint m e p z r (Nat.le_trans l d) d⟩

theorem forced (m : Memory s) (d : Distinct s) (e : dst s v formula 0 h) :
    Strict s h ∧ Sharp.Splits s h ∧ Extra s h := by
  obtain ⟨u,q⟩ := (ext_frame m d).mp ⟨v,e⟩
  exact ⟨u,q,excess m u q⟩

/-- A countably infinite copy of every leaf keeps the original fan
    widths. These copies have no extensionality requirement. -/
abbrev Duplicates := Option Nat × Nat

def repeated : Slice Duplicates := Sample.pull fan Prod.fst

def center : Duplicates := (none,0)

theorem repeated_mem : Memory repeated := Sample.memory LinearSplit.memory Prod.fst

theorem repeated_many : Many repeated center := by
  intro g _ t xs
  have top : ∃ n, ∀ w, w ∈ xs → w.2<n := by
    induction xs with
    | nil => exact ⟨0,fun _ b => False.elim (List.not_mem_nil _ b)⟩
    | cons x xs ih =>
      obtain ⟨n,d⟩ := ih
      refine ⟨n+x.2+1,fun w e => ?_⟩
      rcases List.mem_cons.mp e with rfl|p
      · omega
      have u := d w p
      omega
  obtain ⟨n,d⟩ := top
  exact ⟨(g.1,n),(LinearSplit.memory.eqv t).refl _,fun p => Nat.lt_irrefl n (d _ p)⟩

theorem repeated_strict : Strict repeated center := by
  intro n
  obtain ⟨w,d,z⟩ := loses n
  exact ⟨(w,0),d,z⟩

theorem repeated_model : dst repeated (mark repeated center) formula 0 center :=
  assign repeated_mem repeated_strict repeated_many

theorem repeated_width (t : Nat) : AtMost repeated center t (t+1) ∧
    ∀ k, AtMost repeated center t k → t+1≤k := by
  obtain ⟨c,u⟩ := stamp_width t
  exact ⟨⟨fun x => c x.1,fun x y p q => u _ _ p q⟩,fun _ d => strict_width repeated_mem repeated_strict d⟩

theorem repeated_leaf : ¬Sharp.Splits repeated center := by
  intro u
  apply once_left
  intro x g n
  obtain ⟨t,w,l,p,z⟩ := u (x,0) g n
  exact ⟨t,w.1,l,p,z⟩

/-- Exact classification, including nonmonotone candidate allowances. -/
theorem envelope (b : Nat → Nat) : Bounded formula b ↔ Escapes b := by
  constructor
  · rintro ⟨A,r,w,g,m,d,e,c⟩ n
    obtain ⟨t,z⟩ := (forced m d e).2.2 (n+1)
    refine ⟨t,fun j l => ?_⟩
    apply Nat.le_of_not_lt
    intro p
    obtain ⟨f,y⟩ := c j
    apply z j l
    exact ⟨fun x => ⟨(f x).val,by have a := (f x).isLt;omega⟩,fun x u o q =>
      (y x u o q).trans ⟨fun h => Fin.ext (congrArg (@Fin.val (1+j+b j)) h),
        fun h => Fin.ext (congrArg (@Fin.val (j+(n+1))) h)⟩⟩
  · exact slow repeated_mem repeated_model (Nat.le_of_eq shape.1)

/-- Forcing on the restricted class of frames, with satisfiability required. -/
def Forces (P : {A : Type} → Slice A → A → Prop) (a : BForm) :=
  (∃ (A : Type) (s : Slice A) (v : Val A) (h : A), Memory s ∧ Distinct s ∧ dst s v a 0 h) ∧
  ∀ {A : Type} {s : Slice A} {v : Val A} {h : A}, Memory s → Distinct s → dst s v a 0 h → P s h

theorem diagonal : Escapes (fun t => t) := fun n => ⟨n,fun _ d => d⟩

theorem twice : Forces (@Sharp.Splits) formula ∧ Forces (@Extra) formula := by
  obtain ⟨A,r,w,g,m,d,e,_⟩ := (envelope _).mpr diagonal
  exact ⟨⟨⟨A,r,w,g,m,d,e⟩,fun x y z => (forced x y z).2.1⟩,
    ⟨⟨A,r,w,g,m,d,e⟩,fun x y z => (forced x y z).2.2⟩⟩

theorem min_split (p : Forces (@Sharp.Splits) a) : 2≤(scopes a).length := by
  obtain ⟨_,_,_,_,m,_,e⟩ := p.1
  apply Nat.le_of_not_lt
  intro b
  obtain ⟨_,z⟩ := one (a:=a) (by omega) true
  obtain ⟨_,y⟩ := thin_model m e z
  exact once_left (p.2 LinearSplit.memory fan_dist y)

theorem min_extra (p : Forces (@Extra) a) : 2≤(scopes a).length := by
  obtain ⟨_,_,_,_,m,_,e⟩ := p.1
  apply Nat.le_of_not_lt
  intro b
  obtain ⟨_,z⟩ := one (a:=a) (by omega) true
  obtain ⟨_,y⟩ := thin_model m e z
  obtain ⟨t,v⟩ := p.2 LinearSplit.memory fan_dist y 1
  exact v t (Nat.le_refl _) (stamp_width t)

theorem min_beyond (p : Forces (@Beyond) a) : 3≤(scopes a).length := by
  obtain ⟨_,_,_,_,m,_,e⟩ := p.1
  apply Nat.le_of_not_lt
  intro b
  obtain ⟨_,_,_,_,d,f,y,c⟩ := slow m e (by omega) diagonal
  obtain ⟨t,v⟩ := p.2 d f y 2
  apply v
  rw [Nat.mul_two,← Nat.add_assoc]
  exact c t

theorem fib_dist : Distinct FibSplit.agree :=
  fun _ _ d => Subtype.eq (funext (fun i => d i i (Nat.le_refl _)))

theorem thrice : Forces (@Beyond) FibSplit.formula :=
  ⟨⟨FibSplit.Run,FibSplit.agree,FibSplit.values,FibSplit.base,
    FibSplit.memory,fib_dist,FibSplit.model _⟩,fun m _ e => FibSplit.beyond m e⟩

def Budget (P : {A : Type} → Slice A → A → Prop) (k : Nat) :=
  ∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ Forces P a ∧ (scopes a).length≤k

theorem threshold (k : Nat) :
    (Budget (@Sharp.Splits) k ↔ 2≤k) ∧
    (Budget (@Extra) k ↔ 2≤k) ∧
    (Budget (@Beyond) k ↔ 3≤k) :=
  ⟨⟨fun ⟨_,_,_,p,u⟩ => Nat.le_trans (min_split p) u,
    fun d => ⟨formula,shape.2.2,shape.2.1,twice.1,shape.1.symm ▸ d⟩⟩,
   ⟨fun ⟨_,_,_,p,u⟩ => Nat.le_trans (min_extra p) u,
    fun d => ⟨formula,shape.2.2,shape.2.1,twice.2,shape.1.symm ▸ d⟩⟩,
   ⟨fun ⟨_,_,_,p,u⟩ => Nat.le_trans (min_beyond p) u,
    fun d => ⟨FibSplit.formula,FibSplit.shape.2.2,FibSplit.shape.2.1,thrice,
      FibSplit.shape.1.symm ▸ d⟩⟩⟩

end Foundations.FibExt
