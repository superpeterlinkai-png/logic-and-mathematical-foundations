import HigherSyntax
/-!
# Two ways of filling an offshoot

With one inner positive scope, identify histories having the same sequence
of truth values for that scope. With one inner negative scope, use the
marked successor for its reply. Both constructions can start at any time.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm FoundationsCheck ThreeSingle ThreePolarity Classical
variable {H : Type} {s : Slice H} {h x : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N A B : List BForm} {n t : Nat} {a f : BForm} {d : Tree}

structure Side (s : Slice H) (h : H) (w : Val Tree) (π : H → Tree)
    (P N : List BForm) (n : Nat) (d : Tree) extends Local s h w π P N (n+1) : Prop where
  range : ∀ x, s 0 h x → T n d (π x)
  entry : ∀ x, s 0 h x → ∃ y, s (n+1) x y ∧ π y=d

/-- On an offshoot leaving the stem at n, retain the original prefix at n. -/
def grouped (w : Val Tree) (P : List BForm) (n : Nat) : Slice Tree :=
  fun t a b => T n a b ∧ ∀ j, j≤t → Same w P j a b

theorem grouped_mem (w : Val Tree) (P : List BForm) (n : Nat) : Memory (grouped w P n) :=
  ⟨fun _ => ⟨fun _ => ⟨(Tmem.eqv _).refl _,fun _ _ _ _ => Iff.rfl⟩,
    fun e => ⟨(Tmem.eqv _).symm e.1,fun j l f p => (e.2 j l f p).symm⟩,
    fun e d => ⟨(Tmem.eqv _).trans e.1 d.1,
      fun j l f p => (e.2 j l f p).trans (d.2 j l f p)⟩⟩,
    fun _ _ _ e => ⟨e.1,fun j l => e.2 j (Nat.le.step l)⟩⟩

theorem grouped_bin (w : Val Tree) (n : Nat) (c : P.length≤1) :
    ThreeProbe.Binary (grouped w P n) := by
  obtain ⟨q,p⟩ := at_most_one P c
  intro t a b d r u
  let on := fun y => dst T w (box q) (t+1) y
  have g (y z : Tree) (e : grouped w P n t y z) (l : on y ↔ on z) :
      grouped w P n (t+1) y z := by
    refine ⟨e.1,fun j b f k => ?_⟩
    by_cases a : j=t+1
    · rw [a,p f k];exact l
    exact e.2 _ (by omega) f k
  by_cases b' : on a ↔ on b
  · exact .inl (g _ _ r b')
  by_cases d' : on a ↔ on d
  · exact .inr (.inl (g _ _ u d'))
  have rel := (grouped_mem w P n).eqv t
  refine .inr (.inr (g _ _ (rel.trans (rel.symm r) u) ?_))
  by_cases e : on a <;> simp [e] at b' d' <;> simp [b',d']

theorem grouped_local (p : Lift s h (grouped w P n) t d π) (e : n≤t) :
    Local s h w π P N t := by
  refine ⟨fun j l x u y b => (p.down x u j l y b).2 j (Nat.le_refl _),?_⟩
  intro j l x u f _ b
  apply Classical.byContradiction
  intro bad
  apply b
  intro g r
  have z : grouped w P n j (π x) g :=
    ⟨earlier Tmem r (Nat.le_trans e l),
      fun _ i _ _ => equal Tmem (earlier Tmem r i) _ _⟩
  obtain ⟨y,c,rfl⟩ := p.up x u j l g z
  exact Classical.byContradiction fun a => bad ⟨y,c,a⟩

theorem one_positive (m : Memory s) (z : Supply s h v) (c : P.length≤1)
    (w : Val Tree) (N : List BForm) (n : Nat) (d : Tree) :
    ∃ π, Side s h w π P N n d := by
  obtain ⟨π,p,_⟩ := Lift.exists_map m z (grouped_mem w P n) (grouped_bin w n c) (n+1) d
  exact ⟨π,grouped_local p (Nat.le_succ _),fun x u => (p.first x u).1,
    fun x u => p.up x u _ (Nat.le_refl _) d
      (((grouped_mem w P n).eqv _).symm (p.first x u))⟩

theorem no_outer_positive (m : Memory s) (z : Supply s h v) (c : P.length≤1)
    (w : Val Tree) (B N : List BForm) :
    ∃ π, Route s h w π [] B P N := by
  obtain ⟨π,p,o⟩ := Lift.exists_map m z (grouped_mem w P 0) (grouped_bin w 0 c) 0 root
  exact ⟨π,grouped_local p (Nat.le_refl _),o rfl,(fun _ _ _ _ l => by cases l),
    fun t => (grouped_local (N:=B) p (Nat.le_refl _)).neg t (Nat.zero_le _) h ((m.eqv _).refl _)⟩

noncomputable def stream (v : Val H) (f : BForm) (n : Nat) (x : H) : Codes :=
  fun t => if n<t ∧ v 0 (t+1) x then some f else none

theorem one_negative (m : Memory s) (z : Supply s h v) (c : N.length≤1)
    (w : Val Tree) (P : List BForm) (n : Nat) (d : Tree) :
    ∃ π, Side s h w π P N n d := by
  obtain ⟨f,F⟩ := at_most_one N c
  have b (x : H) (e : s 0 h x) : Modest (stream v f n x) := by
    obtain ⟨k,l⟩ := z.stop x e
    exact ⟨k,fun j g => if_neg fun p => l j g p.2⟩
  let p := fun x => if u : s 0 h x then (⟨stream v f n x,b x u⟩ : Tree) else root
  have read (x : H) (e : s 0 h x) (j : Nat) : (p x).val j=stream v f n x j := by
    simp only [p,dif_pos e]
  have forth (x : H) (e : s 0 h x) (t : Nat) (y : H) (q : s t x y) : T t (p x) (p y) := by
    intro j l
    have u := FibSplit.root m e q
    rw [read x e,read y u]
    have k := earlier m q l
    have g : v 0 (j+1) x ↔ v 0 (j+1) y :=
      ⟨z.same x e j y k,z.same y u j x ((m.eqv _).symm k)⟩
    simp only [stream,g]
  let π := fun x => endpt Tmem w d (p x)
  refine ⟨π,⟨?_,?_⟩,?_,?_⟩
  · intro t _ x e y q g _
    have r := linked Tmem w d (p y) t
    rw [←samePrefix Tmem w d (forth x e t y q)] at r
    exact equal Tmem ((Tmem.eqv t).trans ((Tmem.eqv t).symm (linked Tmem w d (p x) t)) r) g w
  · intro t l x e g k a
    rw [F g k] at a ⊢
    obtain ⟨y,q,u,r⟩ := z.choose x e t
    have j : (p y).val t=some f := (read y (FibSplit.root m e q) t).trans (if_pos ⟨l,u⟩)
    have o : ∀ i, t+1≤i → (p y).val i=none := fun i h' =>
      (read y (FibSplit.root m e q) i).trans (if_neg fun a' => r i h' a'.2)
    refine ⟨y,q,fun e' => a ?_⟩
    dsimp only [π] at e'
    rw [stop Tmem w d (p y) o] at e'
    have y' := (advance Tmem w d (p y) t).2.2 f j e'
    rw [←samePrefix Tmem w d (forth x e t y q)] at y'
    exact (equal Tmem (linked Tmem w d (p x) t) f w).mp y'
  · intro x u
    have a : T n root (p x) := by
      intro i l
      rw [read x u]
      exact (if_neg (fun e => Nat.not_lt.mpr (Nat.le_of_lt l) e.1)).symm
    have y := linked Tmem w d (p x) n
    rw [←samePrefix Tmem w d a] at y
    have g := stable Tmem w d root (n:=0) (fun _ _ => rfl) (Nat.zero_le n)
    rw [g] at y
    exact y
  · intro x u
    obtain ⟨y,e,_,r⟩ := z.fresh x u (n+1)
    have a : p y=root := by
      apply Subtype.eq
      funext j
      rw [read y (FibSplit.root m u e)]
      exact if_neg fun b' => (r j b'.1).1 b'.2
    exact ⟨y,e,by dsimp only [π];rw [a,root_ok]⟩

end Foundations.Higher
