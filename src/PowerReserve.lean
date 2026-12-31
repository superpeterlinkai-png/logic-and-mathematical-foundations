import PowerColors
/-! A finite test for unrestrictedly many negative boxes if the number
of positive boxes is bounded below one initial universal quantifier. -/
set_option autoImplicit false
namespace Foundations.Power
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical Higher
open LogCheck (tag bits asks tags Matches sync request matches_unique)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {t p j : Nat}

def tailMark (p : Nat) := conj (tag 0 p) (neg (atom p))
def pulseAt (p : Nat) := conj (atom p) (next (always (tailMark p)))
def core (p : Nat) := conj (sometimes (always (tag 0 p))) (always
    (conj (conj (bits p) (asks p (2^p-1))) (FibArity.possible (pulseAt p))))
def check (p : Nat) := conj (always (tailMark p)) (box (core p))

theorem cost (p : Nat) :
    (scopes (check p)).length=2^p+p+1 ∧
    negCount false (always (tailMark p)) + negCount false (core p) = p ∧
    Encoding.depth (check p)≤2 ∧ BitSyntax.extent (check p)≤p+1 := by
  have k : 0<2^p := Nat.pow_pos (by decide)
  let r := p
  have a (i n : Nat) : scopes (tag i n)=[] ∧ Encoding.depth (tag i n)=0 ∧
      (∀ b, negCount b (tag i n)=0) ∧ BitSyntax.extent (tag i n)≤max 1 n := by
    induction n with
    | zero => simp [tag,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      cases w : i.testBit n <;>
        simp [tag,w,scopes,Encoding.depth,negCount,Encoding.embed,Definitions.limit,ih.1,ih.2.1,ih.2.2.1] <;> omega
  have b (n : Nat) : (scopes (bits n)).length=n ∧ Encoding.depth (bits n)≤1 ∧
      negCount true (bits n)=0 ∧ BitSyntax.extent (bits n)≤max 1 n := by
    induction n with
    | zero => simp [bits,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      simp [bits,implies,scopes,Encoding.depth,negCount,Encoding.embed,Definitions.limit,ih.1,ih.2.2.1] <;> omega
  have c (n : Nat) : (scopes (asks r n)).length=n ∧ Encoding.depth (asks r n)≤1 ∧
      negCount true (asks r n)=n ∧ BitSyntax.extent (asks r n)≤max 1 r := by
    induction n with
    | zero => simp [asks,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit];omega
    | succ n ih =>
      have x := a (n+1) r
      have y := a 0 r
      unfold BitSyntax.extent at *
      simp [asks,FibArity.possible,always,truth,scopes,Encoding.depth,negCount,Encoding.embed,
        Definitions.limit,x.1,x.2.1,x.2.2.1,y.1,y.2.1,y.2.2.1,ih.1,ih.2.2.1] <;> omega
  have x := a 0 r
  have y := b r
  have z := c (2^p-1)
  have q := total (bits p) false
  have w := total (asks p (2^p-1)) false
  dsimp [r] at *
  simp only [Bool.not_false] at q w
  unfold BitSyntax.extent at *
  simp [check,tailMark,pulseAt,core,always,sometimes,FibArity.possible,truth,scopes,Encoding.depth,
    negCount,Encoding.embed,Definitions.limit,x.1,x.2.1,x.2.2.1,y.1,y.2.2.1,z.1,z.2.2.1] <;> omega

def view (v : Val H) (p : Nat) : Val H
  | 0,t,x => ¬ Matches v t x 0 p
  | _,t,x => v p t x

noncomputable def digit (v : Val H) (p t : Nat) (x : H) :=
  if z : ∃ k, k<2^p ∧ Matches v (t+1) x k p then z.choose else 0

theorem digit_of {k : Nat} (l : k<2^p) (e : Matches v (t+1) x k p) :
    digit v p t x=k := by
  have z : ∃ k, k<2^p ∧ Matches v (t+1) x k p := ⟨k,l,e⟩
  rw [digit,dif_pos z]
  exact matches_unique z.choose_spec.2 e z.choose_spec.1 l

theorem agree (m : Memory s) (e : dst s v (check p) 0 h) (u : s 0 h x) (z : s (t+1) x y)
    (a : Nat) : Matches v (t+1) x a p ↔ Matches v (t+1) y a p := by
  have g (b : H) (d : s 0 h b) :=
    (sync ..).mp ((glob ..).mp (e.2 b d).2 (t+1) (Nat.zero_le _)).1.1
  have k (i : Nat) (l : i<p) : v i (t+1) x ↔ v i (t+1) y :=
    ⟨fun f => g _ u i l f y z,fun f => g _ (FibSplit.root m u z) i l f x ((m.eqv _).symm z)⟩
  exact ⟨fun b i l => (k i l).symm.trans (b i l),fun b i l => (k i l).trans (b i l)⟩

theorem resources (m : Memory s) (l : 0<p) (e : dst s v (check p) 0 h) :
    Nonempty (Rich s h (view v p) (2^p)) := by
  have big : 1<2^p := Nat.lt_of_lt_of_le (by decide : 1<2^1)
    (Nat.pow_le_pow_of_le_right (by decide) l)
  have give (x : H) (a : s 0 h x) (t i : Nat) (b : i+1<2^p) :=
    (request ..).mp ((glob ..).mp (e.2 x a).2 t (Nat.zero_le _)).1.2 i (by omega)
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,digit v p,?_,?_⟩
  · exact fun n f => f ((tags ..).mp ((glob ..).mp e.1 (n+1) (Nat.zero_le _)).1)
  · intro x u
    obtain ⟨k,_,w⟩ := (eventually ..).mp (e.2 x u).1
    exact ⟨k,fun j b f => f ((tags ..).mp ((glob ..).mp w (j+1) (by omega)))⟩
  · exact fun _ u _ _ z b c => b ((agree m e u z 0).mpr c)
  · intro x u t
    obtain ⟨y,d,c,w⟩ := give x u t 0 big
    exact ⟨y,d,fun q => Nat.succ_ne_zero 0 (matches_unique c q big (by omega)),
      fun i k b => b (w _ (by omega))⟩
  · exact fun n => ((glob ..).mp e.1 n (Nat.zero_le _)).2
  · intro x u t
    obtain ⟨y,d,c,w⟩ := (may ..).mp ((glob ..).mp (e.2 x u).2 t (Nat.zero_le _)).2
    exact ⟨y,d,c,fun i k => ⟨fun q => q ((tags ..).mp ((glob ..).mp w (i+1) (by omega)).1),
      ((glob ..).mp w (i+1) (by omega)).2⟩⟩
  · intro t x u y z
    by_cases w : ∃ k, k<2^p ∧ Matches v (t+1) x k p
    · obtain ⟨k,b,c⟩ := w
      exact (digit_of b c).trans (digit_of b ((agree m e u z k).mp c)).symm
    have wy : ¬∃ k, k<2^p ∧ Matches v (t+1) y k p :=
      fun ⟨k,b,c⟩ => w ⟨k,b,(agree m e u z k).mpr c⟩
    rw [digit,dif_neg w,digit,dif_neg wy]
  · rintro t x u (_|i) g b
    · omega
    obtain ⟨y,d,c,_⟩ := give x u t i b
    exact ⟨y,d,fun q => Nat.succ_ne_zero _ (matches_unique c q b (by omega)),digit_of b c⟩

end Foundations.Power
