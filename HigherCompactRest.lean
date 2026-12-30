import HigherCompact
/-!
# A single test above the left endpoint

Reserve label j along the distinguished history in addition to the
usual j-1 nonzero successor labels. Recolour one spare class at each
departure date. No selected witness ever meets a recoloured class.
-/
set_option autoImplicit false
namespace Foundations.Higher.Compact
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity Blocks Classical
open LogCheck (Matches tag tags bits sync asks matches_unique)
open FibArity (possible)
open FibExt (Leaves)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {p t j n k : Nat}

def labelTest (n j : Nat) :=
  conj (LogCheck.probe (j-1) n) (always (possible (next (tag j n))))

theorem label_cost (pos : 0<j) (l : 0<n) :
    (scopes (labelTest n j)).length=j+n+1 ∧ Encoding.depth (labelTest n j)≤2 ∧
      BitSyntax.extent (labelTest n j)≤n := by
  have x := tag_data n j
  have a := tag_data n 0
  have b := b_data n
  have c := a_data n (j-1)
  unfold BitSyntax.extent at *
  simp [labelTest,possible,always,truth,scopes,Encoding.depth,Encoding.embed,Definitions.limit,
    x.1,x.2.1,a.1,a.2.1,b.1,c.1] <;> omega

def Marked (s : Slice H) (v : Val H) (n : Nat) (x y : H) (t i : Nat) :=
  s t x y ∧ Matches v (t+1) y (i+1) n ∧ ∀ u, t+2≤u → Matches v u y 0 n

theorem basics_of_probe (e : dst s v (LogCheck.probe k n) 0 h) :
    (∀ x, s 0 h x → Basics s v n k x 0) ∧ ∀ t, Matches v t h 0 n := by
  refine ⟨?_,fun t => (tags ..).mp ((glob ..).mp e.1 t (Nat.zero_le _))⟩
  intro x u t l
  have d := (glob ..).mp (e.2 x u).2 t l
  exact ⟨(sync ..).mp d.1,(LogCheck.request ..).mp d.2⟩

theorem label_exits (m : Memory s) (pos : 0<j) (l : j<2^n)
    (e : dst s v (labelTest n j) 0 h) : Exits s h j := by
  obtain ⟨b,a⟩ := basics_of_probe e.1
  have u : Exits s h (j-1+1) := by
    apply exit_count m (by omega) b a l (.inr (by omega))
    intro t
    obtain ⟨x,g,r⟩ := (may ..).mp ((glob ..).mp e.2 t (Nat.zero_le _))
    have z : Matches v (t+1) x j n := (tags ..).mp r
    refine ⟨x,⟨g,?_⟩,z⟩
    intro q
    have d := matches_unique z (same_tag m b ((m.eqv _).refl _) q (a _)) l (by omega)
    omega
  simpa only [Nat.sub_add_cancel pos] using u

def Free (s : Slice H) (h : H) (v : Val H) (k n t : Nat) (z : H) :=
  Leaves s h z t ∧ ∀ i, i<k → ∃ y, Marked s v n h y t i ∧ ¬s (t+1) y z

theorem free_exists (m : Memory s) (u : Exits s h (k+1))
    (b : Basics s v n k h 0) (t : Nat) : ∃ z, Free s h v k n t z := by
  let f (i : Fin k) := ((b t (Nat.zero_le _)).2 i.val i.isLt).choose
  obtain ⟨z,w,q⟩ := spare m u t f
  exact ⟨z,w,fun i l =>
    ⟨f ⟨i,l⟩,((b t (Nat.zero_le _)).2 i l).choose_spec,q ⟨i,l⟩⟩⟩

variable {Z : Nat → H}

def Special (s : Slice H) (Z : Nat → H) (t : Nat) (x : H) :=
  ∃ b, t=b+1 ∧ s t x (Z b)

theorem special_iff (m : Memory s) (Z : Nat → H) (d : s t x y) :
    Special s Z t x ↔ Special s Z t y := by
  constructor <;> rintro ⟨b,q,v⟩
  · exact ⟨b,q,(m.eqv _).trans ((m.eqv _).symm d) v⟩
  exact ⟨b,q,(m.eqv _).trans d v⟩

theorem leaves_at (m : Memory s) (f : ∀ t, Free s h v k n t (Z t))
    (d : Special s Z t x) : ∃ a, t=a+1 ∧ Leaves s h x a := by
  obtain ⟨a,rfl,w⟩ := d
  exact ⟨a,rfl,(m.eqv _).trans (f a).1.1 ((m.eqv _).symm (m.back _ _ _ w)),
    fun c => (f a).1.2 ((m.eqv _).trans c w)⟩

theorem protected_mark (m : Memory s) (f : ∀ t, Free s h v k n t (Z t))
    (b : ∀ x, s 0 h x → Basics s v n k x 0)
    (a : ∀ t, Matches v t h 0 n) (l : k<2^n)
    (x : H) (d : s 0 h x) (t i : Nat) (g : i<k) :
    ∃ y, Marked s v n x y t i ∧ ∀ q, t+1≤q → ¬Special s Z q y := by
  have avoid : ∃ y, Marked s v n x y t i ∧ ¬s (t+1) y (Z t) := by
    by_cases e : s t h x
    · obtain ⟨y,⟨r,c⟩,w⟩ := (f t).2 i g
      exact ⟨y,⟨(m.eqv _).trans ((m.eqv _).symm e) r,c⟩,w⟩
    obtain ⟨y,u,q⟩ := (b x d t (Nat.zero_le _)).2 i g
    exact ⟨y,⟨u,q⟩,fun w => e ((m.eqv _).trans (f t).1.1
      ((m.eqv _).symm ((m.eqv _).trans u (m.back _ _ _ w))))⟩
  obtain ⟨y,r,w⟩ := avoid
  refine ⟨y,r,?_⟩
  intro q c u
  obtain ⟨j,rfl,z⟩ := u
  by_cases e : j=t
  · subst j;exact w z
  have d' : s (t+1) h y := earlier m
    ((m.eqv _).trans (f j).1.1 ((m.eqv _).symm (m.back _ _ _ z))) (by omega)
  exact Nat.succ_ne_zero _ (matches_unique r.2.1 (same_tag m b ((m.eqv _).refl _) d' (a _))
    (by omega) (by omega))

theorem paint_spare (m : Memory s) (u : Exits s h (k+1)) (l : k<2^n)
    (e : dst s v (LogCheck.probe k n) 0 h) :
    ∃ w, dst s w (labelTest n (k+1)) 0 h := by
  obtain ⟨b,a⟩ := basics_of_probe e
  let g := free_exists m u (b h ((m.eqv _).refl _))
  let Z := fun t => (g t).choose
  have f (t) : Free s h v k n t (Z t) := (g t).choose_spec
  let w : Val H := fun i t x => if Special s Z t x then (k+1).testBit i=true else v i t x
  have old (x : H) (t c : Nat) (d : ¬Special s Z t x) (q : Matches v t x c n) :
      Matches w t x c n := by
    intro i l
    simpa only [w,if_neg d] using q i l
  refine ⟨w,⟨(glob ..).mpr ?_,?_⟩,(glob ..).mpr ?_⟩
  · intro t _
    exact (tags ..).mpr (old h t 0 (fun u => by
      obtain ⟨i,_,r⟩ := leaves_at m f u
      exact r.2 ((m.eqv _).refl _)) (a t))
  · intro x d
    obtain ⟨j,_,r⟩ := (eventually ..).mp (e.2 x d).1
    refine ⟨?_,(glob ..).mpr ?_⟩
    · have stop : ∃ k, ∀ n, k≤n → ¬Special s Z n x := by
        by_cases y : ∃ t, Special s Z t x
        · obtain ⟨t,l⟩ := y
          obtain ⟨u,d,w⟩ := leaves_at m f l
          refine ⟨t+1,?_⟩
          intro n b p
          obtain ⟨v,e,z⟩ := leaves_at m f p
          have q := FibExt.leaves_eq m w z
          omega
        exact ⟨0,fun t _ d => y ⟨t,d⟩⟩
      obtain ⟨p,d⟩ := stop
      exact (eventually ..).mpr ⟨p+j,Nat.zero_le _,(glob ..).mpr fun t l =>
        (tags ..).mpr (old _ _ _ (d _ (by omega)) ((tags ..).mp ((glob ..).mp r t (by omega))))⟩
    intro t q
    refine ⟨(sync ..).mpr ?_,(LogCheck.request ..).mpr ?_⟩
    · intro i r h' y k
      have neq := special_iff m Z k
      by_cases z : Special s Z t x
      · simpa only [w,if_pos z,if_pos (neq.mp z)] using h'
      simpa only [w,if_neg (mt neq.mpr z)] using
        (b x d t q).1 i r (by simpa only [w,if_neg z] using h') y k
    intro i g
    obtain ⟨y,⟨p,c,z⟩,o⟩ := protected_mark m f b a l x d t i g
    exact ⟨y,p,old _ _ _ (o _ (Nat.le_refl _)) c,fun t h => old _ _ _ (o _ (by omega)) (z _ h)⟩
  intro t _
  have d : Special s Z (t+1) (Z t) := ⟨t,rfl,(m.eqv _).refl _⟩
  refine (may ..).mpr ⟨Z t,(f t).1.1,(tags ..).mpr ?_⟩
  intro i _
  simp only [w,if_pos d]

theorem label_iff (m : Memory s) (h : H) (l : 0<p) (r : 2^p<j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔ ∃ v, dst s v (labelTest (p+1) j) 0 h := by
  have pos : 0<j := by omega
  have a : j-1<2^(p+1) := by omega
  rw [interval_criterion m l (Nat.le_of_lt r) q]
  constructor
  · rintro ⟨_,b,c⟩
    obtain ⟨v,e⟩ := (LogCheck.iff_negative m h a).mp b
    have u : Exits s h (j-1+1) := by rw [Nat.sub_add_cancel pos];exact c
    simpa only [Nat.sub_add_cancel pos] using paint_spare m u a e
  rintro ⟨v,e⟩
  have n := (LogCheck.iff_negative m h a).mpr ⟨v,e.1⟩
  have z := n _ (by rw [pulse_count];omega) (Power.possible p)
  exact ⟨(Power.anchored_iff m h l).mpr z,n,label_exits m pos q e⟩

def test (p j : Nat) := if j=2^p then pulseTest p else labelTest (p+1) j

theorem test_iff (m : Memory s) (h : H) (l : 0<p) (r : 2^p≤j) (q : j<2^(p+1)) :
    LogCheck.Universal (j+p+1) s h ↔ ∃ v, dst s v (test p j) 0 h := by
  unfold test
  split
  · subst j;exact pulse_iff m h l
  exact label_iff m h l (by omega) q

theorem test_cost (r : 2^p≤j) :
    (scopes (test p j)).length=j+p+1+(if j=2^p then 0 else 1) ∧
      Encoding.depth (test p j)≤2 ∧ BitSyntax.extent (test p j)≤p+1 := by
  unfold test
  split
  · subst j
    obtain ⟨a,b,c⟩ := pulse_cost p
    exact ⟨a,Nat.le_of_eq b,c⟩
  have z : 0<j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) r
  obtain ⟨a,b,c⟩ := label_cost (n:=p+1) z (Nat.succ_pos p)
  exact ⟨by omega,b,c⟩

end Foundations.Higher.Compact
