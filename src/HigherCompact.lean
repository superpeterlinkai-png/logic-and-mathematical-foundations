import HigherDouble
/-!
# One test at the left endpoint

A marker on the next state can play two roles. Reindexed one step
earlier it gives a fresh pulse. In its original position it singles
out a zero-labelled departure from the distinguished class.
-/
set_option autoImplicit false
namespace Foundations.Higher.Compact
open Recall Recall.BForm BinaryTree FoundationsCheck ThreeSingle ThreePolarity Blocks
open LogCheck (Matches tag tags bits sync asks matches_unique)
open FibArity (possible)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {p t j n : Nat}

def flash (p : Nat) :=
  possible (next (conj (tag 0 p) (Power.pulseAt p)))

def load (p : Nat) := conj (sometimes (always (tag 0 p)))
  (always (conj (conj (bits p) (asks p (2^p-1))) (flash p)))

def pulseTest (p : Nat) :=
  always (conj (tag 0 p) (box (conj (neg (atom p)) (load p))))

theorem tag_data (n i : Nat) : scopes (tag i n)=[] ∧ Encoding.depth (tag i n)=0 ∧
    BitSyntax.extent (tag i n)≤max 1 n := by
  induction n with
  | zero => simp [tag,truth,scopes,BitSyntax.extent,Encoding.embed,Definitions.limit,Encoding.depth]
  | succ n ih =>
    unfold BitSyntax.extent at *
    cases w : i.testBit n <;> simp [tag,w,scopes,ih.1,ih.2.1,Encoding.depth,
      Encoding.embed,Definitions.limit] <;> omega

theorem b_data (n : Nat) : (scopes (bits n)).length=n ∧ Encoding.depth (bits n)≤1 ∧
    BitSyntax.extent (bits n)≤max 1 n := by
  induction n with
  | zero => simp [bits,truth,scopes,BitSyntax.extent,Encoding.embed,Definitions.limit,Encoding.depth]
  | succ n ih =>
    unfold BitSyntax.extent at *
    simp [bits,implies,scopes,ih.1,Encoding.depth,Encoding.embed,Definitions.limit] <;> omega

theorem a_data (n j : Nat) : (scopes (asks n j)).length=j ∧ Encoding.depth (asks n j)≤1 ∧
    BitSyntax.extent (asks n j)≤max 1 n := by
  induction j with
  | zero => simp [asks,truth,scopes,BitSyntax.extent,Encoding.embed,Definitions.limit,Encoding.depth];omega
  | succ j ih =>
    have x := tag_data n (j+1)
    have y := tag_data n 0
    unfold BitSyntax.extent at *
    simp [asks,possible,always,truth,scopes,ih.1,Encoding.depth,Encoding.embed,
      Definitions.limit,x.1,x.2.1,y.1,y.2.1] <;> omega

theorem pulse_cost (p : Nat) :
    (scopes (pulseTest p)).length=2^p+p+1 ∧ Encoding.depth (pulseTest p)=2 ∧
      BitSyntax.extent (pulseTest p)≤p+1 := by
  have x := tag_data p 0
  have y := b_data p
  have z := a_data p (2^p-1)
  have a : 0<2^p := Nat.pow_pos (by decide)
  unfold BitSyntax.extent at *
  simp [pulseTest,load,flash,Power.pulseAt,Power.tailMark,possible,always,sometimes,truth,scopes,
    Encoding.depth,Encoding.embed,Definitions.limit,x.1,x.2.1,y.1,z.1] <;> omega

def Basics (s : Slice H) (v : Val H) (p j : Nat) (x : H) (n : Nat) :=
  ∀ t, n≤t →
    (∀ i, i<p → v i t x → ∀ y, s t x y → v i t y) ∧
    ∀ i, i<j → ∃ y, s t x y ∧ Matches v (t+1) y (i+1) p ∧
      ∀ u, t+2≤u → Matches v u y 0 p

theorem same_low {w : Val H} (g : ∀ i, i<p → w i=v i) (x : H) (n j : Nat) :
    Matches w n x j p ↔ Matches v n x j p :=
  forall_congr' fun b => forall_congr' fun l => by rw [g b l]

theorem same_basics {w : Val H} (g : ∀ i, i<p → w i=v i) (e : Basics s v p j x n) :
    Basics s w p j x n := by
  intro t d
  refine ⟨?_,?_⟩
  · intro i l
    rw [g i l]
    exact (e t d).1 i l
  intro i l
  obtain ⟨a,b,c,f⟩ := (e t d).2 i l
  exact ⟨a,b,(same_low g ..).mpr c,fun u q => (same_low g ..).mpr (f u q)⟩

def marker : Nat → Tree → Prop
  | 0,_ => False
  | t+1,x => x.val t=some (neg (atom 0))

theorem pulse_sat (p : Nat) : FibExt.Sat (pulseTest p) := by
  let w : Val Tree := fun i => if i=p then marker else LogCheck.colors i
  have eq (i) (l : i<p) : w i=LogCheck.colors i := if_neg (Nat.ne_of_lt l)
  have high : w p=marker := if_pos rfl
  have e := LogCheck.realized (2^p-1) p
  refine ⟨_,_,w,root,Tmem,(glob ..).mpr ?_⟩
  intro t d
  refine ⟨(tags ..).mpr ((same_low eq ..).mpr ((tags ..).mp ((glob ..).mp e.1 t d))),?_⟩
  intro x b
  refine ⟨?_,?_⟩
  · change ¬ w p t x
    rw [high]
    cases t with
    | zero => exact id
    | succ t =>
      change x.val t ≠ some (neg (atom 0))
      rw [← b t (Nat.lt_succ_self _)]
      exact fun z => by cases z
  obtain ⟨a,q⟩ := e.2 x (fun _ l => by omega)
  obtain ⟨k,_,c⟩ := (eventually ..).mp a
  have g : Basics T w p (2^p-1) x 0 := same_basics eq (by
    intro n u
    have y := (glob ..).mp q n u
    exact ⟨(sync ..).mp y.1,(LogCheck.request ..).mp y.2⟩)
  refine ⟨(eventually ..).mpr ⟨k+t,by omega,(glob ..).mpr fun j l =>
      (tags ..).mpr ((same_low eq ..).mpr ((tags ..).mp ((glob ..).mp c j (by omega))))⟩,
    (glob ..).mpr ?_⟩
  intro n _
  let y := reroute x n (neg (atom 0))
  have a := g n (Nat.zero_le _)
  refine ⟨⟨(sync ..).mpr a.1,(LogCheck.request ..).mpr a.2⟩,(may ..).mpr
    ⟨y,fun _ l => (if_pos l).symm,(tags ..).mpr ((same_low eq ..).mpr ?_),?_,(glob ..).mpr ?_⟩⟩
  · intro i _
    simp [LogCheck.colors,LogCheck.number,y,reroute]
  · change w p (n+1) y
    simp [high,marker,y,reroute]
  rintro (_|i) l
  · omega
  have clear : y.val i=none := by simp [y,reroute,show ¬i<n by omega,show i≠n by omega]
  refine ⟨(tags ..).mpr ((same_low eq ..).mpr (LogCheck.blank _ clear)),?_⟩
  change ¬w p (i+1) y
  simp [high,marker,clear]

theorem same_tag (m : Memory s) (e : ∀ x, s 0 h x → Basics s v p j x 0)
    (a : s 0 h x) (b : s t x y) {i : Nat} (w : Matches v t x i p) : Matches v t y i p := by
  have u := (e x a t (Nat.zero_le _)).1
  have z := (e y (FibSplit.root m a b) t (Nat.zero_le _)).1
  intro k l
  exact Iff.trans ⟨fun g => z k l g x ((m.eqv _).symm b),fun g => u k l g y b⟩ (w k l)

theorem exit_count (m : Memory s) (l : j<2^p)
    (e : ∀ x, s 0 h x → Basics s v p j x 0) (a : ∀ t, Matches v t h 0 p)
    (b : n<2^p) (g : n=0 ∨ j<n)
    (z : ∀ t, ∃ y, FibExt.Leaves s h y t ∧ Matches v (t+1) y n p) :
    Exits s h (j+1) := by
  intro t
  let f : Fin (j+1) → Nat := fun i => if i.val<j then i.val+1 else n
  have d (i) : f i<2^p := by dsimp [f];split <;> omega
  have give (i : Fin (j+1)) : ∃ y, FibExt.Leaves s h y t ∧ Matches v (t+1) y (f i) p := by
    dsimp only [f];split
    · next k =>
      obtain ⟨y,q,c,_⟩ := (e h ((m.eqv _).refl _) t (Nat.zero_le _)).2 i.val k
      exact ⟨y,⟨q,fun u => Nat.succ_ne_zero _ (matches_unique c
        (same_tag m e ((m.eqv _).refl _) u (a _)) (by omega) (by omega))⟩,c⟩
    exact z t
  let X := fun i => (give i).choose
  refine ⟨X,fun i => (give i).choose_spec.1,?_⟩
  intro i k u
  have x : s 0 h (X i) := earlier m (give i).choose_spec.1.1 (Nat.zero_le _)
  have M := same_tag m e x u (give i).choose_spec.2
  have Y := matches_unique M (give k).choose_spec.2 (d _) (d _)
  apply Fin.ext
  dsimp only [f] at Y
  split at Y <;> split at Y <;> omega

theorem extract (e : dst s v (pulseTest p) 0 h) :
    (∀ t, Matches v t h 0 p) ∧ (∀ t x, s t h x → ¬v p t x) ∧
    (∀ x, s 0 h x → Basics s v p (2^p-1) x 0) ∧
    (∀ x, s 0 h x → ∀ t, ∃ y, s t x y ∧ Matches v (t+1) y 0 p ∧ v p (t+1) y ∧
      ∀ u, t+2≤u → Matches v u y 0 p ∧ ¬v p u y) := by
  have u := (glob ..).mp e
  refine ⟨fun t => (tags ..).mp (u t (Nat.zero_le _)).1,
    fun t x a => ((u t (Nat.zero_le _)).2 x a).1,?_,?_⟩
  · intro x a t l
    have d := ((glob ..).mp (((u 0 (Nat.zero_le _)).2 x a).2.2) t l).1
    exact ⟨(sync ..).mp d.1,(LogCheck.request ..).mp d.2⟩
  intro x a t
  obtain ⟨y,q,c,b,z⟩ := (may ..).mp
    ((glob ..).mp (((u 0 (Nat.zero_le _)).2 x a).2.2) t (Nat.zero_le _)).2
  refine ⟨y,q,(tags ..).mp c,b,?_⟩
  intro n l
  have d := (glob ..).mp z n l
  exact ⟨(tags ..).mp d.1,d.2⟩

theorem shift (m : Memory s) (e : dst s v (pulseTest p) 0 h) :
    ∃ w, dst s w (Power.check p) 0 h := by
  let w : Val _ := fun i => if i=p then (fun t => v p (t+1)) else v i
  have eq (i) (l : i<p) : w i=v i := if_neg (Nat.ne_of_lt l)
  have high (n) (x) : w p n x=v p (n+1) x := by simp [w]
  obtain ⟨a,b,c,d⟩ := extract e
  refine ⟨w,(glob ..).mpr fun n _ => ⟨(tags ..).mpr ((same_low eq ..).mpr (a _)),?_⟩,?_⟩
  · change ¬w p _ h
    rw [high]
    exact b _ _ ((m.eqv _).refl _)
  intro x r
  obtain ⟨k,l,g⟩ := (eventually ..).mp ((((glob ..).mp e 0 (Nat.zero_le _)).2 x r).2.1)
  refine ⟨(eventually ..).mpr ⟨k,l,(glob ..).mpr fun j u =>
      (tags ..).mpr ((same_low eq ..).mpr ((tags ..).mp ((glob ..).mp g j u)))⟩,(glob ..).mpr ?_⟩
  intro t l
  have q := same_basics eq (c x r) t l
  obtain ⟨y,f,z,u,v'⟩ := d x r t
  refine ⟨⟨(sync ..).mpr q.1,(LogCheck.request ..).mpr q.2⟩,
    (may ..).mpr ⟨y,f,?_,(glob ..).mpr ?_⟩⟩
  · change w p t y
    rw [high]
    exact u
  intro n l
  refine ⟨(tags ..).mpr ((same_low eq ..).mpr ?_),?_⟩
  · rcases Nat.eq_or_lt_of_le l with rfl|g
    · exact z
    exact (v' n g).1
  change ¬w p n y
  rw [high]
  exact (v' _ (by omega)).2

theorem pulse_iff (m : Memory s) (h : H) (l : 0<p) :
    LogCheck.Universal (2^p+p+1) s h ↔ ∃ v, dst s v (pulseTest p) 0 h := by
  refine ⟨fun u => u _ (Nat.le_of_eq (pulse_cost p).1) (pulse_sat p),?_⟩
  rintro ⟨v,e⟩
  have pos : 0<2^p := Nat.pow_pos (by decide)
  have y : 2^p<2^(p+1) := by rw [Nat.pow_succ];omega
  have f := shift m e
  refine (interval_criterion m l (Nat.le_refl _) y).mpr
    ⟨(Power.anchored_iff m h l).mpr f,pulse_gives_probe m f,?_⟩
  obtain ⟨a,b,c,d⟩ := extract e
  have z : Exits s h (2^p-1+1) := by
    apply exit_count m (by omega) c a pos (.inl rfl)
    intro t
    obtain ⟨x,u,g,q,_⟩ := d h ((m.eqv _).refl _) t
    exact ⟨x,⟨u,fun y => b _ _ y q⟩,g⟩
  simpa only [Nat.sub_add_cancel pos] using z

end Foundations.Higher.Compact
