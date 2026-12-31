import TightLocked
set_option autoImplicit false

/-!
# A counterexample with no present positive obligation

Keep every outer witness on the distinguished ray. At each step place
a copy of the counterexample in the newly departing subtree. The inner
positive box can be required only after that subtree has separated.
-/
namespace Foundations.Tight.Exact
open Recall Recall.BForm BinaryTree ThreePolarity Classical
open ThreeStore (line pad before bit after)
variable {H : Type} {s : Slice H} {v : Val H} {w : Val Name}
  {a f q g : BForm} {h : H} {x : Name} {n j : Nat}

theorem large (n : Nat) : cap line n=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cap,if_pos ((prefix_mem.eqv _).refl _),ih]

def center (j : Nat) : Name :=
  ⟨line,j,⟨0,fun _ _ => rfl⟩,⟨j+1,by rw [large];omega⟩⟩

def exit (n : Nat) : Name :=
  ⟨pad line n true,0,⟨n+1,after _ _ _⟩,⟨1,first_cap _⟩⟩

def Away (n : Nat) (x : Name) := U (n+1) (exit n) x

theorem away_bit (u : Away n x) : x.bits n=true :=
  (u n (Nat.lt_succ_self _)).symm.trans (bit ..)

theorem away_unique (u : Away n x) (d : Away j x) : n=j := by
  have b (n j : Nat) (p : Away n x) (q : Away j x) (l : n<j) : False := by
    have r : false=x.bits n := ((before line j true) n l).trans (q n (by omega))
    exact Bool.noConfusion (r.trans (away_bit p))
  exact Nat.le_antisymm (Nat.le_of_not_lt (b _ _ d u)) (Nat.le_of_not_lt (b _ _ u d))

def Chain (f q g : BForm) :=
  outer true f=[] ∧ Bare q ∧ outer false g=[] ∧ All (· = q) (outer true g)

theorem move_failure (m : Memory s) (p : Chain f q g)
    (k : Nat) (z : H) (e : ¬dst s v g k z) (b : ¬dst s v (box q) k z)
    (n : Nat) (d : ∀ y, Away n y → ∀ i t, v i (k+t) z ↔ w i (n+t) y) :
    ¬dst U w g n (exit n) := by
  have vv (y : Name) (l : Away n y) :
      ∀ i t, shifted v i t (k,z) ↔ shifted w i t (n,y) := d y l
  have r : PositiveAt (suffixes U) (suffixes s) (shifted v) (k,z) (shifted w)
      (n,exit n) (box q) := by
    intro t src
    cases t with
    | zero => exact False.elim (b ((suffix_iff s v (box q) 0 k z).mp src))
    | succ t =>
      rintro ⟨i,y⟩ ⟨eq,rel⟩
      change n=i at eq
      subst i
      have l : Away n y := past mem (n+1) (n+(t+1)) _ _ (by omega) rel
      exact (outside_on (r:=suffixes U) (s:=suffixes s) (vv y l) q).1
        (nil p.2.1.1) (nil p.2.1.2) (t+1) (src _ (((suffix_mem m).eqv _).refl _))
  have rr := (outside_on (r:=suffixes U) (s:=suffixes s)
    (vv (exit n) ((mem.eqv _).refl _)) g).2 (nil p.2.2.1) (all_of p.2.2.2 r)
  exact fun h => e ((suffix_iff _ _ _ 0 k z).mp
    (rr 0 ((suffix_iff _ _ _ 0 n (exit n)).mpr h)))

theorem escape_case (m : Memory s) (p : Plan a f q g)
    (c : Chain f q g) (u : ¬ForcesNow s v q g) (e : dst s v a 0 h) :
    ∃ w, dst U w a 0 base := by
  obtain ⟨k,z,b,r⟩ : ∃ k z, ¬dst s v g k z ∧ ¬dst s v (box q) k z :=
    Classical.byContradiction fun bad => u fun k z w => Classical.byContradiction
      fun y => bad ⟨k,z,w,y⟩
  let who : Nat → H
    | 0 => h
    | t+1 => (ThreeStore.suits m v q f t h).choose
  let w : Val Name := fun i t x =>
    if d : ∃ n, Away n x then v i (k+(t-d.choose)) z else v i t (who x.slot)
  have off (n : Nat) : ¬dst U w g n (exit n) := by
    apply move_failure m c k z b r
    intro y l i t
    have d : ∃ j, Away j y := ⟨n,l⟩
    simp only [w,dif_pos d,away_unique d.choose_spec l,Nat.add_sub_cancel_left]
  have same (j i t : Nat) : v i t (who j) ↔ w i t (center j) := by
    have d : ¬∃ n, Away n (center j) :=
      fun ⟨_,l⟩ => Bool.noConfusion (away_bit l)
    simp only [w,dif_neg d]
    exact Iff.rfl
  have inner (j : Nat) : Minus s v (who j) w (center j) (box g) :=
    fun t a => False.elim (off t (a _ (before _ _ _)))
  have root : Minus s v h w base (box f) := by
    intro t w'
    apply Classical.byContradiction
    intro no
    have bad : ¬dst s v f t (who (t+1)) :=
      (ThreeStore.suits m v q f t h).choose_spec.2 h (fun _ _ => rfl) no
    exact bad ((outside (same (t+1)) f).2 (all_of p.body.fn (inner (t+1))) (nil c.1)
      t (w' (center (t+1)) ((prefix_mem.eqv _).refl _)))
  exact ⟨w,root_ok p (same 0) root (inner 0) 0 e⟩

end Foundations.Tight.Exact
