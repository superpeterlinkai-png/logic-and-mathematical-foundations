import ThreeProbeSplice
import ThreeStore
set_option autoImplicit false

namespace Foundations.ThreeProbe
open Recall Recall.BForm FibExt FoundationsCheck BinaryTree Classical
open ThreeStore (Name U line cap mem positive)
abbrev origin := ThreeStore.base
abbrev Branch (n : Nat) := {x // Leaves U origin x n}
variable {x y : Name} {k n t b c : Nat}

/-- Cutting off the initial zeros before the first nonzero edge and
    reinstating a different number of initial zeros. -/
def move (n k : Nat) (x : Path) : Path :=
  fun i => if i<k then false else x (n+(i-k))

theorem move_read (n k : Nat) (x : Path) (i : Nat) :
    move n k x (k+i)=x (n+i) := by
  simp only [move,if_neg (show ¬k+i<k by omega),show k+i-k=i by omega]

theorem move_back (p : Leaves U origin x n) (k : Nat) :
    move k n (move n k x.bits)=x.bits := by
  funext j
  by_cases d : j<n
  · exact (if_pos d).trans (p.1 j d)
  have a := move_read k n (move n k x.bits) (j-n)
  rw [move_read n k x.bits,show n+(j-n)=j by omega] at a
  exact a

theorem first_bit (p : Leaves U origin x n) : x.bits n=true := by
  have z : x.bits n≠false := by
    intro e
    apply p.2
    intro i d
    by_cases q : i=n
    · subst i;exact e.symm
    exact p.1 _ (by omega)
  cases a : x.bits n
  · exact False.elim (z a)
  · rfl

theorem capacity (n : Nat) : n+1≤cap line (n+1) := by
  induction n with
  | zero => exact positive _ _
  | succ n ih =>
    rw [cap,if_pos ((prefix_mem.eqv _).refl _)]
    omega

theorem move_to (p : Leaves U origin x n) (k i : Nat) (d : i<k+1) :
    ∃ y : Name, Leaves U origin y k ∧ y.bits=move n k x.bits ∧ y.slot=i := by
  let z := move n k x.bits
  have e : through k line z := fun _ a => (if_pos a).symm
  have a : ∃ m, ∀ j, m≤j → z j=false := by
    obtain ⟨m,w⟩ := x.finite
    exact ⟨k+m,fun j u => (if_neg (show ¬j<k by omega)).trans (w _ (by omega))⟩
  have f : i<cap z (k+1) := by
    rw [←ThreeStore.cap_eq e]
    exact Nat.lt_of_lt_of_le d (capacity _)
  let y : Name := ⟨z,i,a,⟨k+1,f⟩⟩
  refine ⟨y,⟨e,fun q => ?_⟩,rfl,rfl⟩
  have w : false=move n k x.bits k := q k (Nat.lt_succ_self _)
  exact Bool.false_ne_true (w.trans ((move_read n k x.bits 0).trans (first_bit p)))

theorem move_rel (p : Leaves U origin x n) (q : Leaves U origin y n)
    (d : n<t) (k : Nat) :
    through (k+(t-n)) (move n k x.bits) (move n k y.bits) ↔ U t x y := by
  constructor
  · intro w i l
    by_cases b : i<n
    · exact (p.1 i b).symm.trans (q.1 i b)
    have a := w (k+(i-n)) (by omega)
    rw [move_read,move_read,show n+(i-n)=i by omega] at a
    exact a
  intro w i l
  by_cases b : i<k
  · simp only [move,if_pos b]
  simp only [move,if_neg b]
  exact w _ (by omega)

/-- Every copy in the transplanted offshoot has a preimage on the original
    ray. Extra names may be sent to any copy on their corresponding ray. -/
theorem resize (u : Bound U origin k b) (d : b*(c+1)<n+1) :
    ∃ f : Branch n → Inside U origin k c,
      (∀ x, (f x).1.val.bits=move n k x.val.bits) ∧ ∀ y, ∃ x, f x=y := by
  obtain ⟨code,inj⟩ := u
  let tag := fun y : Inside U origin k c => Sample.block (code y.1.val) y.2
  let Fits := fun (x : Branch n) (y : Inside U origin k c) =>
    y.1.val.bits=move n k x.val.bits
  have choose (x : Branch n) : ∃ y, Fits x y ∧
      ∀ z, Fits x z → (tag z).val=x.val.slot → y=z := by
    by_cases a : ∃ y, Fits x y ∧ (tag y).val=x.val.slot
    · obtain ⟨y,e,g⟩ := a
      refine ⟨y,e,fun z w v => ?_⟩
      have r : tag y=tag z := Fin.ext (g.trans v.symm)
      obtain ⟨j,l⟩ := Sample.block_inj r
      have equal : y.1.val.bits=z.1.val.bits := e.trans w.symm
      have rel (t : Nat) : U t y.1.val z.1.val := fun i _ => congrFun equal i
      exact Prod.ext (Subtype.eq (inj _ _ y.1.property z.1.property rel j)) l
    obtain ⟨y,e,g,_⟩ := move_to x.property k 0 (Nat.zero_lt_succ _)
    exact ⟨(⟨y,e⟩,0),g,fun z w v => False.elim (a ⟨z,w,v⟩)⟩
  refine ⟨fun x => (choose x).choose,fun x => (choose x).choose_spec.1,fun y => ?_⟩
  obtain ⟨x,p,q,r⟩ := move_to y.1.property n (tag y).val (Nat.lt_trans (tag y).isLt d)
  refine ⟨⟨x,p⟩,(choose ⟨x,p⟩).choose_spec.2 y ?_ r.symm⟩
  change y.1.val.bits=move n k x.bits
  rw [q,move_back y.1.property]

/-- A surjective map preserving and reflecting equivalence at every time. -/
theorem retract (u : Bound U origin k b) (d : b*(c+1)<n+1) :
    ∃ p : Name → Graft U origin k n c, p origin=base mem origin k n c ∧
      (∀ t x y, graft U origin k n c t (p x) (p y) ↔ U t x y) ∧ ∀ z, ∃ x, p x=z := by
  obtain ⟨f,r,w⟩ := resize u d
  let p : Name → Graft U origin k n c := fun x =>
    if e : Leaves U origin x n then .inr (f ⟨x,e⟩) else .inl ⟨x,e⟩
  have left (x : Name) (a : ¬ Leaves U origin x n) : p x=.inl ⟨x,a⟩ := dif_neg a
  have right (x : Name) (a : Leaves U origin x n) : p x=.inr (f ⟨x,a⟩) := dif_pos a
  have z (x : Name) : U n (stem (p x)) x := by
    by_cases a : Leaves U origin x n
    · rw [right x a]; exact a.1
    rw [left x a];exact (mem.eqv _).refl _
  refine ⟨p,left origin (fun a => a.2 ((mem.eqv _).refl _)),?_,?_⟩
  · intro t x y
    by_cases l : t≤n
    · rw [early l]
      have a := earlier mem (z x) l
      have b := earlier mem (z y) l
      exact ⟨fun e => (mem.eqv _).trans ((mem.eqv _).symm a) ((mem.eqv _).trans e b),
        fun e => (mem.eqv _).trans a ((mem.eqv _).trans e ((mem.eqv _).symm b))⟩
    have t' : n<t := Nat.lt_of_not_ge l
    by_cases a : Leaves U origin x n
    · rw [right x a]
      by_cases g : Leaves U origin y n
      · rw [right y g,inside t']
        unfold U
        rw [r,r]
        exact move_rel a g t' k
      rw [left y g,late t']
      exact ⟨fun e => False.elim e,fun e => False.elim (g (shares mem a t' e))⟩
    rw [left x a]
    by_cases g : Leaves U origin y n
    · rw [right y g,late t']
      exact ⟨fun e => False.elim e,fun e => False.elim (a (shares mem g t' ((mem.eqv _).symm e)))⟩
    rw [left y g]
    exact outside ..
  · intro z
    cases z with
    | inl z => exact ⟨z.val,left _ z.property⟩
    | inr z =>
      obtain ⟨x,e⟩ := w z
      exact ⟨x.val,(right _ x.property).trans (congrArg Sum.inr e)⟩

theorem pullback (u : Bound U origin k b) (d : b*(c+1)<n+1) :
    ∃ p : Val (Graft U origin k n c) → Val Name, ∀ v a,
      dst U (p v) a 0 origin ↔
        dst (graft U origin k n c) v a 0 (base mem origin k n c) := by
  obtain ⟨p,e,r,w⟩ := retract u d
  have fw : Down (graft U origin k n c) U p := fun t x y => (r t x y).mpr
  have bw : Up (graft U origin k n c) U p := by
    intro t x y l
    obtain ⟨z,rfl⟩ := w y
    exact ⟨z,(r t x z).mp l,rfl⟩
  refine ⟨fun v => Sample.atoms v p,fun v a => ?_⟩
  rw [morph fw bw v a 0 origin,e]

end Foundations.ThreeProbe