import ThreeProbeFrame
set_option autoImplicit false
namespace Foundations.ThreeProbe
open Recall Recall.BForm FibExt FoundationsCheck Layers
variable {H : Type} {s : Slice H} {h : H} {t k n c b : Nat}
  {l : Tests H} {m : Memory s} {f : Graft s h k n c → H}

/-- The front part of each assigned history supplies all its observations up to n.
    The last field keeps each preselected counterexample available. -/
structure Assigned (l : Tests H) (m : Memory s) (h : H) (k n c : Nat)
    (f : Graft s h k n c → H) : Prop where
  out : ∀ x, f (.inl x)=x.val
  endDate : ∀ x, Leaves s h (f (.inr x)) n
  matchRow : ∀ x, signature l s n (f (.inr x))=signature l s k x.1.val
  keep : ∀ t p, p ∈ l → ∃ x, f x=witness m h t p

theorem assign (m : Memory s) (e : profile l s h k=profile l s h n)
    (d : (leaving l m h n).length≤c) : ∃ f, Assigned l m h k n c f := by
  let a := leaving l m h n
  let fits := fun (x : Inside s h k c) y =>
    Leaves s h y n ∧ signature l s n y=signature l s k x.1.val
  have pick (x : Inside s h k c) : ∃ y, fits x y ∧
      ∀ z, a.get? x.2.val=some z → fits x z → y=z := by
    by_cases u : ∃ y, a.get? x.2.val=some y ∧ fits x y
    · obtain ⟨y,p,q⟩ := u
      exact ⟨y,q,fun z r _ => Option.some.inj (p.symm.trans r)⟩
    obtain ⟨y,q⟩ := matching l e x.1.property
    exact ⟨y,q,fun z r w => False.elim (u ⟨z,r,w⟩)⟩
  let f : Graft s h k n c → H
    | .inl x => x.val
    | .inr x => (pick x).choose
  refine ⟨f,fun _ => rfl,fun x => (pick x).choose_spec.1.1,
    fun x => (pick x).choose_spec.1.2,fun t p b => ?_⟩
  let z := witness m h t p
  by_cases u : Leaves s h z n
  · obtain ⟨j,w⟩ := List.mem_iff_get.mp (charged l m b u)
    obtain ⟨y,q,g⟩ := matching l e.symm u
    let x : Inside s h k c := (⟨y,q⟩,⟨j.val,Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.isLt d)⟩)
    exact ⟨.inr x,(pick x).choose_spec.2 z ((List.get?_eq_get j.isLt).trans (congrArg some w))
      ⟨u,g.symm⟩⟩
  exact ⟨.inl ⟨z,u⟩,rfl⟩

theorem Assigned.early_rel (u : Assigned l m h k n c f) (d : t≤n)
    (x y : Graft s h k n c) :
    graft s h k n c t x y ↔ s t (f x) (f y) := by
  have a (z : Graft s h k n c) : s t (stem z) (f z) := by
    cases z with
    | inl z => rw [u.out]; exact (m.eqv _).refl _
    | inr z => exact earlier m (u.endDate z).1 d
  rw [early d]
  exact ⟨fun p => (m.eqv _).trans ((m.eqv _).symm (a x)) ((m.eqv _).trans p (a y)),
    fun p => (m.eqv _).trans (a x) ((m.eqv _).trans p ((m.eqv _).symm (a y)))⟩

/-- Beyond the cut, histories are taken from one of two unchanged subframes.
    The history from the donor offshoot is read at its original time. -/
def source : Graft s h k n c → H
  | .inl x => x.val
  | .inr x => x.1.val

def donorTime : Graft s h k n c → Nat → Nat
  | .inl _, t => t
  | .inr _, t => k+(t-n)

theorem donorTime_add (d : n<t) (x : Graft s h k n c) (i : Nat) :
    donorTime x (t+i)=donorTime x t + i := by
  cases x <;> simp only [donorTime] <;> omega

theorem forth {x y : Graft s h k n c} (d : n<t) (b : graft s h k n c t x y) :
    donorTime x t=donorTime y t ∧ s (donorTime x t) (source x) (source y) := by
  have e := (late d ..).mp b
  cases x <;> cases y <;> simp only [later] at e
  all_goals solve | exact ⟨rfl,e⟩ | contradiction

theorem back (m : Memory s) (d : n<t) (x : Graft s h k n c) (y : H)
    (b : s (donorTime x t) (source x) y) : ∃ w, graft s h k n c t x w ∧ source w=y := by
  cases x with
  | inl x =>
    have a : ¬Leaves s h y n := fun q => x.property (shares m q d ((m.eqv _).symm b))
    exact ⟨.inl ⟨y,a⟩,(outside ..).mpr b,rfl⟩
  | inr x =>
    have a : Leaves s h y k := shares m x.1.property (show k<k+(t-n) by omega) b
    exact ⟨.inr (⟨y,a⟩,0),(inside d ..).mpr b,rfl⟩

def splice (v : Val H) (f : Graft s h k n c → H) : Val (Graft s h k n c) :=
  fun j t x => if t≤n then v j t (f x) else v j (donorTime x t) (source x)

theorem offset {D : Type} (r : Slice D) (v : Val D) (a b : BForm) (t : Nat) (x : D) :
    dst r v (untilF a b) t x ↔
      ∃ j, dst r v a (t+j) x ∧ ∀ i, i<j → dst r v b (t+i) x := by
  constructor
  · rintro ⟨j,d,q,r⟩
    exact ⟨j-t,by rw [Nat.add_sub_of_le d];exact q,fun i e => r _ (by omega) (by omega)⟩
  · rintro ⟨j,q,r⟩
    exact ⟨t+j,Nat.le_add_right ..,q,fun i e w =>
      by have a := r (i-t) (by omega); rw [Nat.add_sub_of_le e] at a;exact a⟩

theorem suffix (m : Memory s) (v : Val H) (f : Graft s h k n c → H)
    (a : BForm) (x : Graft s h k n c) (d : n<t) :
    dst (graft s h k n c) (splice v f) a t x ↔ dst s v a (donorTime x t) (source x) := by
  induction a generalizing x t with
  | atom j => simp only [dst,splice,if_neg (Nat.not_le.mpr d)]
  | neg a ih => exact not_congr (ih _ d)
  | next a ih =>
    have r := ih x (Nat.lt_succ_of_lt d)
    rw [show donorTime x t.succ=donorTime x t + 1 from donorTime_add d x 1] at r
    exact r
  | conj a b ih jh => exact and_congr (ih _ d) (jh _ d)
  | untilF a b ih jh =>
    rw [offset,offset]
    have p (i : Nat) := ih x (Nat.lt_of_lt_of_le d (Nat.le_add_right t i))
    have q (i : Nat) := jh x (Nat.lt_of_lt_of_le d (Nat.le_add_right t i))
    simp only [p,q,donorTime_add d]
  | box a ih =>
    constructor
    · intro e y b
      obtain ⟨w,r,rfl⟩ := back m d x y b
      rw [(forth d r).1]
      exact (ih w d).mp (e w r)
    · intro e y b
      apply (ih y d).mpr
      rw [←(forth d b).1]
      exact e _ (forth d b).2

theorem cross (u : Assigned l m h k n c f) {v : Val H} {a : BForm} (p : (a,v) ∈ l)
    (x : Graft s h k n c) :
    dst (graft s h k n c) (splice v f) a (n+1) x ↔ dst s v a (n+1) (f x) := by
  rw [suffix m v f a x (Nat.lt_succ_self _)]
  cases x with
  | inl x => rw [u.out]; rfl
  | inr x =>
    simp only [donorTime,show n.succ-n=1 by omega]
    exact (read_sig l (u.matchRow x) p).symm

end Foundations.ThreeProbe