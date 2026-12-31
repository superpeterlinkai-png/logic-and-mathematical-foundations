import TightPassive
set_option autoImplicit false

/-!
# When the innermost counterexample requires the positive box now

Add all suffixes of the source as disjoint components. On each recorded
prefix prefer a counterexample with the positive box false one step later.
If that fails after n+1 true entries, it also fails after any longer prefix
of true entries: otherwise shift the longer example back.
-/
namespace Foundations.Tight.Exact
open Recall Recall.BForm ThreeStore Classical
variable {H : Type} {s : Slice H} {v : Val H}
  {a f q g : BForm} {h : H}

def suffixes (s : Slice H) : Slice (Nat × H) :=
  fun n x y => x.1=y.1 ∧ s (x.1+n) x.2 y.2

def shifted (v : Val H) : Val (Nat × H) := fun i n x => v i (x.1+n) x.2

theorem suffix_mem (m : Memory s) : Memory (suffixes s) := by
  refine ⟨fun t => ⟨fun x => ⟨rfl,(m.eqv _).refl _⟩,?_,?_⟩,?_⟩
  · rintro ⟨n,x⟩ ⟨k,y⟩ ⟨e,w⟩
    change n=k at e
    subst k;exact ⟨rfl,(m.eqv _).symm w⟩
  · rintro ⟨n,x⟩ ⟨k,y⟩ ⟨j,z⟩ ⟨e,w⟩ ⟨d,b⟩
    change n=k at e
    subst k;exact ⟨d,(m.eqv _).trans w b⟩
  exact fun _ _ _ e => ⟨e.1,m.back _ _ _ e.2⟩

theorem suffix_iff (s : Slice H) (v : Val H) (a : BForm) (n k : Nat) (x : H) :
    dst (suffixes s) (shifted v) a n (k,x) ↔ dst s v a (k+n) x := by
  induction a generalizing n x with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih n x)
  | conj _ _ ih jh => exact and_congr (ih n x) (jh n x)
  | next _ ih => exact ih (n+1) x
  | box _ ih =>
    constructor
    · exact fun w y l => (ih n y).mp (w (k,y) ⟨rfl,l⟩)
    rintro w ⟨j,y⟩ ⟨l,u⟩
    change k=j at l
    subst j
    exact (ih n y).mpr (w y u)
  | untilF _ _ ih jh =>
    constructor
    · rintro ⟨i,l,w,b⟩
      refine ⟨k+i,by omega,(ih i x).mp w,fun j d r => ?_⟩
      have p := (jh (j-k) x).mp (b (j-k) (by omega) (by omega))
      rwa [show k+(j-k)=j by omega] at p
    rintro ⟨i,l,w,b⟩
    refine ⟨i-k,by omega,(ih (i-k) x).mpr ?_,fun j d r => ?_⟩
    · rwa [show k+(i-k)=i by omega]
    exact (jh j x).mpr (b _ (by omega) (by omega))

def Closed (s : Slice H) (v : Val H) :=
  ∀ x n, ∃ y, ∀ a i, dst s v a i y ↔ dst s v a (n+i) x

theorem closed (s : Slice H) (v : Val H) : Closed (suffixes s) (shifted v) := by
  rintro ⟨k,x⟩ n
  refine ⟨(k+n,x),fun a i => ?_⟩
  rw [suffix_iff,suffix_iff,Nat.add_assoc]

def Priority (s : Slice H) (v : Val H) (q g : BForm) (n : Nat) (x y : H) : Prop :=
  agree (colour s v q) n x y ∧ (y≠x → ¬dst s v g n y) ∧
  ∀ z, agree (colour s v q) n x z → ¬dst s v g n z →
    ¬dst s v g n y ∧ (colour s v q (n+1) z=false → colour s v q (n+1) y=false)

theorem priority (s : Slice H) (v : Val H) (q g : BForm) (n : Nat) (x : H) :
    ∃ y, Priority s v q g n x y := by
  by_cases u : ∃ y, agree (colour s v q) n x y ∧ ¬dst s v g n y ∧ colour s v q (n+1) y=false
  · obtain ⟨y,d,e,l⟩ := u
    exact ⟨y,d,fun _ => e,fun _ _ _ => ⟨e,fun _ => l⟩⟩
  by_cases t : ∃ y, agree (colour s v q) n x y ∧ ¬dst s v g n y
  · obtain ⟨y,d,e⟩ := t
    exact ⟨y,d,fun _ => e,fun z k r => ⟨e,fun b => False.elim (u ⟨z,k,r,b⟩)⟩⟩
  exact ⟨x,fun _ _ => rfl,fun e => False.elim (e rfl),fun z k r => False.elim (t ⟨z,k,r⟩)⟩

def ForcesNow (s : Slice H) (v : Val H) (q g : BForm) :=
  ∀ n x, ¬dst s v g n x → dst s v (box q) n x

theorem lifted (u : ForcesNow s v q g) : ForcesNow (suffixes s) (shifted v) q g := by
  rintro n ⟨k,x⟩
  rw [suffix_iff,suffix_iff]
  exact u _ _

theorem colour_true {t : Nat} {x : H} :
    colour s v q t x=true ↔ dst s v (box q) t x :=
  ⟨fun e => of_decide_eq_true e,fun e => decide_eq_true e⟩

theorem locked_case (m : Memory s) (p : Plan a f q g) (r : Closed s v)
    (now : ForcesNow s v q g) (e : dst s v a 0 h) : ∃ w, dst U w a 0 base := by
  let D : Task H := ⟨h,colour s v q,fun n x => (priority s v q g n x).choose,
    fun n => (suits m v q f n h).choose⟩
  have k (n : Nat) (x : H) : Priority s v q g n x (D.ask n x) :=
    (priority s v q g n x).choose_spec
  have d : Sound D := ⟨fun n x i l => ((k n x).1 i l).symm,
    fun n i l => ((suits m v q f n h).choose_spec.1 i l).symm⟩
  have u : Locked D := by
    constructor
    · intro n x y
      exact Classical.byContradiction fun w =>
        Bool.noConfusion (y.symm.trans (((k n x).1 n (Nat.le_refl _)).trans
          (colour_true.mpr (now n _ ((k n x).2.1 w)))))
    intro n x b w t z l c j
    obtain ⟨y,vv⟩ := r (D.ask t z) (t-n)
    have same (i : Nat) : colour s v q i y=colour s v q (t-n+i) (D.ask t z) := by
      simp only [colour,decide_eq_decide]
      exact vv _ _
    have good : agree (colour s v q) n x y := by
      intro i k'
      rw [same]
      exact (b i k').trans ((c _ (by omega : t-n+i≤t)).symm.trans ((k t z).1 _ (by omega)))
    have ng : ¬dst s v g n y := by
      rw [vv,show t-n+n=t by omega]
      exact (k t z).2.1 j
    have v' := (k n x).2.2 y good ng
    cases y' : D.col (t+1) (D.ask t z)
    · have bad := same (n+1)
      rw [show t-n+(n+1)=t+1 by omega] at bad
      exact False.elim (Bool.noConfusion (w.symm.trans (v'.2 (bad.trans y'))))
    rfl
  refine deliver m p D id d (.inr u) ⟨rfl,fun _ _ => colour_true.mp,?_,?_⟩ e
  · exact fun n b => ⟨(suits m v q f n h).choose_spec.2 h (fun _ _ => rfl) b,
      fun _ z => colour_true.mpr z⟩
  intro n x z b no
  refine ⟨?_,fun _ _ i => colour_true.mpr i⟩
  obtain ⟨y,l,e⟩ : ∃ y, s n z y ∧ ¬dst s v g n y := by
    exact Classical.byContradiction fun w => no fun y l => Classical.byContradiction
      fun r => w ⟨y,l,r⟩
  exact ((k n x).2.2 y (fun i o => (b i o).trans (previous m v q l i o)) e).1

theorem active_case (m : Memory s) (p : Plan a f q g)
    (now : ForcesNow s v q g) (e : dst s v a 0 h) : ∃ w, dst U w a 0 base :=
  locked_case (suffix_mem m) p (closed s v) (lifted now)
    ((suffix_iff s v a 0 0 h).mpr e)

end Foundations.Tight.Exact
