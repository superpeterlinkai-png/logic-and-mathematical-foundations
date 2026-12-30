import ConservativeHistoryCheck
/-!
# Simultaneous explicit definitions without a time-window bound

Every new atom i has an old defining formula D i. Its equation is required
on every initially accessible history at all times. P is old. The extra
restrictions Q may mix old and new atoms. Neither P nor Q must be finite
for the elimination and conservativity theorems.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory.Definition
open Recall Recall.BForm Blocks
variable {H : Type} {s : Slice H} {v w : Val H} {h x : H}
  {A : Vocabulary} {D : Nat → BForm} {P Q : Context} {p a : BForm}

def admissible (A : Vocabulary) (D : Nat → BForm) :=
  ∀ i, A i=false → uses A (D i)=true

def erase (A : Vocabulary) (D : Nat → BForm) : BForm → BForm
  | atom i => if A i then atom i else D i
  | neg f => neg (erase A D f)
  | conj f g => conj (erase A D f) (erase A D g)
  | box f => box (erase A D f)
  | next f => next (erase A D f)
  | untilF f g => untilF (erase A D f) (erase A D g)

def assign (A : Vocabulary) (D : Nat → BForm) (s : Slice H) (v : Val H) : Val H :=
  fun i t x => if A i then v i t x else dst s v (D i) t x

def equation (i : Nat) (a : BForm) :=
  box (always (conj (implies (atom i) a) (implies a (atom i))))

def equations (A : Vocabulary) (D : Nat → BForm) : Context :=
  fun a => ∃ i, A i=false ∧ a=equation i (D i)

def expanded (A : Vocabulary) (D : Nat → BForm) (Q : Context) :=
  join (equations A D) Q

def erased (A : Vocabulary) (D : Nat → BForm) (Q : Context) : Context :=
  fun b => ∃ a, Q a ∧ erase A D a=b

theorem erase_old (d : admissible A D) (a : BForm) : uses A (erase A D a)=true := by
  induction a with
  | atom i =>
    cases z : A i with
    | true => simp [erase,uses,z]
    | false => simp [erase,z,d _ z]
  | _ => simp [erase,uses, *]

theorem fixed (D : Nat → BForm) (z : uses A a=true) : erase A D a=a := by
  induction a with
  | atom i => exact if_pos z
  | neg _ ih | next _ ih | box _ ih => rw [erase,ih z]
  | conj _ _ ih jh | untilF _ _ ih jh =>
    obtain ⟨l,k⟩ := (Bool.and_eq_true ..).mp z
    rw [erase,ih l,jh k]

theorem agrees (A : Vocabulary) (D : Nat → BForm) (s : Slice H) (v : Val H) :
    Agrees A v (assign A D s v) := fun _ e _ _ => by simp [assign,e]

theorem substitute (A : Vocabulary) (D : Nat → BForm) (s : Slice H) (v : Val H)
    (a : BForm) (t : Nat) (x : H) :
    dst s v (erase A D a) t x ↔ dst s (assign A D s v) a t x := by
  induction a generalizing t x with
  | atom i => cases e : A i <;> simp [erase,dst,e,assign]
  | _ => simp_all only [erase,dst]

theorem equation_iff (s : Slice H) (v : Val H) (h : H) (i : Nat) (a : BForm) :
    dst s v (equation i a) 0 h ↔ ∀ x, s 0 h x → ∀ t, (v i t x ↔ dst s v a t x) := by
  constructor
  · intro e x q t
    have z := (glob ..).mp (e x q) t (Nat.zero_le _)
    exact ⟨(imp ..).mp z.1,(imp ..).mp z.2⟩
  · intro e x q
    exact (glob ..).mpr fun t _ => ⟨(imp ..).mpr (e x q t).mp,(imp ..).mpr (e x q t).mpr⟩

theorem build (d : admissible A D) (s : Slice H) (h : H) (v : Val H) :
    Realizes s h (assign A D s v) (equations A D) := by
  rintro _ ⟨i,b,rfl⟩
  refine (equation_iff ..).mpr fun x _ t => ?_
  rw [assign,if_neg (by simp [b])]
  exact same_frame (agrees A D s v) (d i b) _ _

/-- This is the region on which the equations force uniqueness. -/
theorem unique (d : admissible A D) (e : Agrees A v w)
    (p : Realizes s h v (equations A D)) (q : Realizes s h w (equations A D))
    (z : s 0 h x) (t i : Nat) : v i t x ↔ w i t x := by
  cases b : A i with
  | true => exact e i b t x
  | false =>
    have u := (equation_iff ..).mp (p _ ⟨i,b,rfl⟩) x z t
    have r := (equation_iff ..).mp (q _ ⟨i,b,rfl⟩) x z t
    exact (u.trans (same_frame e (d i b) _ _)).trans r.symm

theorem read (m : Memory s) (e : Realizes s h v (equations A D))
    (a : BForm) (t : Nat) (x : H) (z : s 0 h x) :
    dst s v (erase A D a) t x ↔ dst s v a t x := by
  induction a generalizing t x with
  | atom i =>
    cases b : A i with
    | true => simp [erase,b]
    | false =>
      simp only [erase,b,Bool.false_eq_true,if_false]
      exact ((equation_iff ..).mp (e _ ⟨i,b,rfl⟩) x z t).symm
  | neg _ ih => exact not_congr (ih t x z)
  | next _ ih => exact ih _ x z
  | box _ ih =>
    have a (y : H) (w : s t x y) :=
      ih t y ((m.eqv _).trans z (past m _ _ _ _ (Nat.zero_le _) w))
    exact ⟨fun p y b => (a _ b).mp (p _ b),fun p y b => (a _ b).mpr (p _ b)⟩
  | conj _ _ ih jh => exact and_congr (ih _ _ z) (jh _ _ z)
  | untilF _ _ ih jh =>
    have l := fun t => ih t x z
    have r := fun t => jh t x z
    simp only [erase,dst,l,r]

theorem lift (d : admissible A D) (o : Over A P)
    (e : Realizes s h v (join P (erased A D Q))) :
    Realizes s h (assign A D s v) (join P (expanded A D Q)) := by
  obtain ⟨b,k⟩ := join_iff.mp e
  exact join_iff.mpr ⟨fun _ l => (same_frame (agrees A D s v) (o _ l) _ _).mp (b _ l),
    join_iff.mpr ⟨build d s h v,fun _ j =>
      (substitute ..).mp (k _ ⟨_,j,rfl⟩)⟩⟩

theorem elimination (d : admissible A D) (o : Over A P) (Q : Context) (a : BForm) :
    Entails (join P (expanded A D Q)) a ↔ Entails (join P (erased A D Q)) (erase A D a) := by
  constructor
  · intro e H s h m v b
    exact (substitute ..).mpr (e s h m _ (lift d o b))
  · intro e H s h m v b
    obtain ⟨l,k⟩ := join_iff.mp b
    obtain ⟨u,q⟩ := join_iff.mp k
    apply (read m u a 0 h ((m.eqv _).refl _)).mp
    refine e s h m v (join_iff.mpr ⟨l,?_⟩)
    rintro _ ⟨f,j,rfl⟩
    exact (read m u _ _ _ ((m.eqv _).refl _)).mpr (q _ j)

theorem needed (a : BForm) (e : Q a) :
    Entails (join P (expanded A D Q)) (erase A D a) := by
  intro H s h m v b
  obtain ⟨u,q⟩ := join_iff.mp (join_iff.mp b).2
  exact (read m u _ _ _ ((m.eqv _).refl _)).mpr (q _ e)

theorem sufficient (d : admissible A D) (o : Over A P)
    (e : ∀ a, Q a → Entails P (erase A D a)) : ModelConservative A P (expanded A D Q) := by
  intro H s h m v b
  refine ⟨_,agrees A D s v,lift d o (join_iff.mpr ⟨b,?_⟩)⟩
  rintro _ ⟨a,k,rfl⟩
  exact e a k s h m v b

theorem criterion (d : admissible A D) (o : Over A P) (Q : Context) :
    (Conservative A P (expanded A D Q) ↔ ∀ a, Q a → Entails P (erase A D a)) ∧
    (ModelConservative A P (expanded A D Q) ↔ ∀ a, Q a → Entails P (erase A D a)) := by
  have a : Conservative A P (expanded A D Q) → ∀ a, Q a → Entails P (erase A D a) :=
    fun z f e => (z _ (erase_old d f)).mp (needed f e)
  exact ⟨⟨a,fun u => model_implies (sufficient d o u)⟩,
    ⟨fun e => a (model_implies e),sufficient d o⟩⟩

/-- Every failed test is itself an old consequence added by the expansion. -/
def failed (A : Vocabulary) (D : Nat → BForm) (p : BForm) (L : List BForm) :=
  (L.map (erase A D)).filter fun a => sat (conj p (neg a))

theorem failed_iff {L : List BForm} :
    a ∈ failed A D p L ↔ erased A D (listed L) a ∧ ¬Entails (single p) a := by
  rw [failed,List.mem_filter,List.mem_map,sat_iff]
  constructor
  · rintro ⟨b,⟨H,s,v,h,m,z,k⟩⟩
    exact ⟨b,fun j => k (j s h m v (single_iff.mpr z))⟩
  · rintro ⟨b,k⟩
    refine ⟨b,Classical.byContradiction fun z => k ?_⟩
    intro H s h m v d
    exact Classical.byContradiction fun y => z ⟨H,s,v,h,m,single_iff.mp d,y⟩

theorem diagnose (d : admissible A D) (o : uses A p=true) (L : List BForm) :
    ¬Conservative A (single p) (expanded A D (listed L)) ↔
    ∃ a ∈ failed A D p L, uses A a=true ∧
      Entails (join (single p) (expanded A D (listed L))) a ∧ ¬Entails (single p) a := by
  constructor
  · intro b
    apply Classical.byContradiction
    intro z
    apply b
    apply (criterion d ((single_over ..).mpr o) _).1.mpr
    intro a e
    apply Classical.byContradiction
    intro k
    exact z ⟨_,failed_iff.mpr ⟨⟨a,e,rfl⟩,k⟩,erase_old d _,needed a e,k⟩
  · rintro ⟨a,_,z,u,k⟩ b
    exact k ((b a z).mp u)

end Foundations.ConservativeHistory.Definition
