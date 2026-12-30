import ConservativeHistoryTypes
/-!
# Exact elimination of new letters from a finite observation window

The extension f may mix old and new letters. Its boxes are evaluated in
the initial class and it uses finite next-time offsets. No restriction on
the old premises or queries beyond their vocabulary. A change of frame is
intentional here. A given old history can have several matching partners.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open Window (Key keys within)
variable {H G : Type} {s : Slice H} {r : Slice G} {v : Val H} {u : Val G}
  {h x : H} {g y : G} {A : Vocabulary} {i t : Nat} {f a : BForm}
  {L : List BForm} {P : Context}

/-- Only the initial slices have to match to transfer a window formula. -/
structure Initial (s : Slice H) (r : Slice G) (R : H → G → Prop) : Prop where
  forth : ∀ x y, R x y → ∀ z, s 0 x z → ∃ w, r 0 y w ∧ R z w
  back : ∀ x y, R x y → ∀ w, r 0 y w → ∃ z, s 0 x z ∧ R z w

theorem window_transfer {R : H → G → Prop} (d : Initial s r R)
    (p : within t f=true)
    (e : ∀ x y, R x y → ∀ j ∈ keys t f, v j.1 j.2 x ↔ u j.1 j.2 y)
    (b : R x y) : dst s v f t x ↔ dst r u f t y := by
  induction f generalizing t x y with
  | atom i => exact e _ _ b (i,t) (.head _)
  | neg _ ih => exact not_congr (ih p e b)
  | next _ ih => exact ih p e b
  | conj a c ih jh =>
    obtain ⟨l,k⟩ := (Bool.and_eq_true ..).mp p
    exact and_congr (ih l (fun _ _ q _ z => e _ _ q _ (List.mem_append_of_mem_left _ z)) b)
      (jh k (fun _ _ q _ z => e _ _ q _ (List.mem_append_of_mem_right _ z)) b)
  | box a ih =>
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨rfl,z⟩ := p
    constructor
    · intro j w q
      obtain ⟨k,l,jk⟩ := d.back _ _ b _ q
      exact (ih z e jk).mp (j _ l)
    · intro j w q
      obtain ⟨k,l,jk⟩ := d.forth _ _ b _ q
      exact (ih z e jk).mpr (j _ l)
  | untilF _ _ _ _ => cases p

structure Pairing (L : List BForm) (s : Slice H) (v : Val H) (h : H)
    (r : Slice G) (u : Val G) (g : G) where
  first : H
  second : G
  left : s 0 h first
  right : r 0 g second
  agreed : Match L s v first r u second

namespace Pairing
abbrev frame : Slice (Pairing L s v h r u g) := fun t x y => s t x.first y.first
def values (A : Vocabulary) : Val (Pairing L s v h r u g) :=
  fun i t x => if A i then v i t x.first else u i t x.second

theorem memory (m : Memory s) : Memory (frame (L:=L) (s:=s) (v:=v) (h:=h)
    (r:=r) (u:=u) (g:=g)) :=
  ⟨fun t => ⟨fun _ => (m.eqv t).refl _,fun e => (m.eqv t).symm e,
    fun e d => (m.eqv t).trans e d⟩,fun _ _ _ e => m.back _ _ _ e⟩

theorem projection (m : Memory s) (d : Paired L s v h r u g) :
    Projection frame s (first (L:=L) (s:=s) (v:=v) (h:=h) (r:=r) (u:=u) (g:=g)) := by
  refine ⟨fun _ _ _ b => b,?_⟩
  intro t a y b
  have z := (m.eqv 0).trans a.left (past m _ _ _ _ (Nat.zero_le _) b)
  obtain ⟨x,l,k⟩ := d.forth y z
  exact ⟨⟨y,x,z,l,k⟩,b,rfl⟩

theorem initial (m : Memory s) (n : Memory r) (d : Paired L s v h r u g) :
    Initial frame r (fun x : Pairing L s v h r u g => fun y => x.second=y) := by
  constructor
  · rintro x _ rfl z _
    exact ⟨z.second,(n.eqv 0).trans ((n.eqv 0).symm x.right) z.right,rfl⟩
  · rintro x _ rfl w l
    have e := (n.eqv 0).trans x.right l
    obtain ⟨y,p,q⟩ := d.back w e
    exact ⟨⟨y,w,p,e,q⟩,(m.eqv 0).trans ((m.eqv 0).symm x.left) p,rfl⟩

theorem new_formula (m : Memory s) (n : Memory r) (d : Paired (columns A f) s v h r u g)
    (p : within 0 f=true) (x : Pairing (columns A f) s v h r u g) :
    dst frame (values A) f 0 x ↔ dst r u f 0 x.second := by
  refine window_transfer (initial m n d) p ?_ rfl
  rintro z _ rfl j e
  simp only [values]
  split
  · exact column_match z.agreed e (by assumption)
  · rfl

theorem old_formula (m : Memory s) (d : Paired L s v h r u g)
    (x : Pairing L s v h r u g) (z : uses A a=true) :
    dst frame (values A) a 0 x ↔ dst s v a 0 x.first :=
  transfer (projection m d) (fun _ p _ _ => by simp [values,p]) z _ _

end Pairing

def exclusions (i : Nat) (A : Vocabulary) (f : BForm) : List BForm :=
  (descriptions i (columns A f)).filter fun d => !(sat (conj f d))

/-- Conjunction of the negations of the descriptions f rules out. -/
def project (i : Nat) (A : Vocabulary) (f : BForm) :=
  cube i (fun _ => false) (exclusions i A f)

theorem excluded :
    a ∈ exclusions i A f ↔ a ∈ descriptions i (columns A f) ∧ ¬FibExt.Sat (conj f a) := by
  simp only [exclusions,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,Ne,sat_iff]

theorem project_old (l : A i=true) (f : BForm) : uses A (project i A f)=true :=
  cube_old l fun _ d => descriptions_old l (columns_old A f) _ (excluded.mp d).1

theorem project_iff (s : Slice H) (v : Val H) (h : H) (i : Nat) (A : Vocabulary) (f : BForm) :
    dst s v (project i A f) 0 h ↔ ∀ d ∈ exclusions i A f, ¬dst s v d 0 h := by
  simp [project,cube_iff]

/-- Necessity is sound without the window restriction. -/
theorem required (m : Memory s) (z : dst s v f 0 h) (i : Nat) (A : Vocabulary) :
    dst s v (project i A f) 0 h :=
  (project_iff ..).mpr fun _ p q => (excluded.mp p).2 ⟨_,_,_,_,m,z,q⟩

theorem partner (z : dst s v (project i A f) 0 h) :
    ∃ (D : Type) (r : Slice D) (u : Val D) (g : D),
      Memory r ∧ dst r u f 0 g ∧ Paired (columns A f) s v h r u g := by
  obtain ⟨a,e,k⟩ := covered s v h i (observations i (columns A f))
  have d : FibExt.Sat (conj f a) := Classical.byContradiction fun b =>
    (project_iff ..).mp z a (excluded.mpr ⟨e,b⟩) k
  obtain ⟨D,r,u,g,m,w,p⟩ := d
  exact ⟨D,r,u,g,m,w,paired e k p⟩

/-- The original old point and this new point agree on every old formula
    (with unrestricted temporal and historical operators). -/
theorem project_model (m : Memory s) (p : within 0 f=true)
    (z : dst s v (project i A f) 0 h) :
    ∃ (D : Type) (r : Slice D) (u : Val D) (g : D), Memory r ∧ dst r u f 0 g ∧
      ∀ a, uses A a=true → (dst r u a 0 g ↔ dst s v a 0 h) := by
  obtain ⟨D,r,u,g,n,e,d⟩ := partner z
  let x : Pairing (columns A f) s v h r u g :=
    ⟨h,g,(m.eqv 0).refl _,(n.eqv 0).refl _,d.root⟩
  exact ⟨_,_,_,x,Pairing.memory m,(Pairing.new_formula m n d p x).mpr e,
    fun _ j => Pairing.old_formula m d x j⟩

theorem eliminate (i : Nat) (o : Over A P) (z : uses A a=true)
    (p : within 0 f=true) :
    Entails (join P (single f)) a ↔ Entails (join P (single (project i A f))) a := by
  constructor
  · intro e D s h m v q
    obtain ⟨w,d⟩ := join_iff.mp q
    obtain ⟨G,r,u,g,n,j,k⟩ := project_model m p (single_iff.mp d)
    exact (k _ z).mp (e r g n u (join_iff.mpr ⟨fun _ b => (k _ (o _ b)).mpr (w _ b),
      single_iff.mpr j⟩))
  · intro e D s h m v q
    obtain ⟨w,d⟩ := join_iff.mp q
    exact e s h m v (join_iff.mpr ⟨w,single_iff.mpr (required m (single_iff.mp d) i A)⟩)

theorem conservative_iff (l : A i=true) (o : Over A P) (p : within 0 f=true) :
    Conservative A P (single f) ↔ Entails P (project i A f) := by
  constructor
  · intro e
    exact (e _ (project_old l f)).mp fun _ _ m _ q =>
      required m (single_iff.mp (join_iff.mp q).2) _ _
  · intro e a z
    rw [eliminate i o z p]
    refine ⟨?_,weaken⟩
    intro q D s h m v w
    exact q s h m v (join_iff.mpr ⟨w,single_iff.mpr (e s h m v w)⟩)

end Foundations.ConservativeHistory
