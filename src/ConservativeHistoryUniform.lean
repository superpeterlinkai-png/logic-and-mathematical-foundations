import ConservativeHistoryAudit
/-!
# Requiring a single expansion for each observed old tuple

Inside the initial class every pair of histories agreeing on L must agree
on Y. This is a finite conjunction of ordinary history formulas. It ensures
that matching partners in a second model can be chosen independently for
each old history, including the distinguished one.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm Blocks
open FibArity (possible possible_iff)
open Window (keys within mem_unique)
variable {H G : Type} {s : Slice H} {r : Slice G} {v w : Val H} {u : Val G}
  {h x : H} {g y : G} {A : Vocabulary} {i : Nat} {p f a : BForm}
  {L Y : List BForm}

def fixes (c d : BForm) := implies (possible (conj c d)) (box (implies c d))
def every (i : Nat) (L : List BForm) := cube i (fun _ => true) L
def uniform (i : Nat) (L Y : List BForm) :=
  every i ((cubes i L).map (fun c => every i (Y.map (fixes c))))

def Uniform (L Y : List BForm) (s : Slice H) (v : Val H) (h : H) :=
  ∀ x y, s 0 h x → s 0 h y → Match L s v x s v y → Match Y s v x s v y

theorem every_map {D : Type} (s : Slice H) (v : Val H) (h : H) (i : Nat)
    (b : D → BForm) (l : List D) :
    dst s v (every i (l.map b)) 0 h ↔ ∀ d ∈ l, dst s v (b d) 0 h := by
  simp only [every,cube_iff,true_iff]
  constructor
  · exact fun e _ p => e _ (List.mem_map.mpr ⟨_,p,rfl⟩)
  · intro e a p
    obtain ⟨d,z,rfl⟩ := List.mem_map.mp p
    exact e _ z

theorem uniform_iff (s : Slice H) (v : Val H) (h : H) (i : Nat) (L Y : List BForm) :
    dst s v (uniform i L Y) 0 h ↔ Uniform L Y s v h := by
  simp only [uniform,every_map,fixes,imp,possible_iff]
  constructor
  · intro e
    have one (x y : H) (d : s 0 h x) (z : s 0 h y) (m : Match L s v x s v y)
        (a : BForm) (l : a ∈ Y) (b : dst s v a 0 x) : dst s v a 0 y := by
      obtain ⟨c,r,j⟩ := covered s v x i L
      apply (imp ..).mp (e c r a l ⟨x,d,j,b⟩ y z)
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp r
      exact (cube_iff ..).mpr fun g p => ((cube_iff ..).mp j g p).trans (m g p)
    exact fun x y d z m a l => ⟨one x y d z m a l,one y x z d m.symm a l⟩
  · rintro e c r a l ⟨x,d,j,b⟩ y z
    exact (imp ..).mpr fun k => (e x y d z (matching r j k) a l).mp b

def WindowList (L : List BForm) := ∀ a ∈ L, within 0 a=true

theorem window_cube (i : Nat) (b : Window.Profile) (d : WindowList L) :
    within 0 (cube i b L)=true := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have w := d g (.head _)
    have a := ih fun _ p => d _ (.tail _ p)
    cases z : b g <;> simp [cube,within,z,w,a]

theorem window_cubes (i : Nat) (d : WindowList L) : WindowList (cubes i L) := by
  intro a e
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
  exact window_cube i b d

theorem window_columns (A : Vocabulary) (f : BForm) : WindowList (columns A f) := by
  have d (j t n : Nat) : within n (adv t (atom j))=true := by
    induction t generalizing n with
    | zero => rfl
    | succ _ ih => exact ih _
  intro a e
  obtain ⟨⟨j,t⟩,_,rfl⟩ := List.mem_map.mp e
  exact d j t 0

theorem window_every_map {D : Type} (i : Nat) {b : D → BForm} {l : List D}
    (e : ∀ d ∈ l, within 0 (b d)=true) : within 0 (every i (l.map b))=true := by
  apply window_cube
  intro a p
  obtain ⟨d,z,rfl⟩ := List.mem_map.mp p
  exact e _ z

theorem window_uniform (i : Nat) (d : WindowList L) (e : WindowList Y) :
    within 0 (uniform i L Y)=true := by
  refine window_every_map i fun c a => window_every_map i fun y k => ?_
  have u := window_cubes i d _ a
  have z := e _ k
  simp [fixes,possible,implies,within,u,z]

/-- p is the old base. Its observed coordinates are included in L. -/
def rigid (i : Nat) (A : Vocabulary) (p f : BForm) :=
  conj f (uniform i (columns A (conj p f)) (columns (complement A) f))

theorem window_rigid (i : Nat) (A : Vocabulary) (p : BForm) (d : within 0 f=true) :
    within 0 (rigid i A p f)=true :=
  (Bool.and_eq_true ..).mpr ⟨d,window_uniform _ (window_columns _ _) (window_columns _ _)⟩

theorem agrees_match (e : Agrees A v w) (z : Over A (listed L)) (s : Slice H) (x : H) :
    Match L s v x s w x := fun a l => same_frame e (z a l) _ _

def Related (L : List BForm) (s : Slice H) (v : Val H) (h : H)
    (r : Slice G) (u : Val G) (g : G) (x : H) (y : G) :=
  s 0 h x ∧ r 0 g y ∧ Match L s v x r u y

theorem related_initial (m : Memory s) (n : Memory r) (d : Paired L s v h r u g) :
    Initial s r (Related L s v h r u g) := by
  constructor
  · intro x y z a l
    have k := (m.eqv 0).trans z.1 l
    obtain ⟨b,j,q⟩ := d.forth _ k
    exact ⟨b,(n.eqv 0).trans ((n.eqv 0).symm z.2.1) j,k,j,q⟩
  · intro x y z b l
    have j := (n.eqv 0).trans z.2.1 l
    obtain ⟨a,k,q⟩ := d.back _ j
    exact ⟨a,(m.eqv 0).trans ((m.eqv 0).symm z.1) k,k,j,q⟩

/-- Agreement on the new columns holds with *every* matching partner,
    even if a different partner was chosen to set the new atoms. -/
theorem assign (d : Paired L s v h r u g) (z : Uniform L (columns (complement A) f) r u g) :
    ∃ w, Agrees A v w ∧ ∀ x y, Related L s v h r u g x y →
      Match (columns (complement A) f) s w x r u y := by
  letI : ∀ x, Decidable (s 0 h x) := fun _ => Classical.propDecidable _
  let w : Val H := fun j t x => if A j then v j t x
    else if e : s 0 h x then u j t (d.forth _ e).choose else False
  refine ⟨w,fun _ a _ _ => by simp [w,a],?_⟩
  rintro x y ⟨e,l,q⟩ a b
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp b
  have t := (List.mem_filter.mp ((mem_unique ..).mp m)).2
  have p := (d.forth _ e).choose_spec
  have a := z _ _ p.1 l (p.2.symm.trans q) (column k) (List.mem_map.mpr ⟨_,m,rfl⟩)
  apply Iff.trans _ a
  rw [column_iff,column_iff]
  simp [w,(Bool.not_eq_true' _).mp t,e]

theorem restore (m : Memory s) (n : Memory r) (l : within 0 f=true)
    (d : Paired (columns A (conj p f)) s v h r u g) (b : dst r u (rigid i A p f) 0 g) :
    ∃ w, Agrees A v w ∧ dst s w (rigid i A p f) 0 h := by
  have z := (uniform_iff ..).mp b.2
  obtain ⟨w,a,c⟩ := assign d z
  have old := agrees_match a (columns_old A (conj p f)) s
  refine ⟨w,a,?_,(uniform_iff ..).mpr ?_⟩
  · apply (window_transfer (related_initial m n d) l _
      (show Related _ _ _ _ _ _ _ h g from ⟨(m.eqv _).refl _,(n.eqv _).refl _,d.root⟩)).mpr b.1
    intro x y j k e
    by_cases t : A k.1=true
    · have u : k ∈ keys 0 (conj p f) := List.mem_append_of_mem_right _ e
      exact column_match ((old x).symm.trans j.2.2) u t
    · exact column_match (c _ _ j) e ((Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr t))
  · intro x y dx dy q
    obtain ⟨x',tx,ex⟩ := d.forth _ dx
    obtain ⟨y',ty,ey⟩ := d.forth _ dy
    have j := ((ex.symm.trans (old x)).trans q).trans ((old y).symm.trans ey)
    exact ((c x x' ⟨dx,tx,ex⟩).trans (z _ _ tx ty j)).trans (c y y' ⟨dy,ty,ey⟩).symm

end Foundations.ConservativeHistory
