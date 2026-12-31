import ConservativeHistoryUniform
/-!
# Model conservation for mixed finite observation windows

A base point collapses to one representative per old tuple, retaining enough
information for p. If every base model expands, this collapsed model expands
too. Distinct tuples there cannot be identical on all old columns, so all
new columns are automatically uniform. Conversely an expansion satisfying
uniformity can be restored on the original frame. This uses an arbitrary
history-dependent assignment, without altering the old atoms at any time.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open Window (keys within)
variable {H G : Type} {s : Slice H} {r : Slice G} {v : Val H} {u : Val G}
  {h x : H} {g : G} {A : Vocabulary} {i t : Nat} {p f : BForm}
  {L : List BForm}

theorem keys_old (z : uses A p=true) (t : Nat) : ∀ k ∈ keys t p, A k.1=true := by
  induction p generalizing t with
  | atom j =>
    intro k b
    cases b with
    | head => exact z
    | tail _ a => cases a
  | neg _ ih | box _ ih => exact ih z t
  | next _ ih => exact ih z _
  | conj _ _ ih jh =>
    obtain ⟨l,b⟩ := (Bool.and_eq_true ..).mp z
    exact fun k e => (append_iff.mp e).elim (ih l _ k) (jh b _ k)
  | untilF _ _ _ _ => exact fun _ e => by cases e

def recorded (L : List BForm) (s : Slice H) (v : Val H) (x : H) : Context :=
  fun a => a ∈ L ∧ dst s v a 0 x

theorem recorded_iff : recorded L s v h=recorded L r u g ↔ Match L s v h r u g := by
  constructor
  · intro d a e
    exact ⟨fun z => ((congrFun d a).mp ⟨e,z⟩).2,fun z => ((congrFun d a).mpr ⟨e,z⟩).2⟩
  · intro b
    exact funext fun a => propext
      ⟨fun ⟨e,j⟩ => ⟨e,(b a e).mp j⟩,fun ⟨e,j⟩ => ⟨e,(b a e).mpr j⟩⟩

abbrev Snapshot (L : List BForm) (s : Slice H) (v : Val H) (h : H) :=
  {d : Context // ∃ x, s 0 h x ∧ recorded L s v x=d}

namespace Snapshot

def frame : Slice (Snapshot L s v h) := fun _ _ _ => True
theorem memory : Memory (frame (L:=L) (s:=s) (v:=v) (h:=h)) :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩

def ofHistory (L : List BForm) (v : Val H) (e : s 0 h x) : Snapshot L s v h :=
  ⟨_,x,e,rfl⟩

noncomputable def rep (y : Snapshot L s v h) := y.property.choose
noncomputable def values : Val (Snapshot L s v h) := fun i t y => v i t (rep y)

theorem represents (y : Snapshot L s v h) :
    s 0 h (rep y) ∧ recorded L s v (rep y)=y.val := y.property.choose_spec

variable {w : Val (Snapshot (columns A f) s v h)}

theorem column_values (a : Agrees A values w) (y : Snapshot (columns A f) s v h) :
    Match (columns A f) s v (rep y) frame w y := by
  intro g e
  obtain ⟨k,b,rfl⟩ := List.mem_map.mp e
  have z := (List.mem_filter.mp ((Window.mem_unique ..).mp b)).2
  rw [column_iff,column_iff]
  exact a k.1 z k.2 y

theorem same (a : Agrees A values w) (e : s 0 h x) :
    Match (columns A f) s v x frame w (ofHistory (columns A f) v e) := by
  have b := represents (ofHistory (columns A f) v e)
  exact (recorded_iff.mp b.2.symm).trans (column_values a _)

theorem paired (m : Memory s) (a : Agrees A values w) :
    Paired (columns A f) s v h frame w (ofHistory (columns A f) v ((m.eqv _).refl h)) :=
  ⟨same a _,fun _ e => ⟨_,trivial,same a e⟩,fun y _ =>
    ⟨rep y,(represents y).1,column_values a y⟩⟩

theorem determined (a : Agrees A values w) (y z : Snapshot (columns A f) s v h)
    (b : Match (columns A f) frame w y frame w z) : y=z := by
  apply Subtype.eq
  rw [←(represents y).2,←(represents z).2,recorded_iff]
  exact ((column_values a y).trans b).trans (column_values a z).symm

theorem realizes_base (m : Memory s) (o : uses A p=true) (z : within 0 p=true)
    (e : dst s v p 0 h) (f : BForm) :
    dst frame values p 0 (ofHistory (columns A (conj p f)) v ((m.eqv _).refl h)) := by
  have d := paired (v:=v) (h:=h) (A:=A) (f:=conj p f) (w:=values) m
    (fun _ _ _ _ => Iff.rfl)
  apply (window_transfer (related_initial m memory d) z _
    (show Related _ _ _ _ _ _ _ h (ofHistory _ v ((m.eqv _).refl h)) from
      ⟨(m.eqv _).refl _,trivial,d.root⟩)).mp e
  intro x y j k b
  exact column_match j.2.2 (List.mem_append_of_mem_left _ b) (keys_old o _ _ b)

end Snapshot

/-- Expansion of the model with one history per tuple gives the stronger
    uniform specification for every old model. -/
theorem force_uniform (i : Nat) (o : uses A p=true) (z : within 0 p=true) (l : within 0 f=true)
    (b : ModelConservative A (single p) (single f)) :
    ModelConservative A (single p) (single (rigid i A p f)) := by
  intro H s h m v e
  let y := Snapshot.ofHistory (columns A (conj p f)) v ((m.eqv _).refl h)
  have u := Snapshot.realizes_base m o z (single_iff.mp e) f
  obtain ⟨w,a,q⟩ := b Snapshot.frame y Snapshot.memory Snapshot.values (single_iff.mpr u)
  have j : dst Snapshot.frame w (rigid i A p f) 0 y := by
    refine ⟨single_iff.mp (join_iff.mp q).2,(uniform_iff ..).mpr ?_⟩
    intro x t _ _ d
    have c := Snapshot.determined a x t d
    subst t
    exact fun _ _ => Iff.rfl
  obtain ⟨w',c,d⟩ := restore m Snapshot.memory l (Snapshot.paired m a) j
  exact ⟨w',c,join_iff.mpr ⟨single_iff.mpr ((same_frame c o _ _).mp (single_iff.mp e)),
    single_iff.mpr d⟩⟩

/-- Every old description satisfied at the given point must still be
    realizable after a logically conservative extension. -/
theorem find_partner {P : Context} (l : A i=true) (o : Over A (listed L))
    (b : Conservative A P (single f)) (m : Memory s) (e : Realizes s h v P) :
    ∃ (D : Type) (r : Slice D) (u : Val D) (g : D),
      Memory r ∧ dst r u f 0 g ∧ Paired L s v h r u g := by
  obtain ⟨a,c,z⟩ := covered s v h i (observations i L)
  have d : FibExt.Sat (conj f a) := by
    apply Classical.byContradiction
    intro bad
    have j : Entails (join P (single f)) (neg a) := by
      intro D r g n u q p
      exact bad ⟨D,r,u,g,n,single_iff.mp (join_iff.mp q).2,p⟩
    exact (b (neg a) (descriptions_old l o a c)).mp j s h m v e z
  obtain ⟨D,r,u,g,n,w,t⟩ := d
  exact ⟨D,r,u,g,n,w,paired c z t⟩

theorem model_iff (l : A i=true) (o : uses A p=true) (z : within 0 p=true)
    (d : within 0 f=true) :
    ModelConservative A (single p) (single f) ↔
    Conservative A (single p) (single (rigid i A p f)) := by
  refine ⟨fun b => model_implies (force_uniform i o z d b),?_⟩
  intro b H s h m v e
  obtain ⟨D,r,u,g,n,w,j⟩ := find_partner l (columns_old A (conj p f)) b m e
  obtain ⟨w',c,k⟩ := restore m n d j w
  exact ⟨w',c,join_iff.mpr ⟨single_iff.mpr ((same_frame c o _ _).mp (single_iff.mp e)),
    single_iff.mpr k.1⟩⟩

def checkModel (i : Nat) (A : Vocabulary) (p f : BForm) :=
  checkConservative i A p (rigid i A p f)

theorem check_model_iff (l : A i=true) (o : uses A p=true) (z : within 0 p=true)
    (d : within 0 f=true) :
    checkModel i A p f=true ↔ ModelConservative A (single p) (single f) :=
  (check_conservative_iff l o (window_rigid i A p d)).trans (model_iff l o z d).symm

/-- On the admitted inputs return (old consequences preserved, every old
    model expandable). The second result can fail while the first holds. -/
def both (i : Nat) (A : Vocabulary) (p f : BForm) : Option (Bool × Bool) :=
  if A i && uses A p && within 0 p && within 0 f then
    some (checkConservative i A p f,checkModel i A p f)
  else none

theorem both_iff {a b : Bool} :
    both i A p f=some (a,b) ↔ A i=true ∧ uses A p=true ∧ within 0 p=true ∧ within 0 f=true ∧
      (a=true ↔ Conservative A (single p) (single f)) ∧
      (b=true ↔ ModelConservative A (single p) (single f)) := by
  rw [both]
  split
  · rename_i z
    simp only [Bool.and_eq_true] at z
    obtain ⟨⟨⟨l,o⟩,u⟩,d⟩ := z
    simp only [Option.some.injEq,Prod.mk.injEq,l,o,u,d,true_and]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨check_conservative_iff l o d,check_model_iff l o u d⟩
    · rintro ⟨q,w⟩
      exact ⟨Bool.eq_iff_iff.mpr ((check_conservative_iff l o d).trans q.symm),
        Bool.eq_iff_iff.mpr ((check_model_iff l o u d).trans w.symm)⟩
  · rename_i b
    simp only [Bool.and_eq_true] at b
    exact ⟨(fun e => by cases e),fun z =>
      False.elim (b ⟨⟨⟨z.1,z.2.1⟩,z.2.2.1⟩,z.2.2.2.1⟩)⟩

end Foundations.ConservativeHistory
