import RetainUpper

set_option autoImplicit false
namespace Foundations.Machine.Interpreted
open Agency Recall Tableau
variable {I H W : Type}

/-- A class is the set of successors of one of its representatives. -/
def ClassOf (R : W → W → Prop) (C : W → Prop) :=
  ∃ x, ∀ y, C y ↔ R x y

/-- D2 in the class formulation. The intersection ranges over all agents. -/
def Joint (B : W → W → Prop) (A : I → W → W → Prop) :=
  ∀ M, ClassOf B M → ∀ F : I → W → Prop,
    (∀ i, ClassOf (A i) (F i) ∧ ∀ y, F i y → M y) → ∃ u, ∀ i, F i u

theorem representatives (i₀ : I) (B : W → W → Prop) (A : I → W → W → Prop)
    (b : Equivalence B) (a : ∀ i, Equivalence (A i))
    (sub : ∀ i x y, A i x y → B x y) :
    Joint B A ↔ ∀ x (f : I → W), (∀ i, B x (f i)) →
      ∃ u, B x u ∧ ∀ i, A i (f i) u := by
  constructor
  · intro h x f e
    obtain ⟨u,r⟩ := h (B x) ⟨x,fun _ => Iff.rfl⟩ (fun i => A i (f i))
      (fun i => ⟨⟨f i,fun _ => Iff.rfl⟩,fun y l => b.trans (e i) (sub i _ y l)⟩)
    exact ⟨u,b.trans (e i₀) (sub i₀ _ u (r i₀)),r⟩
  · rintro h M ⟨x,m⟩ F e
    let f := fun i => Classical.choose (e i).1
    have v (i : I) (y : W) : F i y ↔ A i (f i) y := Classical.choose_spec (e i).1 y
    obtain ⟨u,_,r⟩ := h x f (fun i => (m _).mp ((e i).2 _ ((v i _).mpr ((a i).refl _))))
    exact ⟨u,fun i => (v i _).mpr (r i)⟩

abbrev Point (H : Type) := H × Nat

/-- All accessibility relations are on the product, including the grand coalition. -/
structure System (I H : Type) where
  histories : Nonempty H
  r : Mode I → Point H → Point H → Prop
  atom : Nat → Point H → Prop
  boxEq : Equivalence (r .box)
  actEq : ∀ i, Equivalence (r (.stit i))
  d0 : ∀ x y, r .box x y → x.2=y.2
  d1 : ∀ i x y, r (.stit i) x y → r .box x y
  d2 : Joint (r .box) (fun i => r (.stit i))
  d3 : ∀ x y, r .grand x y ↔ ∀ i, r (.stit i) x y
  d4 : ∀ h g t, r .box (h,t+1) (g,t+1) → r .grand (h,t) (g,t)
  d5 : ∀ i x y, r (.ought i) x y → r .box x y
  d6 : ∀ i x, ∃ y, r (.ought i) x y
  d7 : ∀ i x y z, r (.ought i) x y → r (.stit i) y z → r (.ought i) x z
  d8 : ∀ i x y z, r .box x y → r (.ought i) y z → r (.ought i) x z

variable (S : System I H) (i₀ : I)

def System.holds : Formula I → Point H → Prop
  | .atom p, x => S.atom p x
  | .neg p, x => ¬ System.holds p x
  | .both p q, x => System.holds p x ∧ System.holds q x
  | .modal a p, x => ∀ y, S.r a x y → System.holds p y
  | .next p, x => System.holds p (x.1,x.2+1)
  | .untilF p q, x => ∃ t, x.2 ≤ t ∧ System.holds p (x.1,t) ∧
      ∀ j, x.2 ≤ j → j<t → System.holds q (x.1,j)

theorem System.sync (a : Mode I) (x y : Point H) (e : S.r a x y) : x.2=y.2 := by
  cases a with
  | box => exact S.d0 x y e
  | stit i => exact S.d0 x y (S.d1 i x y e)
  | ought i => exact S.d0 x y (S.d5 i x y e)
  | grand => exact S.d0 x y (S.d1 i₀ x y ((S.d3 x y).mp e i₀))

theorem slice_eqv (R : Point H → Point H → Prop) (e : Equivalence R) (n : Nat) :
    Equivalence (fun h g => R (h,n) (g,n)) :=
  ⟨fun _ => e.refl _,fun z => e.symm z,fun z w => e.trans z w⟩

def System.sliced : Model I H where
  slice n h g := S.r .box (h,n) (g,n)
  atom p n h := S.atom p (h,n)
  frame := {
    act := fun i n h g => S.r (.stit i) (h,n) (g,n)
    ought := fun i n h g => S.r (.ought i) (h,n) (g,n)
    boxEq := slice_eqv _ S.boxEq
    actEq := fun i => slice_eqv _ (S.actEq i)
    d1 := fun i _ _ _ => S.d1 i _ _
    d2 := by
      intro n h f a
      obtain ⟨⟨u,t⟩,b,w⟩ := (representatives i₀ _ _ S.boxEq S.actEq S.d1).mp S.d2
        (h,n) (fun i => (f i,n)) a
      have e : n=t := S.d0 _ _ b
      subst t
      exact ⟨u,b,w⟩
    d4 := fun n h g e => (S.d3 _ _).mp (S.d4 h g n e)
    d5 := fun i _ _ _ => S.d5 i _ _
    d6 := by
      intro i n h
      obtain ⟨⟨u,t⟩,a⟩ := S.d6 i (h,n)
      have e : n=t := S.d0 _ _ (S.d5 i _ _ a)
      subst t
      exact ⟨u,a⟩
    d7 := fun i _ _ _ _ => S.d7 i _ _ _
    d8 := fun i _ _ _ _ => S.d8 i _ _ _ }

variable (M : Model I H)

def joined (a : Mode I) (x y : Point H) := x.2=y.2 ∧ M.Rel x.2 a x.1 y.1

theorem joined_eqv (a : Mode I) (e : ∀ n, Equivalence (M.Rel n a)) :
    Equivalence (joined M a) := by
  constructor
  · exact fun _ => ⟨rfl,(e _).refl _⟩
  · rintro ⟨x,n⟩ ⟨y,t⟩ ⟨z,w⟩
    change n=t at z
    subst t
    exact ⟨rfl,(e n).symm w⟩
  · rintro ⟨x,n⟩ ⟨y,t⟩ ⟨z,k⟩ ⟨a,w⟩ ⟨b,l⟩
    change n=t at a
    change t=k at b
    subst t;subst k
    exact ⟨rfl,(e n).trans w l⟩

def assemble (i₀ : I) (M : Model I H) (h : H) : System I H where
  histories := ⟨h⟩
  r := joined M
  atom p x := M.atom p x.2 x.1
  boxEq := joined_eqv M .box M.frame.boxEq
  actEq i := joined_eqv M (.stit i) (M.frame.actEq i)
  d0 _ _ e := e.1
  d1 i _ _ e := ⟨e.1,M.frame.d1 i _ _ _ e.2⟩
  d2 := by
    apply (representatives i₀ _ _ (joined_eqv M .box M.frame.boxEq)
      (fun i => joined_eqv M (.stit i) (M.frame.actEq i))
      (fun i _ _ e => ⟨e.1,M.frame.d1 i _ _ _ e.2⟩)).mpr
    intro x f a
    obtain ⟨u,b,w⟩ := M.frame.d2 x.2 x.1 (fun i => (f i).1) (fun i => (a i).2)
    refine ⟨(u,x.2),⟨rfl,b⟩,?_⟩
    intro i
    have e : x.2=(f i).2 := (a i).1
    refine ⟨e.symm,?_⟩
    change M.frame.act i (f i).2 (f i).1 u
    rw [← e];exact w i
  d3 _ _ := ⟨fun a i => ⟨a.1,a.2 i⟩,fun a => ⟨(a i₀).1,fun i => (a i).2⟩⟩
  d4 _ _ _ a := ⟨rfl,M.frame.d4 _ _ _ a.2⟩
  d5 i _ _ e := ⟨e.1,M.frame.d5 i _ _ _ e.2⟩
  d6 i x := by
    obtain ⟨g,w⟩ := M.frame.d6 i x.2 x.1
    exact ⟨(g,x.2),rfl,w⟩
  d7 i x y z e a := by
    refine ⟨e.1.trans a.1,M.frame.d7 i x.2 x.1 y.1 z.1 e.2 ?_⟩
    rw [e.1];exact a.2
  d8 i x y z e a := by
    refine ⟨e.1.trans a.1,M.frame.d8 i x.2 x.1 y.1 z.1 e.2 ?_⟩
    rw [e.1];exact a.2

theorem System.sliced_rel (a : Mode I) (x y : Point H) :
    S.r a x y ↔ joined (S.sliced i₀) a x y := by
  have h : S.r a x y ↔ x.2=y.2 ∧ S.r a (x.1,x.2) (y.1,x.2) := by
    obtain ⟨u,t⟩ := x
    obtain ⟨v,s⟩ := y
    constructor
    · intro e
      have r : t=s := S.sync i₀ _ _ _ e
      subst s;exact ⟨rfl,e⟩
    · rintro ⟨r,e⟩
      change t=s at r
      subst s;exact e
  rw [h]
  apply and_congr_right
  intro _
  cases a with
  | grand => exact S.d3 _ _
  | _ => exact Iff.rfl

theorem holds_iff (atoms : ∀ p h n, S.atom p (h,n) ↔ M.atom p n h)
    (rel : ∀ a x y, S.r a x y ↔ joined M a x y) (p : Formula I) (h : H) (n : Nat) :
    S.holds p (h,n) ↔ M.Holds p h n := by
  induction p generalizing h n with
  | atom p => exact atoms p h n
  | neg _ ih => exact not_congr (ih h n)
  | both p q ih jh => exact and_congr (ih h n) (jh h n)
  | next _ ih => exact ih h (n+1)
  | untilF p q ih jh => simp only [System.holds,Model.Holds,Until,ih,jh]
  | modal _ _ ih =>
    constructor
    · intro u g z
      exact (ih g n).mp (u (g,n) ((rel _ _ _).mpr ⟨rfl,z⟩))
    · rintro u ⟨g,t⟩ z
      obtain ⟨e,w⟩ := (rel _ _ _).mp z
      change n=t at e
      subst t
      exact (ih g n).mpr (u g w)

theorem System.sliced_holds (p : Formula I) (h : H) (n : Nat) :
    S.holds p (h,n) ↔ (S.sliced i₀).Holds p h n :=
  holds_iff S (S.sliced i₀) (fun _ _ _ => Iff.rfl) (S.sliced_rel i₀) p h n

theorem assemble_holds (p : Formula I) (h : H) (n : Nat) :
    (assemble i₀ M h).holds p (h,n) ↔ M.Holds p h n :=
  holds_iff (assemble i₀ M h) M (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) p h n

def Sat (f : Formula I) := ∃ (H : Type) (S : System I H) (x : Point H), S.holds f x

theorem sat_iff (i₀ : I) (f : Formula I) : Sat f ↔ Tableau.Sat f := by
  constructor
  · rintro ⟨H,S,⟨h,n⟩,z⟩
    exact ⟨H,S.sliced i₀,h,n,(S.sliced_holds i₀ f h n).mp z⟩
  · rintro ⟨H,M,h,n,z⟩
    exact ⟨H,assemble i₀ M h,(h,n),(assemble_holds i₀ M f h n).mpr z⟩

theorem language_iff (xs : Word) :
    Single.language xs = true ↔ ∃ n : Nat, 0 < n ∧ ∃ f : Formula (Fin n),
      xs=BitSyntax.packet f ∧ Sat f := by
  rw [Single.language_iff]
  constructor
  · rintro ⟨n,l,f,e,z⟩
    exact ⟨n,l,f,e,(sat_iff ⟨0,l⟩ f).mpr z⟩
  · rintro ⟨n,l,f,e,z⟩
    exact ⟨n,l,f,e,(sat_iff ⟨0,l⟩ f).mp z⟩

end Foundations.Machine.Interpreted
