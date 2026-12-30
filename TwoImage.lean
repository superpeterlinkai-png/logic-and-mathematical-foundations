import TwoTypes
set_option autoImplicit false
namespace Foundations.Layers
open Recall Recall.BForm Encoding Polarity BinaryTree

variable {H I : Type} {s : Slice H} {v : Val H} {f : BForm}
abbrev View (H : Type) := (H → Prop) × (BForm → Prop)
def seen (s : Slice H) (v : Val H) (g : H) (t : Nat) : View H :=
  (s t g, fun a => dst s v a t g)

theorem same (m : Memory s) (t : Nat) (g w : H) : s t g=s t w ↔ s t g w := by
  constructor
  · intro e
    rw [e]
    exact (m.eqv t).refl _
  · intro e
    funext u
    exact propext ⟨(m.eqv t).trans ((m.eqv t).symm e),(m.eqv t).trans e⟩

noncomputable def image (m : Memory s) (v : Val H) : Graph (H → Prop) (View H) where
  color := Prod.fst
  lab := Prod.snd
  live := fun t q => ∃ g, q=seen s v g t
  edge := fun t x y => ∃ g, x=seen s v g t ∧ y=seen s v g (t+1)
  parent := by
    rintro n _ _ _ _ ⟨g,rfl,rfl⟩ ⟨w,rfl,rfl⟩ e
    exact (same m n g w).mpr (m.back n _ _ ((same m (n+1) _ _).mp e))
  prev := by
    rintro n _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,g,rfl,rfl⟩

theorem unfold_until (B A : Nat → Prop) (n : Nat) :
    (∃ k, n ≤ k ∧ B k ∧ ∀ j, n ≤ j → j<k → A j) ↔
    B n ∨ (A n ∧ ∃ k, n+1 ≤ k ∧ B k ∧ ∀ j, n+1 ≤ j → j<k → A j) := by
  constructor
  · rintro ⟨k,l,u,w⟩
    by_cases e : k=n
    · exact .inl (e ▸ u)
    exact .inr ⟨w _ (Nat.le_refl n) (by omega),k,by omega,u,fun j a => w j (by omega)⟩
  · rintro (b|⟨a,k,l,u,w⟩)
    · exact ⟨n,Nat.le_refl _,b,fun _ l r => False.elim (by omega)⟩
    refine ⟨k,by omega,u,fun j d c => ?_⟩
    by_cases e : j=n
    · exact e.symm ▸ a
    exact w j (by omega) c

theorem check (m : Memory s) (v : Val H) (a : BForm) : (image m v).Check a := by
  induction a with
  | atom _ => trivial
  | neg _ ih =>
    refine ⟨ih,?_⟩
    rintro t _ ⟨g,rfl⟩;exact Iff.rfl
  | conj _ _ ih jh =>
    refine ⟨ih,jh,?_⟩
    rintro t _ ⟨g,rfl⟩;exact Iff.rfl
  | next _ ih =>
    refine ⟨ih,?_⟩
    rintro t _ _ ⟨g,rfl,rfl⟩;exact Iff.rfl
  | box _ ih =>
    refine ⟨ih,?_⟩
    rintro t _ ⟨g,rfl⟩
    constructor
    · rintro z _ ⟨w,rfl⟩ e
      exact z w ((same m t _ _).mp e)
    · exact fun z w e => z _ ⟨w,rfl⟩ ((same m t g w).mpr e)
  | untilF b a ih jh =>
    refine ⟨ih,jh,?_⟩
    rintro t _ _ ⟨g,rfl,rfl⟩
    exact unfold_until (fun i => dst s v b i g) (fun i => dst s v a i g) t

theorem actual (m : Memory s) (v : Val H) (a : BForm) (g : H) (t : Nat) :
    (image m v).Good a (seen s v g) t := by
  refine ⟨fun i _ => ⟨⟨g,rfl⟩,g,rfl,rfl⟩,?_⟩
  induction a with
  | atom _ => trivial
  | neg _ ih | next _ ih | box _ ih => exact ih
  | conj _ _ ih jh => exact ⟨ih,jh⟩
  | untilF b a ih jh =>
    refine ⟨ih,jh,fun n => ?_⟩
    by_cases x : dst s v (untilF b a) n g
    · obtain ⟨k,l,d,_⟩ := x
      exact ⟨k,l,.inr d⟩
    exact ⟨n,Nat.le_refl _,.inl x⟩

theorem cover (m : Memory s) (v : Val H) (a : BForm) : (image m v).Cover a := by
  rintro t _ ⟨g,rfl⟩
  exact ⟨seen s v g,actual m v a g t,rfl⟩

/-- At each time there is just one distinguished class outside which every
    path preserves its class as an actual set, at all later times. -/
def Stationary (G : Graph (H → Prop) (View H)) (p : Nat → View H) :=
  ∀ t x y, G.edge t x y → G.color x ≠ G.color (p t) → G.color y=G.color x

theorem spine_image (m : Memory s) (v : Val H) (h : H) (b : Bool) :
    Stationary (image (spine_mem m h b) v) (seen (spine s h b) v h) := by
  rintro t _ _ ⟨g,rfl,rfl⟩ e
  have a : ¬s t h g := fun d => e ((same (spine_mem m h b) t h g).mpr
    ((spine_root m h b t g).mpr d)).symm
  exact departure m h g t a b _ (Nat.le_succ _)

theorem certificate_signed [DecidableEq I] [Tableau.Enum I] (i : I) (z : ∃ b, inside b true f) :
    Tableau.Sat (embed I f) ↔ ∃ (H : Type) (G : Graph (H → Prop) (View H)) (p : Nat → View H),
      Stationary G p ∧ G.Check f ∧ G.Cover f ∧ G.Good f p 0 ∧ G.lab (p 0) f := by
  constructor
  · intro y
    obtain ⟨S,u,w,g,b,m,e⟩ := (normal_signed i z).mp y
    have c := cover (spine_mem m g b) w f
    let G := image (spine_mem m g b) w
    -- Use the actual distinguished path, even when another path has its initial type.
    let root := seen (spine u g b) w g
    have a : G.Good f root 0 := actual _ _ _ _ _
    exact ⟨S,G,root,spine_image m w g b,check _ _ _,c,a,e⟩
  · rintro ⟨S,G,p,_,l,c,e,a⟩
    exact Graph.realize i c l (e.1 0 (Nat.le_refl _)).1 a

theorem certificate [DecidableEq I] [Tableau.Enum I] (i : I) (z : (scopes f).length ≤ 2) :
    Tableau.Sat (embed I f) ↔ ∃ (H : Type) (G : Graph (H → Prop) (View H)) (p : Nat → View H),
      Stationary G p ∧ G.Check f ∧ G.Cover f ∧ G.Good f p 0 ∧ G.lab (p 0) f :=
  certificate_signed i (unique_sign z true)
end Foundations.Layers
