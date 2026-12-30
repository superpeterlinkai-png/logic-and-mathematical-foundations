import BridgeBuild
set_option autoImplicit false
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso
variable {f : BForm} {U : Nat → Pool f} {I : Type}

theorem in_port (p : Prev R U) (d : Port U) (n : Nat) (q : Row f)
    (h : level U n (some d) q) : Can (build U p) f n (some d,q) := by
  have l : d.n<n ∧ d.V (n-(d.n+1)) q := h
  obtain ⟨y,z,e⟩ := d.cov _ q l.2
  let x : Nat → State U := fun i => (some d,y (i-(d.n+1)))
  refine ⟨x,⟨?_,slide f z.2 (d.n+1) ?_⟩,congrArg (Prod.mk (some d)) e⟩
  · intro i a
    obtain ⟨b,r⟩ := z.1 (i-(d.n+1)) (by omega)
    refine ⟨⟨show d.n<i by omega,b⟩,(if_neg (show d.n≠i by omega)).symm,?_⟩
    change R (y (i-(d.n+1))) (y (i+1-(d.n+1)))
    rw [show i+1-(d.n+1)=i-(d.n+1)+1 by omega]
    exact r
  · intro i a
    change bit (y i) a ↔ bit (y (i+(d.n+1)-(d.n+1))) a
    rw [Nat.add_sub_cancel]

theorem in_main (p : Prev R U) {x : Nat → Row f} {t : Nat}
    (z : (graph bit R U p).Good f x t) :
    (build U p).Good f (fun i => (none,x i)) t :=
  ⟨fun i b => ⟨(z.1 i b).1,rfl,(z.1 i b).2⟩,slide f z.2 0 (fun _ _ => Iff.rfl)⟩

theorem leave (p : Prev R U) {n : Nat} {q : Row f} (l : U n q) (e : Exit (U n) q) :
    Can (build U p) f n (none,q) := by
  obtain ⟨V,h,y,z,c,g,r,k⟩ := e
  have cov : (graph bit R V h).Cover f := by
    intro t a b
    obtain ⟨x,d,u|u⟩ := c _ a b
    · obtain ⟨_,_,_,w⟩ := u
      exact False.elim w
    · exact ⟨x,u,d⟩
  let d : Port U := ⟨n,V,h,z,cov,k⟩
  have live : level U (n+1) (some d) (y 0) := by
    change n<n+1 ∧ V (n+1-(n+1)) (y 0)
    rw [Nat.sub_self]
    exact ⟨Nat.lt_succ_self _,(g.1 0 (Nat.zero_le _)).1⟩
  exact prepend l (show (build U p).edge n (none,q) (some d,y 0) from
    ⟨(if_pos (show d.n=n from rfl)).symm,r⟩) (in_port p d _ _ live)

theorem finite_departure (p : Prev R U) (x : Nat → Row f) (t : Nat) (l : U t (x t))
    (e : (graph bit R U p).Finishes (fun j => Exit (U j)) t x) :
    Can (build U p) f t (none,x t) := by
  obtain ⟨j,a,b,z⟩ := e
  generalize h : j-t = k
  induction k generalizing t with
  | zero =>
    have r : t=j := by omega
    subst t
    exact leave p l z
  | succ k ih =>
    have r := b t (Nat.le_refl _) (by omega)
    exact prepend (G:=build U p) (y:=(none,x (t+1))) l ⟨rfl,r.1⟩ (ih _ r.2 (by omega)
      (fun i h => b i (by omega)) (by omega))

theorem covered (p : Prev R U)
    (z : (graph bit R U p).ExitCover f (fun j => Exit (U j))) : (build U p).Cover f := by
  rintro t ⟨_|d,q⟩ h
  · obtain ⟨x,rfl,r|r⟩ := z t q h
    · exact finite_departure p x t h r
    · exact ⟨_,in_main p r,rfl⟩
  · exact in_port p d t q h

/-- A path cannot change its class after reaching a port. -/
theorem locked (p : Prev R U) (x : (build U p).Path f) (t : Nat) (d : Port U)
    (h : (x.val t).1=some d) (j : Nat) (a : t ≤ j) : (x.val j).1=some d := by
  induction a with
  | refl => exact h
  | @step i _ ih =>
    have e : (x.val i).1=parent i (x.val (i+1)).1 :=
      (x.property.1 i (Nat.zero_le _)).2.1
    rw [ih] at e
    cases u : (x.val (i+1)).1 with
    | none => rw [u] at e;cases e
    | some b =>
      rw [u] at e
      change some d=(if b.n=i then none else some b) at e
      by_cases a : b.n=i
      · rw [if_pos a] at e;cases e
      · rw [if_neg a] at e;exact e.symm

/-- Exact meaning of a successful run, with no polarity or occurrence hypothesis. -/
theorem stable_iff : Accept f ↔ ∃ (H : Type) (s : Slice H) (v : Val H) (g : H),
    Memory s ∧ Stable s g ∧ dst s v f 0 g := by
  constructor
  · rintro ⟨U,p,x,z,c,h,a⟩
    let G := build U p
    let g : G.Path f := ⟨_,in_main p h⟩
    refine ⟨_,G.rel f,G.val f,g,G.mem f,?_,
      (Graph.truth (covered p c) f (checked p z f (whole f)) (fun q => q.property.2) 0 g).mp a⟩
    intro w t e j b
    change ¬ (none : Option (Port U))=(w.val t).1 at e
    funext y
    change ((w.val j).1=(y.val j).1)=((w.val t).1=(y.val t).1)
    apply propext
    constructor
    · exact fun u => Recall.past (G.mem f) t j w y b u
    · intro u
      cases a : (w.val t).1 with
      | none => exact False.elim (e a.symm)
      | some d => exact (locked p w t d a _ b).trans (locked p y t d (u.symm.trans a) _ b).symm
  · rintro ⟨_,_,_,_,m,z,e⟩
    exact extract m z e

theorem sufficient [DecidableEq I] [Tableau.Enum I] (i : I) (e : Accept f) :
    Tableau.Sat (embed I f) := by
  obtain ⟨H,s,v,g,m,_,a⟩ := stable_iff.mp e
  rw [Tableau.initial_iff i]
  exact ⟨H,⟨s,extend I m,v⟩,g,(embed_iff ..).mpr a⟩

theorem signed [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : ∃ b, Polarity.inside b true f) : Tableau.Sat (embed I f) ↔ Accept f :=
  ⟨necessary i z,sufficient i⟩

theorem two [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : (BinaryTree.scopes f).length ≤ 2) : Tableau.Sat (embed I f) ↔ Accept f :=
  signed i (Polarity.unique_sign z true)

end Foundations.Bridge
