import ThreeResult
set_option autoImplicit false
namespace Foundations.Polarity
open Recall Recall.BForm Encoding BinaryTree
variable {H I : Type} {s r : Slice H} {v : Val H} {h : H} {a : BForm}

/-- All occurrences have the same sign, measured relative to the root.
    The argument of a modality may itself contain arbitrary negations. -/
def mono : Bool → BForm → Prop
  | _, .atom _ => True
  | b, .neg f => mono (!b) f
  | b, .box f => b=true ∧ mono b f
  | b, .next f => mono b f
  | b, .conj f g | b, .untilF f g => mono b f ∧ mono b g

theorem empty (z : scopes a=[]) (b : Bool) : mono b a := by
  induction a generalizing b with
  | atom _ => trivial
  | neg _ ih | next _ ih => exact ih z _
  | box _ _ => cases z
  | conj x y ih jh | untilF x y ih jh =>
    have eq : (scopes x).length + (scopes y).length = 0 := by
      rw [←List.length_append];exact congrArg List.length z
    exact ⟨ih (List.length_eq_zero.mp (by omega)) b,jh (List.length_eq_zero.mp (by omega)) b⟩

theorem single (z : (scopes a).length ≤ 1) : mono true a ∨ mono false a := by
  induction a with
  | atom _ => exact .inl trivial
  | neg f ih =>
    exact (ih z).elim (fun p => .inr p) (fun p => .inl p)
  | next _ ih => exact ih z
  | box f _ =>
    change (scopes f).length + 1 ≤ 1 at z
    exact .inl ⟨rfl,empty (List.length_eq_zero.mp (by omega)) _⟩
  | conj f g ih jh | untilF f g ih jh =>
    change (scopes f ++ scopes g).length ≤ 1 at z
    rw [List.length_append] at z
    by_cases u : (scopes f).length=0
    · have d := empty (List.length_eq_zero.mp u)
      exact (jh (by omega)).elim (fun a => .inl ⟨d _,a⟩) (fun a => .inr ⟨d _,a⟩)
    · have d := empty (a:=g) (List.length_eq_zero.mp (by omega))
      exact (ih (by omega)).elim (fun a => .inl ⟨a,d _⟩) (fun a => .inr ⟨a,d _⟩)

def Incl (s r : Slice H) := ∀ t g w, s t g w → r t g w

theorem restrict (sub : Incl s r) (v : Val H) (a : BForm) (t : Nat) (h : H) :
    (mono true a → dst r v a t h → dst s v a t h) ∧
    (mono false a → dst s v a t h → dst r v a t h) := by
  induction a generalizing t h with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih =>
    exact ⟨fun p x y => x ((ih t h).2 p y),fun p x y => x ((ih t h).1 p y)⟩
  | next _ ih => exact ih (t+1) h
  | box _ ih =>
    exact ⟨fun p x w e => (ih t w).1 p.2 (x w (sub t h w e)),fun p => Bool.noConfusion p.1⟩
  | conj _ _ ih jh =>
    exact ⟨fun p x => ⟨(ih t h).1 p.1 x.1,(jh t h).1 p.2 x.2⟩,
      fun p x => ⟨(ih t h).2 p.1 x.1,(jh t h).2 p.2 x.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun p ⟨u,l,x,y⟩ => ⟨u,l,(ih u h).1 p.1 x,fun j b e => (jh j h).1 p.2 (y j b e)⟩,
      fun p ⟨u,l,x,y⟩ => ⟨u,l,(ih u h).2 p.1 x,fun j b e => (jh j h).2 p.2 (y j b e)⟩⟩

def flat (s : Slice H) : Slice H := fun _ => s 0
def point (H : Type) : Slice H := fun _ => Eq
def FlatModel (a : BForm) := ∃ (H : Type) (s : Slice H) (v : Val H) (h : H),
    Memory s ∧ (∀ n, s n=s 0) ∧ dst s v a 0 h

theorem collapse (z : (scopes a).length ≤ 1) (m : Memory s) (ok : dst s v (box a) 0 h) :
    dst (point H) v (box a) 0 h ∨ dst (flat s) v (box a) 0 h := by
  rcases single z with b|b
  · have u : Incl (point H) s := fun t _ _ e => e ▸ (m.eqv t).refl _
    exact .inl fun g e => (restrict u v a 0 g).1 b (ok g (u 0 _ _ e))
  · have u : Incl s (flat s) := fun t g w e => past m 0 t g w (Nat.zero_le _) e
    exact .inr fun g e => (restrict u v a 0 g).2 b (ok g e)

theorem at_most_two [DecidableEq I] [Tableau.Enum I] (i : I) (z : (scopes a).length ≤ 1) :
    Tableau.Sat (embed I (box a)) ↔ FlatModel (box a) := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,g,e⟩
    have m := forget i M.frame
    rcases collapse z m ((embed_iff ..).mp e) with l|r
    · exact ⟨S,point S,M.atom,g,⟨fun _ => ⟨Eq.refl,Eq.symm,Eq.trans⟩,fun _ _ _ => id⟩,
        fun _ => rfl,l⟩
    · exact ⟨S,flat M.slice,M.atom,g,⟨fun _ => m.eqv 0,fun _ _ _ => id⟩,fun _ => rfl,r⟩
  · rintro ⟨S,u,w,g,m,_,e⟩
    exact ⟨S,⟨u,extend I m,w⟩,g,(embed_iff ..).mpr e⟩

open Three TraceGame

theorem strict_split {k : Nat} {f : Finite k 2} (m : Memory s) (ok : dst s v (full f) 0 h)
    (g : H) (e : s 0 h g) (t : Nat) :
    ∃ w, cut s t g w ∧ ¬ cut s (t+1) g w := by
  obtain ⟨w,d,l⟩ := fork_data m ok g e t (¬data v 0 (t+1) g)
  refine ⟨w,d,fun u => ?_⟩
  have q := fixed m ok g e ((t+1)*12+9) w u
  change (data v 0 (t+1) g ↔ data v 0 (t+1) w) at q
  have x := q.trans l
  exact (x.mp (Classical.byContradiction fun n => n (x.mpr n)))
    (Classical.byContradiction fun n => n (x.mpr n))

theorem no_flat {k : Nat} (f : Finite k 2) : ¬ FlatModel (full f) := by
  rintro ⟨S,u,w,g,m,c,e⟩
  obtain ⟨a,d,y⟩ := strict_split m e g ((m.eqv 0).refl _) 0
  apply y
  unfold cut at *
  exact (show u 9=u 21 by rw [c 9,c 21]) ▸ d
end Foundations.Polarity
