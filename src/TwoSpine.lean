import OneScope
set_option autoImplicit false

namespace Foundations.Polarity
open Recall Recall.BForm Encoding BinaryTree
variable {H I : Type} {s r : Slice H} {v : Val H} {h : H} {a : BForm}

/-- Inspect only the occurrences strictly inside another box. -/
def inside (b : Bool) : Bool → BForm → Prop
  | _, .atom _ => True
  | p, .neg f => inside b (!p) f
  | p, .box f => mono (p == b) f
  | p, .next f => inside b p f
  | p, .conj f g | p, .untilF f g => inside b p f ∧ inside b p g

theorem no_inner (z : (scopes a).length ≤ 1) (b p : Bool) : inside b p a := by
  induction a generalizing p with
  | atom _ => trivial
  | box f _ =>
    change (scopes f).length + 1 ≤ 1 at z
    exact empty (List.length_eq_zero.mp (by omega)) _
  | neg _ ih | next _ ih => exact ih z _
  | conj x y ih jh | untilF x y ih jh =>
    change (scopes x ++ scopes y).length ≤ 1 at z
    rw [List.length_append] at z
    exact ⟨ih (by omega) _,jh (by omega) _⟩

theorem unique_sign (z : (scopes a).length ≤ 2) (p : Bool) : ∃ b, inside b p a := by
  induction a generalizing p with
  | atom _ => exact ⟨true,trivial⟩
  | neg _ ih => exact ih z (!p)
  | next _ ih => exact ih z p
  | box f _ =>
    change (scopes f).length + 1 ≤ 2 at z
    rcases single (a:=f) (by omega) with q|q
    · exact ⟨p,by cases p <;> exact q⟩
    · exact ⟨!p,by cases p <;> exact q⟩
  | conj x y ih jh | untilF x y ih jh =>
    change (scopes x ++ scopes y).length ≤ 2 at z
    rw [List.length_append] at z
    by_cases u : (scopes x).length ≤ 1
    · obtain ⟨b,q⟩ := jh (by omega) p
      exact ⟨b,no_inner u b p,q⟩
    · obtain ⟨b,q⟩ := ih (by omega) p
      exact ⟨b,q,no_inner (a:=y) (by omega) b p⟩

/-- Freeze a cohort at departure. The alternative immediately separates
    every departing path. Both leave exactly the old root class. -/
def spine (s : Slice H) (h : H) (b : Bool) : Slice H :=
  if b then fun t g w => g=w ∨ (s t h g ∧ s t h w)
  else fun t g w => ∀ j, j ≤ t → (s j h g ↔ s j h w)

theorem spine_mem (m : Memory s) (h : H) (b : Bool) : Memory (spine s h b) := by
  cases b
  · refine ⟨fun _ => ⟨fun _ _ _ => Iff.rfl,fun e j u => (e j u).symm,
      fun e d j u => (e j u).trans (d j u)⟩,fun _ _ _ e j u => e j (Nat.le_succ_of_le u)⟩
  · constructor
    · intro n
      refine ⟨fun _ => .inl rfl,?_,?_⟩
      · rintro g w (e|e)
        exact .inl e.symm
        exact .inr e.symm
      · rintro g w u (rfl|e) d
        · exact d
        rcases d with rfl|d
        · exact .inr e
        · exact .inr ⟨e.1,d.2⟩
    · rintro t g w (e|e)
      exact .inl e
      exact .inr ⟨m.back t _ _ e.1,m.back t _ _ e.2⟩

theorem spine_root (m : Memory s) (h : H) (b : Bool) (t : Nat) (g : H) :
    spine s h b t h g ↔ s t h g := by
  cases b
  · exact ⟨fun e => (e t (Nat.le_refl _)).mp ((m.eqv t).refl h),
      fun e j u => ⟨fun _ => past m _ _ _ _ u e,fun _ => (m.eqv j).refl h⟩⟩
  · exact ⟨fun d => d.elim (fun e => e ▸ (m.eqv t).refl _) And.right,
      fun e => .inr ⟨(m.eqv t).refl h,e⟩⟩

theorem thin (m : Memory s) (h : H) : Incl (spine s h true) s := by
  rintro t g w (rfl|e)
  · exact (m.eqv t).refl _
  exact (m.eqv t).trans ((m.eqv t).symm e.1) e.2

theorem wide (m : Memory s) (h : H) : Incl s (spine s h false) := by
  intro t g w e j u
  have d := past m _ _ _ _ u e
  exact ⟨fun l => (m.eqv j).trans l d,fun l => (m.eqv j).trans l ((m.eqv j).symm d)⟩

theorem spine_transfer (m : Memory s) (v : Val H) (h : H) (b : Bool) (a : BForm) (t : Nat) :
    (inside b true a → dst s v a t h → dst (spine s h b) v a t h) ∧
    (inside b false a → dst (spine s h b) v a t h → dst s v a t h) := by
  induction a generalizing t with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e u => e ((ih t).2 z u),fun z e u => e ((ih t).1 z u)⟩
  | next _ ih => exact ih _
  | box f _ =>
    cases b
    · exact ⟨fun z e g u => (restrict (wide m h) v f t g).2 z (e g ((spine_root m h false t g).mp u)),
        fun z e g u => (restrict (wide m h) v f t g).1 z (e g ((spine_root m h false t g).mpr u))⟩
    · exact ⟨fun z e g u => (restrict (thin m h) v f t g).1 z (e g ((spine_root m h true t g).mp u)),
        fun z e g u => (restrict (thin m h) v f t g).2 z (e g ((spine_root m h true t g).mpr u))⟩
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih t).1 z.1 e.1,(jh t).1 z.2 e.2⟩,
      fun z e => ⟨(ih t).2 z.1 e.1,(jh t).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,u⟩ => ⟨n,l,(ih n).1 z.1 e,fun j d c => (jh j).1 z.2 (u j d c)⟩,
      fun z ⟨n,l,e,u⟩ => ⟨n,l,(ih n).2 z.1 e,fun j d c => (jh j).2 z.2 (u j d c)⟩⟩

theorem departure (m : Memory s) (h g : H) (t : Nat) (d : ¬s t h g) (b : Bool) (u : Nat)
    (e : t ≤ u) : spine s h b u g=spine s h b t g := by
  have gone (j : Nat) (a : t ≤ j) : ¬s j h g := fun y => d (past m _ _ _ _ a y)
  funext w
  apply propext
  cases b
  · constructor
    · exact fun x j l => x j (Nat.le_trans l e)
    · intro x j _
      by_cases l : j ≤ t
      · exact x j l
      · have a := Nat.le_of_not_ge l
        exact ⟨fun y => False.elim (gone j a y),fun y =>
          False.elim (d ((x t (Nat.le_refl _)).mpr (past m _ _ _ _ a y)))⟩
  · exact ⟨fun x => .inl (x.resolve_right fun y => gone u e y.1),
      fun x => .inl (x.resolve_right fun y => d y.1)⟩

theorem normal_signed [DecidableEq I] [Tableau.Enum I] (i : I) (z : ∃ b, inside b true a) :
    Tableau.Sat (embed I a) ↔ ∃ (S : Type) (u : Slice S) (w : Val S) (g : S) (b : Bool),
      Memory u ∧ dst (spine u g b) w a 0 g := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,g,e⟩
    have m := forget i M.frame
    obtain ⟨b,y⟩ := z
    exact ⟨S,M.slice,M.atom,g,b,m,(spine_transfer m _ _ b _ _).1 y ((embed_iff ..).mp e)⟩
  · rintro ⟨S,u,w,g,b,m,e⟩
    exact ⟨S,⟨_,extend I (spine_mem m g b),w⟩,g,(embed_iff ..).mpr e⟩

theorem normal [DecidableEq I] [Tableau.Enum I] (i : I) (z : (scopes a).length ≤ 2) :
    Tableau.Sat (embed I a) ↔ ∃ (S : Type) (u : Slice S) (w : Val S) (g : S) (b : Bool),
      Memory u ∧ dst (spine u g b) w a 0 g :=
  normal_signed i (unique_sign z true)
end Foundations.Polarity
