import LinearWidth
set_option autoImplicit false
namespace Foundations.Sample
open Recall Recall.BForm Layers Encoding Polarity Bridge LinearSplit
variable {H D : Type} {s : Slice H} {v : Val H} {h : H} {f : BForm}

def pull (s : Slice H) (p : D → H) : Slice D := fun t g w => s t (p g) (p w)
def atoms (v : Val H) (p : D → H) : Val D := fun i t g => v i t (p g)

theorem memory (m : Memory s) (p : D → H) : Memory (pull s p) :=
  ⟨fun t => ⟨fun _ => (m.eqv t).refl _,fun e => (m.eqv t).symm e,
    fun e d => (m.eqv t).trans e d⟩,fun t _ _ e => m.back t _ _ e⟩

def Dense (f : BForm) (s : Slice H) (v : Val H) (p : D → H) :=
  ∀ t g w, s t (p g) w → ∃ y, s t (p g) (p y) ∧ row f s v (p y) t=row f s v w t

theorem preserve {p : D → H} (z : Dense f s v p) (a : BForm) (e : In (parts f) a)
    (t : Nat) (g : D) : dst (pull s p) (atoms v p) a t g ↔ dst s v a t (p g) := by
  induction a generalizing t g with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih (fun x d => e x (.tail _ d)) _ _)
  | next _ ih => exact ih (fun x d => e x (.tail _ d)) _ _
  | box a ih =>
    have l : In (parts f) a := fun x d => e x (.tail _ d)
    refine ⟨fun b w c => ?_,fun b y c => (ih l t y).mpr (b _ c)⟩
    obtain ⟨y,q,r⟩ := z t g w c
    have u := (lookup l s v (p y) t).mpr ((ih l t y).mp (b y q))
    rw [r] at u
    exact (lookup l ..).mp u
  | conj b a ih jh =>
    exact and_congr (ih (fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d))) _ _)
      (jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d))) _ _)
  | untilF b a ih jh =>
    have u := ih (fun x d => e x (.tail _ (List.mem_append_of_mem_left _ d)))
    have w := jh (fun x d => e x (.tail _ (List.mem_append_of_mem_right _ d)))
    exact ⟨fun ⟨j,k,d,r⟩ => ⟨j,k,(u j g).mp d,fun i l q => (w i g).mp (r i l q)⟩,
      fun ⟨j,k,d,r⟩ => ⟨j,k,(u j g).mpr d,fun i l q => (w i g).mpr (r i l q)⟩⟩

abbrev Names (f : BForm) := Option (Nat × Nat × Row f)

/-- For the wider relation use the last common time.
    In the thinner relation sample only from the main class. -/
def Key (s : Slice H) (h : H) (b : Bool) (t k : Nat) (w : H) : Prop :=
  s 0 h w ∧ if b then k=0 ∧ s t h w else last s h w t=k

noncomputable def pick (f : BForm) (s : Slice H) (v : Val H) (h : H) (b : Bool) :
    Names f → H
  | none => h
  | some (t,k,q) => by
    let _ := Classical.propDecidable
    exact if d : ∃ w, Key s h b t k w ∧ row f (spine s h b) v w t=q then
      Classical.choose d else h

theorem pick_ok (f : BForm) (s : Slice H) (v : Val H) (h : H) (b : Bool) (t k : Nat) (q : Row f)
    (z : ∃ w, Key s h b t k w ∧ row f (spine s h b) v w t=q) :
    let w := pick f s v h b (some (t,k,q))
    Key s h b t k w ∧ row f (spine s h b) v w t=q := by
  dsimp only
  simp only [pick,dif_pos z]
  exact Classical.choose_spec z

theorem origin (m : Memory s) (v : Val H) (h : H) (b : Bool) (i : Names f) :
    s 0 h (pick f s v h b i) := by
  rcases i with _|⟨t,k,q⟩
  · exact (m.eqv _).refl _
  · simp only [pick]
    split
    · next z => exact (Classical.choose_spec z).1.1
    · exact (m.eqv _).refl _

theorem dense (f : BForm) (m : Memory s) (v : Val H) (h : H) (b : Bool) :
    Dense f (spine s h b) v (pick f s v h b) := by
  intro t g w d
  cases b
  · have y : s 0 h w := (d 0 (Nat.zero_le _)).mp (origin m v h false g)
    let k := last s h w t
    let q := row f (spine s h false) v w t
    obtain ⟨z,e⟩ := pick_ok f s v h false t k q ⟨w,⟨y,rfl⟩,rfl⟩
    refine ⟨some (t,k,q),fun i l => (d i l).trans ?_,e⟩
    have u : last s h (pick f s v h false (some (t,k,q))) t=last s h w t := z.2
    rw [(mark m y t).2 i l,(mark m z.1 t).2 i l,u]
  · rcases d with rfl|⟨x,y⟩
    · exact ⟨g,.inl rfl,rfl⟩
    · let q := row f (spine s h true) v w t
      obtain ⟨z,e⟩ := pick_ok f s v h true t 0 q
        ⟨w,⟨past m 0 _ _ _ (Nat.zero_le _) y,by rw [if_pos rfl];exact ⟨rfl,y⟩⟩,rfl⟩
      exact ⟨some (t,0,q),.inr ⟨x,z.2.2⟩,e⟩

end Foundations.Sample
