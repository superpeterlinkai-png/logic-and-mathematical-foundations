import ConservativeHistorySynthesis
/-!
# A failed table yields a smallest old countermodel for its description

One history per realized old tuple suffices. Every model with the same
description has at least as many histories in its initial class. Minimality
is relative to this description, not to all possible failed descriptions.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open FibArity (possible possible_iff)
open Window (Profile within)
variable {H G : Type} {s : Slice H} {r : Slice G} {v : Val H} {u : Val G}
  {h x : H} {g y : G} {A : Vocabulary} {i : Nat} {p f : BForm}
  {L : List BForm} {b : Profile}

theorem match_cube (j : Match L s v x r u y) {c : BForm} (d : c ∈ cubes i L) :
    dst s v c 0 x ↔ dst r u c 0 y := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp d
  rw [cube_iff,cube_iff]
  exact ⟨fun e g p => (e g p).trans (j g p),fun e g p => (e g p).trans (j g p).symm⟩

theorem observations_iff (i : Nat) :
    Match (observations i L) s v h r u g ↔ Paired L s v h r u g := by
  constructor
  · intro a
    refine ⟨fun _ e => a _ (List.mem_append_of_mem_left _ e),fun _ e => match_class a e,?_⟩
    intro y e
    obtain ⟨x,c,k⟩ := match_class a.symm e
    exact ⟨x,c,k.symm⟩
  · intro a f e
    rcases append_iff.mp e with l|l
    · exact a.root _ l
    · obtain ⟨c,d,rfl⟩ := List.mem_map.mp l
      rw [possible_iff,possible_iff]
      constructor
      · rintro ⟨x,p,q⟩
        obtain ⟨y,v,w⟩ := a.forth x p
        exact ⟨y,v,(match_cube w d).mp q⟩
      · rintro ⟨y,p,q⟩
        obtain ⟨x,v,w⟩ := a.back y p
        exact ⟨x,v,(match_cube w d).mpr q⟩

namespace Tables

structure Obstruction (i : Nat) (A : Vocabulary) (p f : BForm) (b : Profile)
    (s : Slice H) (v : Val H) (h : H) : Prop where
  mem : Memory s
  all : ∀ t x y, s t x y
  base : dst s v p 0 h
  shape : Fits (observations i (columns A (conj p f))) s v h b
  distinct : ∀ x y, Match (columns A (conj p f)) s v x s v y → x=y
  blocked : ¬∃ w, Agrees A v w ∧ dst s w f 0 h

theorem obstruction (o : uses A p=true) (z : within 0 p=true) (l : within 0 f=true)
    (e : b ∈ shapes i A p f) (j : choose i A p f b=none) :
    ∃ (D : Type) (r : Slice D) (u : Val D) (g : D), Obstruction i A p f b r u g := by
  obtain ⟨H,s,v,h,m,w,k⟩ := (sat_iff _).mp (List.mem_filter.mp e).2
  let L := columns A (conj p f)
  let r : Slice (Snapshot L s v h) := Snapshot.frame
  let u : Val (Snapshot L s v h) := Snapshot.values
  let g := Snapshot.ofHistory L v ((m.eqv _).refl h)
  have t : Agrees A Snapshot.values u := fun _ _ _ _ => Iff.rfl
  have d : Fits (observations i L) r u g b := by
    have y : Paired L s v h r u g := Snapshot.paired m t
    exact fun _ p => (fits_iff.mpr k _ p).trans ((observations_iff i).mpr y _ p)
  refine ⟨_,r,u,g,Snapshot.memory,fun _ _ _ => trivial,Snapshot.realizes_base m o z w f,d,
    Snapshot.determined t,?_⟩
  rintro ⟨a,c,q⟩
  have k : Uniform L (columns (complement A) f) r a g := by
    intro x y _ _ eq
    have yx := Snapshot.determined c x y eq
    subst y
    exact fun _ _ => Iff.rfl
  obtain ⟨a,v',p'⟩ := realize Snapshot.memory i (columns_old A (conj p f)) c k l q
  exact (first_none ..).mp j ⟨a,v',(start Snapshot.memory d a l).mpr p'⟩

theorem Obstruction.finite (e : Obstruction i A p f b s v h) :
    let L := columns A (conj p f)
    (cubes i L).length=2^L.length ∧
      ∃ code : H → BForm, (∀ x, code x ∈ cubes i L) ∧ ∀ x y, code x=code y → x=y := by
  intro L
  refine ⟨?_,label i L s v,label_mem i L s v,?_⟩
  · rw [cubes,List.length_map,Tableau.Enum.assignments_length]
    rfl
  · intro x y d
    apply e.distinct
    exact matching (label_mem i L s v x) (label_holds i L s v x)
      (by rw [d];exact label_holds i L s v y)

/-- Preserve the distinguished history as well as the old tuples. -/
theorem Obstruction.minimal (e : Obstruction i A p f b s v h) (n : Memory r)
    (z : Fits (observations i (columns A (conj p f))) r u g b) :
    ∃ j : H → G, j h=g ∧ (∀ x, r 0 g (j x) ∧ Match (columns A (conj p f)) s v x r u (j x)) ∧
      ∀ x y, j x=j y → x=y := by
  have d : Paired (columns A (conj p f)) s v h r u g :=
    (observations_iff i).mp (fun a k => (e.shape a k).symm.trans (z a k))
  letI : DecidableEq H := Classical.typeDecidableEq H
  let j : H → G := fun x => if x=h then g else (d.forth x (e.all _ _ _)).choose
  have w (x : H) : r 0 g (j x) ∧ Match (columns A (conj p f)) s v x r u (j x) := by
    dsimp only [j]
    split
    · rename_i y
      subst x
      exact ⟨(n.eqv 0).refl _,d.root⟩
    · exact (d.forth x (e.all _ _ _)).choose_spec
  refine ⟨j,by simp [j],w,fun x y p => e.distinct _ _ ?_⟩
  have a := (w x).2
  rw [p] at a
  exact a.trans (w y).2.symm

end Tables
end Foundations.ConservativeHistory
