import Sample
set_option autoImplicit false
namespace Foundations.Sample
open Recall Recall.BForm Layers Encoding Polarity Bridge LinearSplit
variable {H I : Type} {s : Slice H} {v : Val H} {h : H} {f : BForm}

def Bound (f : BForm) (r : Slice H) :=
  ∀ t, ∃ code : H → Option (Fin t × Row f), ∀ g w, r t g w ↔ code g=code w

theorem paid (m : Memory s) (v : Val H) (h : H) (t : Nat) (g : Names f)
    (d : ¬s t h (pick f s v h true g)) :
    ∃ i : Fin t × Row f, pick f s v h true (some (i.1.val,0,i.2))=pick f s v h true g := by
  rcases g with _|⟨n,k,q⟩
  · exact False.elim (d ((m.eqv t).refl _))
  · have e : ∃ w, Key s h true n k w ∧ row f (spine s h true) v w n=q := by
      apply Classical.byContradiction
      intro b
      simp only [pick,dif_neg b] at d
      exact d ((m.eqv t).refl _)
    have a := (pick_ok f s v h true n k q e).1.2
    rw [if_pos rfl] at a
    have u : n<t := Nat.lt_of_not_le (fun b => d (past m _ _ _ _ b a.2))
    refine ⟨(⟨n,u⟩,q),?_⟩
    rw [a.1]

theorem thin_bound (f : BForm) (m : Memory s) (v : Val H) (h : H) :
    Bound f (pull (spine s h true) (pick f s v h true)) := by
  intro t
  let _ := Classical.propDecidable
  let p := pick f s v h true
  let observed := fun i : Fin t × Row f => p (some (i.1.val,0,i.2))
  let get := fun w => if z : ∃ i, observed i=w then some (Classical.choose z) else none
  let code := fun w => if s t h w then none else get w
  have late (g : Names f) (d : ¬s t h (p g)) :
      ∃ i, code (p g)=some i ∧ observed i=p g := by
    have u : ∃ i, observed i=p g := paid m v h t g d
    exact ⟨Classical.choose u,by simp only [code,if_neg d,get,dif_pos u],Classical.choose_spec u⟩
  refine ⟨fun g => code (p g),fun g w => ?_⟩
  change (p g=p w ∨ (s t h (p g) ∧ s t h (p w))) ↔ code (p g)=code (p w)
  constructor
  · rintro (a|⟨a,b⟩)
    · exact congrArg code a
    · simp only [code,if_pos a,if_pos b]
  · intro u
    by_cases a : s t h (p g)
    · by_cases b : s t h (p w)
      · exact .inr ⟨a,b⟩
      obtain ⟨i,y,_⟩ := late w b
      have e : code (p g)=none := if_pos a
      rw [e,y] at u;cases u
    · obtain ⟨i,y,z⟩ := late g a
      by_cases b : s t h (p w)
      · have e : code (p w)=none := if_pos b
        rw [e,y] at u;cases u
      obtain ⟨j,r,q⟩ := late w b
      rw [y,r] at u
      cases Option.some.inj u
      exact .inl (z.symm.trans q)

def lowerCode {t : Nat} (q : Row f) (x : Fin (t+1)) : Option (Fin t × Row f) :=
  if a : x.val<t then some (⟨x.val,a⟩,q) else none

theorem lower_inj {t : Nat} (q : Row f) (x y : Fin (t+1)) :
    lowerCode q x=lowerCode q y ↔ x=y := by
  refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
  unfold lowerCode at e
  split at e <;> split at e
  · exact Fin.ext (congrArg (fun p : Fin t × Row f => p.1.val) (Option.some.inj e))
  · cases e
  · cases e
  · exact Fin.ext (by omega)

theorem wide_bound (f : BForm) (m : Memory s) (v : Val H) (h : H) :
    Bound f (pull (spine s h false) (pick f s v h false)) := by
  intro t
  obtain ⟨c,r⟩ := narrow m h t
  let p := pick f s v h false
  have initial (g : Names f) : spine s h false 0 h (p g) :=
    (spine_root m h false 0 _).mpr (origin m v h false g)
  exact ⟨fun g => lowerCode (row f s v h 0) (c (p g)),fun g w =>
    (r _ _ (initial g) (initial w)).trans (lower_inj ..).symm⟩

def Small (f : BForm) := ∃ (s : Slice (Names f)) (v : Val (Names f)),
  Memory s ∧ (∀ g, s 0 none g) ∧ Stable s none ∧ Bound f s ∧ dst s v f 0 none

theorem small (m : Memory s) (e : dst s v f 0 h) {b : Bool} (z : inside b true f) : Small f := by
  let p := pick f s v h b
  let r := spine s h b
  refine ⟨pull r p,atoms v p,memory (spine_mem m h b) p,fun g =>
    (spine_root m h b 0 _).mpr (origin m v h b g),?_,?_,
    (preserve (dense f m v h b) f (whole f) 0 none).mpr ((spine_transfer m v h b f 0).1 z e)⟩
  · intro w t a j l
    have d : ¬s t h (p w) := fun u => a ((spine_root m h b t _).mpr u)
    funext y
    exact congrFun (departure m h (p w) t d b j l) (p y)
  · cases b
    · exact wide_bound f m v h
    · exact thin_bound f m v h

theorem signed_iff [DecidableEq I] [Tableau.Enum I] (i : I) (z : ∃ b, inside b true f) :
    Tableau.Sat (embed I f) ↔ Small f := by
  constructor
  · intro e
    rw [Tableau.initial_iff i] at e
    obtain ⟨_,M,g,h⟩ := e
    exact small (forget i M.frame) ((embed_iff ..).mp h) z.choose_spec
  · rintro ⟨r,w,m,_,d,_,e⟩
    exact Bridge.sufficient i (extract m d e)

theorem two [DecidableEq I] [Tableau.Enum I] (i : I) (z : (BinaryTree.scopes f).length≤2) :
    Tableau.Sat (embed I f) ↔ Small f := signed_iff i (unique_sign z true)

end Foundations.Sample
