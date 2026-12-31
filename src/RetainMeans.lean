import RetainShape
set_option autoImplicit false
namespace Foundations.Machine.Retain
open Tableau
variable {I A : Type} {p q : Test I} {d : Data I} {N r s : Nat} {P Q : Prop} {b : Bool}

def Means (N r : Nat) (p : Test I) (d : Data I) (P : Prop) :=
  ∃ b, Fast N r p d b ∧ (b=true ↔ P)

theorem Means.fast (a : Means N r p d P) (e : b=true ↔ P) : Fast N r p d b := by
  obtain ⟨x,h,z⟩ := a
  rw [Bool.eq_iff_iff.mpr (e.trans z.symm)];exact h

theorem Means.raise (h : 64 ≤ N) (e : r ≤ s) (a : Means N r p d P) :
    Means N s p d P := by
  obtain ⟨x,w,z⟩ := a
  exact ⟨x,Fast.raise h e w,z⟩

theorem Means.iff (a : Means N r p d P) (e : P ↔ Q) : Means N r p d Q := by
  obtain ⟨x,w,z⟩ := a
  exact ⟨x,w,z.trans e⟩

theorem Means.flip (a : Means N r p d P) (h : 64 ≤ N) : Means N (r+1) (neg p) d (¬P) := by
  obtain ⟨x,w,z⟩ := a
  exact ⟨_,w.flip h,by simp [← z]⟩

theorem Means.and (a : Means N r p d P) (b : Means N s q d Q) (h : 64 ≤ N) :
    Means N (max r s+1) (gate false p q) d (P ∧ Q) := by
  obtain ⟨x,w,z⟩ := a
  obtain ⟨y,v,t⟩ := b
  exact ⟨_,w.conj v h,by simp only [Bool.and_eq_true,z,t]⟩

theorem Means.or (a : Means N r p d P) (b : Means N s q d Q) (h : 64 ≤ N) :
    Means N (max r s+1) (gate true p q) d (P ∨ Q) := by
  obtain ⟨x,w,z⟩ := a
  obtain ⟨y,v,t⟩ := b
  exact ⟨_,w.disj v h,by simp only [Bool.or_eq_true,z,t]⟩

def imp (p q : Test I) := gate true (neg p) q
def agree (p q : Test I) := gate false (imp p q) (imp q p)

theorem Means.imp (a : Means N r p d P) (b : Means N s q d Q) (h : 64 ≤ N) :
    Means N (max (r+1) s+1) (imp p q) d (P → Q) := by
  apply ((a.flip h).or b h).iff
  exact ⟨fun u v => u.resolve_left (fun w => w v),fun u => Classical.or_iff_not_imp_left.mpr
    (fun v => u (Classical.byContradiction v))⟩

theorem Means.agree (a : Means N r p d P) (b : Means N s q d Q) (h : 64 ≤ N) :
    Means N (max (max (r+1) s+1) (max (s+1) r+1)+1) (agree p q) d (P ↔ Q) := by
  apply ((a.imp b h).and (b.imp a h) h).iff
  exact ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩

variable [DecidableEq I] {t : Test (Option I)} {R : A → Prop}

theorem means_all (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A)
    (w : d k = Sweep.pack key xs) (l : (d k).length ≤ N)
    (a : ∀ x, Means N r t (add d (key x)) (R x)) :
    Means N (r+4) (all k t) d (∀ x ∈ xs, R x) := by
  letI : DecidablePred R := fun x => Classical.propDecidable (R x)
  let f := fun x => ((decide (R x),0) : Meter.Bit)
  have z := all_run h k key xs f w l (t:=t) (r:=r) (fun x => (a x).fast (decide_eq_true_iff _))
  exact ⟨_,z,by simp only [Meter.all_iff,f,decide_eq_true_eq]⟩

theorem means_any (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A)
    (w : d k = Sweep.pack key xs) (l : (d k).length ≤ N)
    (a : ∀ x, Means N r t (add d (key x)) (R x)) :
    Means N (r+2) (any k t) d (∃ x ∈ xs, R x) := by
  letI : DecidablePred R := fun x => Classical.propDecidable (R x)
  let f := fun x => ((decide (R x),0) : Meter.Bit)
  have z := any_run h k key xs f w l (t:=t) (r:=r) (fun x => (a x).fast (decide_eq_true_iff _))
  exact ⟨_,z,by simp only [Meter.some_iff,f,decide_eq_true_eq]⟩

theorem means_every (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A)
    (cover : ∀ x, x ∈ xs) (w : d k = Sweep.pack key xs) (l : (d k).length ≤ N)
    (a : ∀ x, Means N r t (add d (key x)) (R x)) :
    Means N (r+4) (all k t) d (∀ x, R x) :=
  (means_all h k key xs w l a).iff ⟨fun z x => z x (cover x),fun z x _ => z x⟩

theorem means_some (h : 64 ≤ N) (k : I) (key : A → Word) (xs : List A)
    (cover : ∀ x, x ∈ xs) (w : d k = Sweep.pack key xs) (l : (d k).length ≤ N)
    (a : ∀ x, Means N r t (add d (key x)) (R x)) :
    Means N (r+2) (any k t) d (∃ x, R x) :=
  (means_any h k key xs w l a).iff ⟨fun ⟨x,_,z⟩ => ⟨x,z⟩,fun ⟨x,z⟩ => ⟨x,cover x,z⟩⟩

end Foundations.Machine.Retain
