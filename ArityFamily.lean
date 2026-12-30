import FibArity
set_option autoImplicit false
namespace Foundations.ArityFamily
open Recall Recall.BForm Encoding BinaryTree Polarity BitSyntax
open FibArity (possible possible_iff)
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {k i j t : Nat}

/-- A one-letter time code. The first true bit has offset i. -/
def tag : Nat → BForm
  | 0 => atom 0
  | n+1 => conj (neg (atom 0)) (next (tag n))

def requirements : Nat → BForm
  | 0 => neg (conj (atom 0) (neg (atom 0)))
  | n+1 => conj (requirements n) (possible (next (box (tag n))))

def test (k : Nat) := conj (next (tag k)) (requirements k)

theorem tag_iff (i t : Nat) :
    dst s v (tag i) t h ↔ v 0 (t+i) h ∧ ∀ j, j<i → ¬v 0 (t+j) h := by
  induction i generalizing t with
  | zero => simp [tag,dst,Nat.not_lt_zero]
  | succ i ih =>
    simp only [tag,dst,ih]
    constructor
    · rintro ⟨z,e,f⟩
      refine ⟨by rw [show t+(i+1)=t+1+i by omega];exact e,?_⟩
      rintro (_|j) u
      · exact z
      · rw [show t+(j+1)=t+1+j by omega]
        exact f j (by omega)
    · rintro ⟨z,e⟩
      exact ⟨e 0 (by omega),by rw [show t+1+i=t+(i+1) by omega];exact z,
        fun j l => by rw [show t+1+j=t+(j+1) by omega];exact e _ (by omega)⟩

theorem unique (p : dst s v (tag i) t h) (q : dst s v (tag j) t h) : i=j := by
  have u := (tag_iff i t).mp p
  have w := (tag_iff j t).mp q
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (w.2 _ l u.1)
  · exact l
  · exact False.elim (u.2 _ l w.1)

def Request (s : Slice H) (v : Val H) (h : H) (i : Nat) :=
  ∃ x, s 0 h x ∧ ∀ y, s 1 x y → dst s v (tag i) 1 y

theorem requests (k : Nat) : dst s v (requirements k) 0 h ↔
    ∀ i, i<k → Request s v h i := by
  induction k with
  | zero => simp [requirements,dst,Nat.not_lt_zero]
  | succ n ih =>
    rw [requirements]
    change (dst s v (requirements n) 0 h ∧ dst s v (possible (next (box (tag n)))) 0 h) ↔ _
    rw [ih,possible_iff]
    change ((∀ i, i<n → Request s v h i) ∧ Request s v h n) ↔ _
    exact ⟨fun ⟨p,q⟩ i l => by
      by_cases e : i=n
      · exact e.symm ▸ q
      exact p i (by omega),fun u => ⟨fun i l => u i (by omega),u n (by omega)⟩⟩

/-- Representatives for k+1 distinct successor classes. -/
def Children (s : Slice H) (h : H) (k : Nat) :=
  ∃ w : Nat → H, w k=h ∧ (∀ i, i≤k → s 0 h (w i)) ∧
    ∀ i j, i≤k → j≤k → s 1 (w i) (w j) → i=j

theorem necessity (m : Memory s) (z : dst s v (test k) 0 h) : Children s h k := by
  have a : dst s v (tag k) 1 h := z.1
  have r := (requests k).mp z.2
  let w := fun i => if l : i<k then (r i l).choose else h
  have wk : w k=h := dif_neg (Nat.lt_irrefl k)
  have g (i : Nat) (l : i<k) : s 0 h (w i) ∧ ∀ y, s 1 (w i) y → dst s v (tag i) 1 y := by
    dsimp only [w];rw [dif_pos l];exact (r i l).choose_spec
  have color (j : Nat) (d : j≤k) : dst s v (tag j) 1 (w j) := by
    by_cases e : j=k
    · rw [e,wk];exact a
    exact (g j (by omega)).2 _ ((m.eqv _).refl _)
  refine ⟨w,wk,fun i l => ?_,fun i j u d e => ?_⟩
  · by_cases b : i=k
    · rw [b,wk];exact (m.eqv _).refl _
    exact (g i (by omega)).1
  · by_cases b : i<k
    · exact unique ((g i b).2 _ e) (color j d)
    by_cases c : j<k
    · exact unique (color i u) ((g j c).2 _ ((m.eqv _).symm e))
    omega

theorem correspondence (m : Memory s) (h : H) (k : Nat) :
    (∃ v, dst s v (test k) 0 h) ↔ Children s h k := by
  refine ⟨fun ⟨_,z⟩ => necessity m z,?_⟩
  rintro ⟨w,r,u,d⟩
  let p : Val H := fun _ t x => ∃ i, i≤k ∧ t=1+i ∧ s 1 (w i) x
  have y (i : Nat) (b : i≤k) (x : H) (e : s 1 (w i) x) : dst s p (tag i) 1 x := by
    refine (tag_iff i 1).mpr ⟨⟨i,b,rfl,e⟩,?_⟩
    rintro j a ⟨l,g,t,z⟩
    have j' := d i l b g ((m.eqv _).trans e ((m.eqv _).symm z))
    omega
  refine ⟨p,?_,(requests k).mpr fun i l => ⟨w i,u i (by omega),y i (by omega)⟩⟩
  exact y k (Nat.le_refl k) h (by rw [r];exact (m.eqv _).refl _)

open Definitions (limit)

theorem tag_data (i : Nat) :
    (scopes (tag i)).length=0 ∧ depth (tag i)=0 ∧ extent (tag i)=1 ∧
    inside true true (tag i) ∧ mono true (tag i) := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl,trivial,trivial⟩
  | succ i ih =>
    unfold extent at *
    simp [tag,scopes,depth,limit,embed,inside,mono,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]

theorem structure_of (k : Nat) :
    (scopes (requirements k)).length=2*k ∧ depth (requirements k)≤2 ∧
      extent (requirements k)=1 ∧ inside true true (requirements k) := by
  induction k with
  | zero => simp [requirements,scopes,depth,extent,limit,embed,inside]
  | succ n ih =>
    have p := tag_data n
    unfold extent at *
    simp only [requirements,possible,scopes,List.length_append,List.length_cons,depth,limit,
      embed,inside,mono,ih.1,ih.2.2.1,ih.2.2.2,p.1,p.2.1,p.2.2.1,p.2.2.2.2]
    have z := ih.2.1
    simp [Nat.mul_succ]
    exact ⟨Nat.max_le.mpr ⟨z,Nat.le_refl _⟩,p.2.2.2.2⟩

theorem shape (k : Nat) :
    (scopes (test k)).length=2*k ∧ depth (test k)≤2 ∧
      extent (test k)=1 ∧ inside true true (test k) := by
  have p := tag_data k
  have q := structure_of k
  unfold extent at *
  simp [test,scopes,depth,limit,embed,inside,p.1,p.2.1,p.2.2.1,p.2.2.2.1,
    q.1,q.2.1,q.2.2.1,q.2.2.2]

end Foundations.ArityFamily
