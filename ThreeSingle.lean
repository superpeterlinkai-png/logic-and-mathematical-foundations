import ThreeMark
set_option autoImplicit false

namespace Foundations.ThreeSingle
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck
variable {H I : Type} {s : Slice H} {r : Slice I} {h : H} {v : Val H} {a : BForm}

def demand : Bool → BForm → List BForm
  | _, atom _ => []
  | b, neg f => demand (!b) f
  | b, next f => demand b f
  | b, box f => if b then demand b f else f :: demand b f
  | b, conj f g | b, untilF f g => demand b f ++ demand b g

theorem length (a : BForm) (b : Bool) : (demand b a).length=negCount b a := by
  induction a generalizing b <;> cases b <;> simp_all [demand,negCount]

/-- No full back condition is needed. Only counterexamples to the listed
    scopes have to be available, and each can terminate after this step. -/
structure Routes (s : Slice H) (h : H) (l : List BForm) (p : H → Tree) : Prop where
  main : p h=root
  forth : ∀ x, s 0 h x → ∀ t y, s t x y → T t (p x) (p y)
  ask : ∀ x, s 0 h x → ∀ t f, f ∈ l → ∃ y, s t x y ∧ p y=reroute (p x) t f

section
variable {l : List BForm} {p : H → Tree}

theorem follow (m : Memory s) (c : Routes s h l p) (d : Memory r) (w : Val I) (i : I)
    (a : BForm) (x : H) (u : s 0 h x) (n : Nat) :
    let v' := fun j t z => w j t (endpt d w i (p z))
    let target := fun b => dst r w b n (endpt d w i (p x))
    ((∀ f ∈ demand true a, f ∈ l) → target a → dst s v' a n x) ∧
    ((∀ f ∈ demand false a, f ∈ l) → dst s v' a n x → target a) := by
  dsimp only
  induction a generalizing n x with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun b e t => e ((ih x u n).2 b t),fun b e t => e ((ih x u n).1 b t)⟩
  | next _ ih => exact ih x u (n+1)
  | conj f g ih jh =>
    constructor
    · exact fun b a => ⟨(ih x u n).1 (fun _ t => b _ (List.mem_append_of_mem_left _ t)) a.1,
        (jh x u n).1 (fun _ t => b _ (List.mem_append_of_mem_right _ t)) a.2⟩
    · exact fun b a => ⟨(ih x u n).2 (fun _ t => b _ (List.mem_append_of_mem_left _ t)) a.1,
        (jh x u n).2 (fun _ t => b _ (List.mem_append_of_mem_right _ t)) a.2⟩
  | untilF f g ih jh =>
    constructor
    · exact fun b ⟨k,z,a,e⟩ => ⟨k,z,
        (ih x u k).1 (fun _ t => b _ (List.mem_append_of_mem_left _ t)) a,
        fun j h' q => (jh x u j).1 (fun _ t => b _ (List.mem_append_of_mem_right _ t)) (e j h' q)⟩
    · exact fun b ⟨k,z,a,e⟩ => ⟨k,z,
        (ih x u k).2 (fun _ t => b _ (List.mem_append_of_mem_left _ t)) a,
        fun j h' q => (jh x u j).2 (fun _ t => b _ (List.mem_append_of_mem_right _ t)) (e j h' q)⟩
  | box f ih =>
    have e := linked d w i (p x) n
    constructor
    · intro b a y j
      have z := linked d w i (p y) n
      rw [←samePrefix d w i (c.forth x u n y j)] at z
      exact (ih y (FibSplit.root m u j) n).1 b (a _ ((d.eqv n).trans ((d.eqv n).symm e) z))
    · intro b a
      change ∀ f' ∈ f :: demand false f, f' ∈ l at b
      obtain ⟨y,j,q⟩ := c.ask x u n f (b _ (.head _))
      have z := (ih y (FibSplit.root m u j) n).2 (fun _ o => b _ (.tail _ o)) (a y j)
      rw [q] at z
      let g := reroute (p x) n f
      have k : T n (p x) g := fun _ o => (if_pos o).symm
      have t : g.val n=some f := by simp [g,reroute]
      have o : ∀ j, n+1≤j → g.val j=none := by
        intro j q'
        simp [g,reroute,show ¬j<n by omega,show j≠n by omega]
      rw [stop d w i g o] at z
      have f' := (advance d w i g n).2.2 f t z
      rw [←samePrefix d w i k] at f'
      exact (equal d e f w).mp f'

theorem enough (m : Memory s) (c : Routes s h l p) (b : ∀ f ∈ demand true a, f ∈ l)
    (u : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨I,r,w,i,d,e⟩ := u
  refine ⟨_,(follow m c d w i a h ((m.eqv _).refl _) 0).1 b ?_⟩
  rw [c.main,root_ok]
  exact e
end

open Classical in
noncomputable def stream (v : Val H) (f : BForm) (x : H) : Codes :=
  fun n => if v 0 (n+1) x then some f else none

open Classical in
theorem route_one (m : Memory s) (d : Marks s h v) (f : BForm) :
    ∃ p, Routes s h [f] p := by
  have b (x : H) (e : s 0 h x) : Modest (stream v f x) := by
    obtain ⟨n,k⟩ := d.stop x e
    exact ⟨n,fun j g => if_neg (k j g)⟩
  let p := fun x => if z : s 0 h x then (⟨stream v f x,b x z⟩ : Tree) else root
  have read (x : H) (e : s 0 h x) (n : Nat) : (p x).val n=stream v f x n := by
    simp only [p,dif_pos e]
  have forth (x : H) (e : s 0 h x) (n : Nat) (y : H) (q : s n x y) : T n (p x) (p y) := by
    intro j l
    have w := FibSplit.root m e q
    rw [read x e, read y w]
    have k := earlier m q l
    have g : v 0 (j+1) x ↔ v 0 (j+1) y :=
      ⟨d.same x e j y k,d.same y w j x ((m.eqv _).symm k)⟩
    simp only [stream,g]
  refine ⟨p,Subtype.eq (funext fun n => ?_),forth,?_⟩
  · rw [read h ((m.eqv _).refl _)]
    exact if_neg (d.main n)
  · intro x e n a g
    cases g with
    | tail _ w => cases w
    | head =>
      obtain ⟨y,j,l,r'⟩ := d.choose x e n
      refine ⟨y,j,Subtype.eq (funext fun k => ?_)⟩
      by_cases q : k<n
      · exact (forth x e n y j k q).symm.trans (if_pos q).symm
      rw [read y (FibSplit.root m e j)]
      by_cases z : k=n
      · subst k; simp [stream,reroute,l]
      simp [stream,reroute,q,z,r' k (by omega)]

theorem transfer (m : Memory s) (p : ∃ v, dst s v probe 0 h) (b : negCount true a ≤ 1)
    (u : FibExt.Sat a) : ∃ v, dst s v a 0 h := by
  obtain ⟨v,e⟩ := p
  rw [←length] at b
  obtain ⟨f,z⟩ : ∃ f, ∀ g ∈ demand true a, g ∈ [f] := by
    cases q : demand true a with
    | nil => exact ⟨a,fun _ t => by cases t⟩
    | cons i l =>
      rw [q,List.length_cons] at b
      rw [List.length_eq_zero.mp (show l.length=0 by omega)]
      exact ⟨i,fun _ t => t⟩
  obtain ⟨_,r⟩ := route_one m (extract m e) f
  exact enough m r z u

theorem criterion (m : Memory s) (h : H) :
    (∀ a, negCount true a≤1 → FibExt.Sat a → ∃ v, dst s v a 0 h) ↔
    ∃ v, dst s v probe 0 h :=
  ⟨fun p => p probe (Nat.le_of_eq cost.1) sat,fun p _ b u => transfer m p b u⟩

end Foundations.ThreeSingle
