import FibFull
set_option autoImplicit false

namespace Foundations.FibArity
open Recall Recall.BForm Encoding BinaryTree Polarity
variable {H : Type} {s : Slice H} {h g w : H} {v : Val H}

def possible (a : BForm) := neg (box (neg a))

/-- The first witness enforces p at level 1. The second enforces
    not-p followed by p. The designated path itself has two false bits. -/
def formula : BForm :=
  let p := atom 0
  conj (possible (next (box p)))
    (conj (possible (next (box (conj (neg p) (next p)))))
      (next (conj (neg p) (neg (next p)))))

theorem shape : (scopes formula).length=4 ∧ depth formula=2 ∧ BitSyntax.extent formula=1 :=
  ⟨rfl,rfl,rfl⟩

theorem positive : inside true true formula := by
  simp [formula,possible,inside,mono]

theorem possible_iff (a : BForm) :
    dst s v (possible a) 0 h ↔ ∃ x, s 0 h x ∧ dst s v a 0 x :=
  ⟨fun e => Classical.byContradiction fun q => e fun x b f => q ⟨x,b,f⟩,
    fun ⟨x,b,f⟩ e => e x b f⟩

/-- Three successors within one initial class, including the designated one. -/
def Three (s : Slice H) (h : H) :=
  ∃ g w, s 0 h g ∧ s 0 h w ∧ ¬s 1 h g ∧ ¬s 1 h w ∧ ¬s 1 g w

theorem three (m : Memory s) (e : dst s v formula 0 h) : Three s h := by
  obtain ⟨g,b,f⟩ := (possible_iff ..).mp e.1
  obtain ⟨w,c,d⟩ := (possible_iff ..).mp e.2.1
  exact ⟨g,w,b,c,fun y => e.2.2.1 (f h ((m.eqv _).symm y)),
    fun y => e.2.2.2 (d h ((m.eqv _).symm y)).2,
    fun y => (d w ((m.eqv 1).refl _)).1 (f w y)⟩

def paint (s : Slice H) (g w : H) : Val H
  | _,1,x => s 1 g x
  | _,2,x => s 1 w x
  | _,_,_ => False

theorem correspondence (m : Memory s) :
    (∃ v, dst s v formula 0 h) ↔ Three s h := by
  refine ⟨fun ⟨_,e⟩ => three m e,?_⟩
  rintro ⟨g,w,a,b,c,d,z⟩
  refine ⟨paint s g w,(possible_iff ..).mpr ⟨g,a,fun _ u => u⟩,
    (possible_iff ..).mpr ⟨w,b,fun x l => ?_⟩,
    fun y => c ((m.eqv 1).symm y),fun y => d ((m.eqv 1).symm y)⟩
  exact ⟨fun y => z ((m.eqv 1).trans y ((m.eqv 1).symm l)),l⟩

theorem lower (m : Memory s) (e : dst s v formula 0 h) {k : Nat}
    (q : LinearSplit.AtMost s h 1 k) : 3≤k := by
  obtain ⟨g,w,a,b,c,d,z⟩ := three m e
  obtain ⟨code,u⟩ := q
  have x : (code h).val≠(code g).val :=
    fun y => c ((u h g ((m.eqv _).refl _) a).mpr (Fin.ext y))
  have y : (code h).val≠(code w).val :=
    fun l => d ((u h w ((m.eqv _).refl _) b).mpr (Fin.ext l))
  have t : (code g).val≠(code w).val :=
    fun l => z ((u g w a b).mpr (Fin.ext l))
  omega

/-- Three paths coincide at the root, then stay separate forever. -/
def r : Slice (Fin 3)
  | 0,_,_ => True
  | _+1,x,y => x=y

theorem memory : Memory r := by
  constructor
  · intro t
    cases t with
    | zero => exact ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    | succ _ => exact ⟨Eq.refl,Eq.symm,Eq.trans⟩
  · intro t x y e
    cases t with
    | zero => trivial
    | succ _ => exact e

theorem distinct : FibExt.Distinct r := fun _ _ e => e 1

theorem full (h : Fin 3) : FibCompletion.Full r h := by
  intro f _ c
  refine ⟨f 1,fun t => ?_⟩
  cases t with
  | zero => trivial
  | succ t =>
    change f 1=f (t+1)
    induction t with
    | zero => rfl
    | succ t ih => exact ih.trans (c (t+1))

theorem model : dst r (paint r 1 2) formula 0 0 := by
  refine ⟨(possible_iff ..).mpr ⟨1,trivial,fun _ u => u⟩,
    (possible_iff ..).mpr ⟨2,trivial,fun x u => ?_⟩,?_,?_⟩
  · exact ⟨fun e => (by decide : (1 : Fin 3)≠2)
      (Eq.trans (show (1 : Fin 3)=x from e) (Eq.symm u)),u⟩
  · exact (by decide : (1 : Fin 3)≠0)
  exact (by decide : (2 : Fin 3)≠0)

theorem full_model :
    Memory r ∧ FibExt.Distinct r ∧ (∀ h, FibCompletion.Full r h) ∧
    dst r (paint r 1 2) formula 0 0 ∧ LinearSplit.AtMost r 0 1 3 :=
  ⟨memory,distinct,full,model,id,fun _ _ _ _ => Iff.rfl⟩

theorem two_children (h : Path) : LinearSplit.AtMost through h 1 2 := by
  let code (g : Path) : Fin 2 := if g 0 then 1 else 0
  refine ⟨code,fun x y _ _ => ?_⟩
  constructor
  · intro e
    simp only [code,e 0 (Nat.zero_lt_succ _)]
  · intro e i l
    rw [show i=0 by omega]
    cases a : x 0 <;> cases b : y 0 <;> simp [code,a,b] at e ⊢

theorem binary (h : Path) (v : Val Path) : ¬dst through v formula 0 h :=
  fun e => (by decide : ¬3≤2) (lower prefix_mem e (two_children h))

theorem gap : inside true true formula ∧ (scopes formula).length=4 ∧
    depth formula=2 ∧ BitSyntax.extent formula=1 ∧ FibExt.Sat formula ∧
    ∀ h : Path, ¬∃ v, dst through v formula 0 h :=
  ⟨positive,shape.1,shape.2.1,shape.2.2,⟨_,_,_,_,memory,model⟩,
    fun h ⟨v,e⟩ => binary h v e⟩

end Foundations.FibArity
