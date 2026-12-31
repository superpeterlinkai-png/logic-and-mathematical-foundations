import FibArity
set_option autoImplicit false

namespace Foundations.FibThird
open Recall Recall.BForm Encoding BinaryTree Blocks Polarity LinearSplit
open FibArity (possible)
variable {H : Type} {s : Slice H} {h w : H} {v : Val H} {t : Nat}

/-- The root path is always false. Each stem class has an all-true
    successor. A second path starts true and is false from time 1 on. -/
def formula : BForm :=
  let p := atom 0
  conj (always (neg p)) (conj (always (possible (next (box p))))
    (possible (conj p (next (always (neg p))))))

theorem shape : (scopes formula).length=3 ∧ depth formula=2 ∧ BitSyntax.extent formula=1 :=
  ⟨rfl,rfl,rfl⟩

theorem positive : inside true true formula := by
  simp [formula,possible,always,sometimes,truth,inside,mono]

def ThreeAt (s : Slice H) (h : H) (t : Nat) :=
  ∃ w x, s t h w ∧ s t h x ∧ ¬s (t+1) h w ∧ ¬s (t+1) h x ∧ ¬s (t+1) w x

def Duplicate (s : Slice H) (h : H) := ∃ w, h≠w ∧ ∀ t, s t h w

/-- Reserve a next class that contains neither of the two named histories. -/
def Reserve (s : Slice H) (h w : H) :=
  s 0 h w ∧ h≠w ∧ ∀ t, ∃ x, s t h x ∧ ¬s (t+1) h x ∧ ¬s (t+1) w x

theorem extracts (m : Memory s) (e : dst s v formula 0 h) : ∃ w, Reserve s h w := by
  have a := (glob ..).mp e.1
  obtain ⟨w,l,p⟩ := (FibArity.possible_iff ..).mp e.2.2
  refine ⟨w,l,fun k => a 0 (Nat.zero_le _) (k.symm ▸ p.1),fun t => ?_⟩
  have y : ∃ x, s t h x ∧ ∀ g, s (t+1) x g → v 0 (t+1) g := by
    have z := (glob ..).mp e.2.1 t (Nat.zero_le _)
    exact Classical.byContradiction fun q => z fun x b d => q ⟨x,b,d⟩
  obtain ⟨x,b,d⟩ := y
  exact ⟨x,b,fun r => a (t+1) (Nat.zero_le _) (d h ((m.eqv _).symm r)),
    fun r => (glob ..).mp p.2 (t+1) (Nat.succ_pos _) (d w ((m.eqv _).symm r))⟩

def paint (s : Slice H) (h w : H) : Val H
  | _,0,x => x=w
  | _,t+1,x => ¬s (t+1) h x ∧ ¬s (t+1) w x

theorem assign (m : Memory s) (q : Reserve s h w) : dst s (paint s h w) formula 0 h := by
  refine ⟨(glob ..).mpr ?_,(glob ..).mpr ?_,
    (FibArity.possible_iff ..).mpr ⟨w,q.1,rfl,(glob ..).mpr ?_⟩⟩
  · intro t _
    cases t with
    | zero => exact q.2.1
    | succ t => exact fun b => b.1 ((m.eqv _).refl _)
  · intro t _ b
    obtain ⟨x,l,d,y⟩ := q.2.2 t
    apply b x l
    intro g p
    exact ⟨fun k => d ((m.eqv _).trans k ((m.eqv _).symm p)),
      fun k => y ((m.eqv _).trans k ((m.eqv _).symm p))⟩
  · intro t l
    cases t with
    | zero => omega
    | succ t => exact fun b => b.2 ((m.eqv _).refl _)

theorem strict (m : Memory s) (e : dst s v formula 0 h) : Strict s h := by
  obtain ⟨_,_,_,q⟩ := extracts m e
  intro n
  obtain ⟨x,l,d,_⟩ := q n
  exact ⟨x,l,d⟩

theorem alternatives (m : Memory s) (e : dst s v formula 0 h) :
    Duplicate s h ∨ ∃ t, ThreeAt s h t := by
  obtain ⟨w,l,d,q⟩ := extracts m e
  by_cases a : ∃ i, ¬s i h w
  · obtain ⟨i,b⟩ := a
    obtain ⟨t,_,p,z⟩ := FibExt.left l b
    obtain ⟨x,k,r,g⟩ := q t
    exact .inr ⟨t,w,x,p,k,z,r,g⟩
  exact .inl ⟨w,d,fun i => Classical.byContradiction fun b => a ⟨i,b⟩⟩

theorem three (m : Memory s) (d : FibExt.Distinct s) (e : dst s v formula 0 h) :
    ∃ t, ThreeAt s h t :=
  (alternatives m e).resolve_left fun ⟨_,z,p⟩ => z (d _ _ p)

theorem reserves (m : Memory s) (b : Strict s h)
    (y : Duplicate s h ∨ ∃ t, ThreeAt s h t) : ∃ w, Reserve s h w := by
  rcases y with ⟨w,d,p⟩|⟨k,w,x,l,q,z,r,g⟩
  · refine ⟨w,p 0,d,fun n => ?_⟩
    obtain ⟨a,u,c⟩ := b n
    exact ⟨a,u,c,fun y => c ((m.eqv _).trans (p _) y)⟩
  refine ⟨w,past m 0 _ _ _ (Nat.zero_le _) l,fun e => z (e ▸ (m.eqv _).refl _),fun n => ?_⟩
  obtain ⟨a,u,c⟩ := b n
  rcases Nat.lt_trichotomy n k with t|t|t
  · exact ⟨a,u,c,fun y => c ((m.eqv _).trans (past m _ _ _ _ t l) y)⟩
  · subst n
    exact ⟨x,q,r,g⟩
  · refine ⟨a,u,c,fun y => z ?_⟩
    exact past m _ n _ _ t ((m.eqv n).trans u ((m.eqv n).symm (m.back n _ _ y)))

theorem correspondence (m : Memory s) :
    (∃ v, dst s v formula 0 h) ↔ Strict s h ∧ (Duplicate s h ∨ ∃ t, ThreeAt s h t) := by
  refine ⟨fun ⟨_,e⟩ => ⟨strict m e,alternatives m e⟩,?_⟩
  rintro ⟨b,p⟩
  obtain ⟨_,d⟩ := reserves m b p
  exact ⟨_,assign m d⟩

theorem ext_frame (m : Memory s) (d : FibExt.Distinct s) :
    (∃ v, dst s v formula 0 h) ↔ Strict s h ∧ ∃ t, ThreeAt s h t :=
  ⟨fun ⟨_,e⟩ => ⟨strict m e,three m d e⟩,
    fun ⟨u,b⟩ => (correspondence m).mpr ⟨u,.inr b⟩⟩

/-- The full ternary tree. At the root read whether the first edge
    is 2. At all later times read whether the incoming edge is 1. -/
abbrev Run := Nat → Fin 3

def r : Slice Run := fun n g w => ∀ i, i<n → g i=w i

def base : Run := fun _ => 0

def val : Val Run
  | _,0,g => g 0=2
  | _,t+1,g => g t=1

theorem memory : Memory r :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun e i b => (e i b).symm,
    fun e u i b => (e i b).trans (u i b)⟩,
    fun _ _ _ e i b => e i (Nat.lt_succ_of_lt b)⟩

theorem distinct : FibExt.Distinct r := fun _ _ e =>
  funext fun i => e (i+1) i (Nat.lt_succ_self _)

theorem full (h : Run) : FibCompletion.Full r h := by
  intro w _ d
  refine ⟨fun i => w (i+1) i,fun t i l => ?_⟩
  induction l with
  | refl => rfl
  | step p ih => exact ih.trans (d _ _ p)

theorem model : dst r val formula 0 base := by
  refine ⟨(glob ..).mpr ?_,(glob ..).mpr ?_,
    (FibArity.possible_iff ..).mpr ⟨fun _ => 2,fun _ a => False.elim (Nat.not_lt_zero _ a),
      rfl,(glob ..).mpr ?_⟩⟩
  · intro n _
    cases n with
    | zero => exact (by decide : (0 : Fin 3)≠2)
    | succ n => exact (by decide : (0 : Fin 3)≠1)
  · intro n _ z
    let w : Run := fun i => if i=n then 1 else 0
    apply z w (fun _ l => (if_neg (Nat.ne_of_lt l)).symm)
    intro g e
    exact (e n (Nat.lt_succ_self _)).symm.trans (if_pos rfl)
  · intro n l
    cases n with
    | zero => omega
    | succ n => exact (by decide : (2 : Fin 3)≠1)

theorem full_model : Memory r ∧ FibExt.Distinct r ∧ (∀ g, FibCompletion.Full r g) ∧
    dst r val formula 0 base := ⟨memory,distinct,full,model⟩

theorem two_children (h : Path) (t : Nat) : ¬ThreeAt through h t := by
  rintro ⟨g,w,p,q,b,d,z⟩
  have same := (children t h).2
  have x : h t≠g t := fun e => b ((same_node _ _ _).mpr
    ((same h g ((prefix_mem.eqv _).refl _) p).mpr e))
  have y : h t≠w t := fun e => d ((same_node _ _ _).mpr
    ((same h w ((prefix_mem.eqv _).refl _) q).mpr e))
  have a : g t≠w t := fun e => z ((same_node _ _ _).mpr ((same g w p q).mpr e))
  cases l : h t <;> cases u : g t <;> cases v : w t <;> simp [l,u,v] at x y a

theorem binary (h : Path) (v : Val Path) : ¬dst through v formula 0 h := by
  have d : FibExt.Distinct through := fun _ _ e =>
    funext fun i => e (i+1) i (Nat.lt_succ_self _)
  intro b
  obtain ⟨t,p⟩ := three prefix_mem d b
  exact two_children h t p

theorem gap : inside true true formula ∧ (scopes formula).length=3 ∧
    depth formula=2 ∧ BitSyntax.extent formula=1 ∧ FibExt.Sat formula ∧
    ∀ h : Path, ¬∃ v, dst through v formula 0 h :=
  ⟨positive,shape.1,shape.2.1,shape.2.2,⟨_,_,_,_,memory,model⟩,
    fun h ⟨v,e⟩ => binary h v e⟩

theorem exact (h : Path) (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ inside true true a ∧
      (∃ (H : Type) (s : Slice H) (v : Val H) (g : H),
        Memory s ∧ FibExt.Distinct s ∧ FibCompletion.Full s g ∧ dst s v a 0 g) ∧
      (¬∃ v, dst through v a 0 h) ∧ (scopes a).length≤k) ↔ 3≤k := by
  constructor
  · rintro ⟨a,_,_,_,⟨_,_,_,_,m,_,_,e⟩,z,l⟩
    exact Nat.le_of_not_lt fun b => z
      ((FibExt.binary_iff (a:=a) h (by omega)).mp ⟨_,_,_,_,m,e⟩)
  intro b
  exact ⟨formula,shape.2.2,shape.2.1,positive,⟨_,_,_,_,memory,distinct,full _,model⟩,
    gap.2.2.2.2.2 h,shape.1.symm ▸ b⟩

end Foundations.FibThird
