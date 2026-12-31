import Sharp
set_option autoImplicit false
namespace Foundations.Three
open Recall Recall.BForm Encoding TraceGame BinaryTree OneLetter Blocks Polarity
variable {k : Nat} {H : Type} {s : Slice H} {v : Val H} {h : H} {f : Finite k 2}

/-- A word of length t records the choices numbered 1 through t. -/
def Has (v : Val H) (g : H) (t : Nat) (x : Path) :=
  ∀ i, i<t → (data v 0 (i+1) g ↔ x i=true)

theorem histories (m : Memory s) (e : dst s v (full f) 0 h) (t : Nat) (x : Path) :
    ∃ g, s 0 h g ∧ Has v g t x := by
  induction t with
  | zero => exact ⟨h,(m.eqv 0).refl h,fun i a => False.elim (Nat.not_lt_zero i a)⟩
  | succ t ih =>
    obtain ⟨g,d,u⟩ := ih
    obtain ⟨w,z,y⟩ := fork_data m e g d t (x t=true)
    refine ⟨w,(m.eqv 0).trans d (past m 0 _ _ _ (Nat.zero_le _) z),?_⟩
    intro i a
    by_cases b : i=t
    · subst i;exact y
    have c := past m ((i+1)*12+9) (t*12+9) _ _ (by omega) z
    exact (fixed m e g d _ w c).symm.trans (u i (by omega))

def extendBits {t : Nat} (x : Node t) : Path := fun i => if u : i<t then x ⟨i,u⟩ else false

theorem width_lower (m : Memory s) (e : dst s v (full f) 0 h) (t : Nat) :
    ∃ g : Node t → H, (∀ x, s 0 h (g x)) ∧ ∀ x y, cut s t (g x) (g y) → x=y := by
  have p (x : Node t) := histories m e t (extendBits x)
  let g (x : Node t) := Classical.choose (p x)
  have q (x : Node t) := Classical.choose_spec (p x)
  refine ⟨g,fun x => (q x).1,?_⟩
  intro x y a
  funext i
  have b := i.isLt
  have d := past m ((i.val+1)*12+9) (t*12+9) _ _ (by omega) a
  have z := ((q x).2 i.val b).symm.trans
    ((fixed m e _ (q x).1 _ _ d).trans ((q y).2 i.val b))
  simp only [extendBits,dif_pos b] at z
  exact Bool.eq_iff_iff.mpr z

def coarse : Slice Path := fun n g w => BitHistory.rel (n/12) (sample g) (sample w)

theorem coarse_mem : Memory coarse := by
  refine ⟨fun n => ⟨fun _ _ _ => Iff.rfl,fun e i a => (e i a).symm,
    fun x y i a => (x i a).trans (y i a)⟩,?_⟩
  intro n g w e i b
  exact e i (Nat.le_trans b (by omega))

theorem path_negative (f : Finite k 2) : mono false (path f) := by
  have e : depth (word f)=0 := by
    change max (depth rule) (max (depth copyRule) (depth (enc (rename (main f)))))=0
    rw [depth_eq,(ren_size _).2.1,main_depth]
    rfl
  refine ⟨empty (pure_scopes _ e) _,?_⟩
  simp [mono,splitRule,always,implies,sometimes,truth,p,gate,adv,tick]

def atLevel (t : Nat) (g : Path) : Node t := fun i => g (12*(i.val+1)-1)

theorem level (t : Nat) (g w : Path) : cut coarse t g w ↔ atLevel t g=atLevel t w := by
  constructor
  · intro e
    funext i
    have a := e (i.val+1) (by have := i.isLt;omega)
    simp only [BitHistory.bit,Nat.zero_lt_succ,true_and] at a
    exact Bool.eq_iff_iff.mpr a
  · intro e j a
    cases j with
    | zero => simp [BitHistory.bit]
    | succ i =>
      have d := congrFun e ⟨i,by omega⟩
      change g (12*(i+1)-1)=w (12*(i+1)-1) at d
      simp only [BitHistory.bit,sample,d]

theorem width_upper (a : Avoid f) :
    ∃ (v : Val Path) (h : Path), Memory coarse ∧ dst coarse v (full f) 0 h ∧
      ∀ t g w, cut coarse t g w ↔ atLevel t g=atLevel t w := by
  obtain ⟨σ,c,no⟩ := a
  have u : Incl through coarse := fun n g w d => same_sample d (by omega)
  refine ⟨pack (source σ),fun _ => false,coarse_mem,?_,level⟩
  intro g _
  refine ⟨uniform_iff.mpr ?_,(restrict u _ _ _ g).2 (path_negative f) (packed c no g)⟩
  intro n d w b
  have x : BitHistory.rel (n/12) (sample g) (sample w) := b
  have l : Causal σ := c
  simp only [pack,source_local l x] at d
  exact d
end Foundations.Three
