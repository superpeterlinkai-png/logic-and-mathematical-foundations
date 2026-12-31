import SampleCount
import ThreeWidth
import TapeSyntax
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.SampleThreshold
open Recall Encoding BinaryTree LinearSplit TraceGame TurnOrder.Challenge
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {a : BForm}
  {k t n : Nat} {f : Finite k 2}

/-- 每一个固定的斜率都在某一层失效。只计算主历史的初始类内部的等价类。 -/
def Beyond (s : Slice H) (h : H) := ∀ C : Nat, ∃ t, ¬AtMost s h t (1+t*C)

def Forces (a : BForm) :=
  (∃ (H : Type) (s : Slice H) (v : Val H) (h : H), Memory s ∧ dst s v a 0 h) ∧
    ∀ {H : Type} {s : Slice H} {v : Val H} {h : H}, Memory s → dst s v a 0 h → Beyond s h

theorem models_iff {I : Type} [DecidableEq I] [Tableau.Enum I] (i : I) :
    Forces a ↔ Tableau.Sat (embed I a) ∧
      ∀ {S : Type} (M : Tableau.Model I S) (g : S), M.Holds (embed I a) g 0 → Beyond M.slice g := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨⟨S,r,u,g,m,e⟩,p⟩
    let M : Tableau.Model I S := ⟨r,extend _ m,u⟩
    exact ⟨⟨S,M,g,(embed_iff M a g 0).mpr e⟩,fun N x d => p (forget i N.frame) ((embed_iff ..).mp d)⟩
  · rintro ⟨⟨S,M,g,e⟩,p⟩
    refine ⟨⟨S,M.slice,M.atom,g,forget i M.frame,(embed_iff ..).mp e⟩,?_⟩
    intro U r u x m d
    let N : Tableau.Model I U := ⟨r,extend _ m,u⟩
    exact p N x ((embed_iff N a x 0).mpr d)

theorem Forces.sat (q : Forces a) : Tableau.Sat (embed (Fin 1) a) :=
  ((models_iff (0 : Fin 1)).mp q).1

theorem Forces.wide (q : Forces a) : ¬Sample.Measured a := by
  rintro ⟨_,_,m,_,_,b,e⟩
  obtain ⟨t,d⟩ := q.2 m e (2^nodes a)
  exact d (b t)

theorem minimum (q : Forces a) : 3≤(scopes a).length :=
  Nat.le_of_not_lt (fun b => q.wide ((Sample.two_width (0 : Fin 1)
    (Nat.le_of_lt_succ b)).mp q.sat))

theorem mixed (q : Forces a) : ¬∃ b, Polarity.inside b true a :=
  fun z => q.wide ((Sample.signed_width (0 : Fin 1) z).mp q.sat)

/-- 取模位把 0 到 2^n−1 对应到互不相同的 n 位字。 -/
def bits (x : Fin (2^n)) : Node n := fun i => Tape.digit x.val i.val

theorem bits_inj (x y : Fin (2^n)) (e : bits x=bits y) : x=y := by
  have b (i : Nat) (l : i<n) : Binary.bit x.val i ↔ Binary.bit y.val i := by
    rw [← Tape.digit_iff,← Tape.digit_iff]
    exact Iff.of_eq (congrArg (fun z => z=true) (congrFun e ⟨i,l⟩))
  have z := (Binary.same_iff _ _ n).mp b
  rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at z
  exact Fin.ext z

/-- 第 n 次采样的实际时刻为 12n+9。 -/
theorem count_lower (m : Memory s) (e : dst s v (Three.full f) 0 h)
    (b : AtMost s h (n*12+9) t) : 2^n≤t := by
  obtain ⟨g,o,u⟩ := Three.width_lower m e n
  obtain ⟨code,d⟩ := b
  exact limit_of_injection (fun i : Fin (2^n) => code (g (bits i)))
    (fun i j z => bits_inj _ _ (u _ _ ((d _ _ (o _) (o _)).mpr z)))

theorem grows (C : Nat) :
    1+((C+C+6)*12+9)*C < 2^(C+C+6) := by
  have b := Nat.mul_le_mul (Bridge.exp C) (Bridge.exp C)
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at b ⊢
  rw [Nat.mul_comm C 12,Nat.mul_assoc 12 C C]
  have z := Nat.zero_le (C*C)
  omega

theorem large (m : Memory s) (e : dst s v (Three.full f) 0 h) : Beyond s h := by
  intro C
  exact ⟨(C+C+6)*12+9,fun b => Nat.not_le_of_lt (grows C) (count_lower m e b)⟩

def row (x : Node n) : Fin (2^n) :=
  ⟨Sample.digits x (BitSyntax.agentsList n),by
    have h := Sample.digits_lt x (BitSyntax.agentsList n)
    rw [show (BitSyntax.agentsList n).length=n from BitSyntax.count] at h
    exact h⟩

theorem row_inj (x y : Node n) : row x=row y ↔ x=y :=
  ⟨fun h => funext (fun i => Sample.digits_read x y _ (congrArg Fin.val h) i
      (BitSyntax.cover i)),fun h => h ▸ rfl⟩

/-- 同一满足模型在全部采样时刻同时达到下界。 -/
theorem exact_model (d : Avoid f) :
    ∃ (w : Val Path) (g : Path), Memory Three.coarse ∧ dst Three.coarse w (Three.full f) 0 g ∧
      ∀ n, AtMost Three.coarse g (n*12+9) (2^n) ∧
        ∀ t, AtMost Three.coarse g (n*12+9) t → 2^n≤t := by
  obtain ⟨w,g,m,e,p⟩ := Three.width_upper d
  exact ⟨w,g,m,e,fun n =>
    ⟨⟨fun x => row (Three.atLevel n x),fun x y _ _ => (p n x y).trans (row_inj ..).symm⟩,
      fun _ b => count_lower m e b⟩⟩

theorem witness (d : Avoid f) : Forces (Three.full f) := by
  obtain ⟨w,g,m,e,_⟩ := exact_model d
  exact ⟨⟨Path,Three.coarse,w,g,m,e⟩,fun l b => large l b⟩

theorem attained :
    ∃ a, Forces a ∧ (scopes a).length=3 ∧ depth a=2 ∧ BitSyntax.extent a=1 := by
  have q : Avoid Sharp.never :=
    ⟨fun _ _ _ => False,fun _ _ _ _ _ => Iff.rfl,fun _ _ e => e.2 e.1⟩
  have z := Three.shape_bound Sharp.never
  exact ⟨Three.full Sharp.never,witness q,z.2.1,z.2.2.2.1,z.2.2.2.2.2.1⟩

theorem threshold (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ Forces a ∧ (scopes a).length≤k) ↔ 3≤k := by
  constructor
  · rintro ⟨_,_,p,u⟩
    exact Nat.le_trans (minimum p) u
  · intro b
    obtain ⟨a,p,d,_,l⟩ := attained
    exact ⟨a,l,p,d.symm ▸ b⟩

end Foundations.SampleThreshold
