import Sharp
import BridgeSearch
set_option autoImplicit false
namespace Foundations.LinearSplit
open Recall Recall.BForm Encoding BinaryTree Blocks TraceGame Polarity
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {a : BForm}

/-- The root class loses at least one history at every transition. -/
def Strict (s : Slice H) (h : H) := ∀ n, ∃ g, s n h g ∧ ¬ s (n+1) h g

def formula := always (conj (box (neg (atom 0))) (neg (box (next (neg (atom 0))))))

def outside (s : Slice H) (h : H) : Val H := fun _ n g => ¬s n h g

theorem strict_of (e : dst s v formula 0 h) : Strict s h := by
  intro n
  have z := (glob ..).mp e
  apply Classical.byContradiction
  intro bad
  apply (z n (Nat.zero_le _)).2
  intro g p
  exact (z (n+1) (Nat.zero_le _)).1 g (Classical.byContradiction fun q => bad ⟨g,p,q⟩)

theorem correspondence (s : Slice H) (h : H) :
    (∃ v, dst s v formula 0 h) ↔ Strict s h := by
  refine ⟨fun ⟨_,e⟩ => strict_of e,fun z => ⟨outside s h,(glob ..).mpr ?_⟩⟩
  intro n _
  obtain ⟨g,p,q⟩ := z n
  exact ⟨fun _ u w => w u,fun y => y g p q⟩

def HoldsTo (t : Nat) : Option Nat → Prop
  | none => True
  | some i => t ≤ i

def fan : Slice (Option Nat) := fun t g w => ∀ j, j≤t → (HoldsTo j g ↔ HoldsTo j w)

theorem memory : Memory fan :=
  ⟨fun _ => ⟨fun _ _ _ => Iff.rfl,fun h j b => (h j b).symm,
    fun h e j b => (h j b).trans (e j b)⟩,fun _ _ _ h j b => h j (Nat.le.step b)⟩

theorem loses : Strict fan none :=
  fun n => ⟨some n,fun _ b => ⟨fun _ => b,fun _ => trivial⟩,
    fun u => Nat.not_succ_le_self n ((u (n+1) (Nat.le_refl _)).mp trivial)⟩

theorem exact_occurrences :
    (scopes formula).length=2 ∧ depth formula=1 ∧ BitSyntax.extent formula=1 ∧
    ∃ v, dst fan v formula 0 none :=
  ⟨rfl,rfl,rfl,(correspondence ..).mpr loses⟩

def Forces (a : BForm) :=
  (∃ (H : Type) (s : Slice H) (v : Val H) (h : H), Memory s ∧ dst s v a 0 h) ∧
  ∀ {H : Type} {s : Slice H} {v : Val H} {h : H}, Memory s → dst s v a 0 h → Strict s h

theorem attained : Forces formula :=
  let ⟨v,e⟩ := exact_occurrences.2.2.2
  ⟨⟨_,fan,v,none,memory,e⟩,fun _ e => strict_of e⟩

theorem minimum (e : Forces a) : 2 ≤ (scopes a).length := by
  obtain ⟨S,r,w,g,m,y⟩ := e.1
  apply Nat.le_of_not_lt
  intro q
  rcases single (a:=a) (by omega : (scopes a).length ≤ 1) with z|z
  · have d : Memory (point S) := ⟨fun _ => ⟨Eq.refl,Eq.symm,Eq.trans⟩,fun _ _ _ => id⟩
    have u : Incl (point S) r := fun t _ _ h => h ▸ (m.eqv t).refl _
    obtain ⟨_,b,c⟩ := e.2 d ((restrict u w a 0 g).1 z y) 0
    exact c b
  · have d : Memory universal :=
      ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ => id⟩
    obtain ⟨_,b,c⟩ := e.2 d ((lift r w a g 0).2 z y) 0
    exact c b

def Separated (s : Slice H) (h : H) (n : Nat) :=
  ∃ g : Fin (n+1) → H, (∀ i, s 0 h (g i)) ∧ ∀ i j, s n (g i) (g j) ↔ i=j

theorem lower (m : Memory s) (z : Strict s h) (n : Nat) : Separated s h n := by
  let g := fun i => Classical.choose (z i)
  have d (i : Nat) : s i h (g i) ∧ ¬s (i+1) h (g i) := Classical.choose_spec (z i)
  have apart (i j : Nat) (l : i<j) (k : j≤n) : ¬ s n (g i) (g j) := by
    intro b
    have p := (m.eqv n).symm b
    exact (d i).2 ((m.eqv _).trans (past m _ _ _ _ l (d j).1) (past m _ _ _ _ (by omega) p))
  refine ⟨fun i => g i.val,fun i => past m _ _ _ _ (Nat.zero_le _) (d i.val).1,fun i j =>
    ⟨fun b => ?_,fun u => u ▸ (m.eqv _).refl _⟩⟩
  apply Fin.ext
  by_cases a : i.val<j.val
  · exact False.elim (apart _ _ a (by omega) b)
  by_cases c : j.val<i.val
  · exact False.elim (apart _ _ c (by omega) ((m.eqv n).symm b))
  omega

end Foundations.LinearSplit
