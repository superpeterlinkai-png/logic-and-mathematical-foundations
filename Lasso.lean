import LassoLocal
set_option autoImplicit false
namespace Foundations.Lasso
open Recall Tableau Breakpoint Gate
variable {w B : Nat}

/-- 四个局部测试有同一个空间上限。搜索只需保留调用它们所用的工作区。 -/
structure Kernel (w B : Nat) where
  start : Fin (2^w) → Gate B w 20
  edge : Fin (2^w) → Fin (2^w) → Gate B w 20
  first : Fin (2^w) → Gate B w 20
  second : Fin (2^w) → Gate B w 20

namespace Kernel
variable (k : Kernel w B)

def search : Search (Fin (2^w)) where
  start x := (k.start x).out=true
  edge x y := (k.edge x y).out=true
  first x := (k.first x).out=true
  second x := (k.second x).out=true

instance startDec : DecidablePred k.search.start :=
  fun x => inferInstanceAs (Decidable ((k.start x).out=true))

instance edgeDec : DecidableRel k.search.edge :=
  fun x y => inferInstanceAs (Decidable ((k.edge x y).out=true))

instance firstDec : DecidablePred k.search.first :=
  fun x => inferInstanceAs (Decidable ((k.first x).out=true))

instance secondDec : DecidablePred k.search.second :=
  fun x => inferInstanceAs (Decidable ((k.second x).out=true))

/-- 局部区在所有基本检查间复用，二分递归层另计。 -/
def run : Peak := k.search.peakCheck (B + 20*frame w)

theorem local_bound (x y : Fin (2^w)) :
    (k.start x).trace.2 ≤ B + 20*frame w ∧ (k.edge x y).trace.2 ≤ B + 20*frame w ∧
    (k.first x).trace.2 ≤ B + 20*frame w ∧ (k.second x).trace.2 ≤ B + 20*frame w :=
  ⟨(k.start x).bound,(k.edge x y).bound,(k.first x).bound,(k.second x).bound⟩

theorem correct : k.run.1=true ↔ k.search.Accept := (k.search.peak_ok _).1

theorem peak : k.run.2 ≤ B + bill w := by
  rw [bill,← Nat.add_assoc]
  exact (k.search.peak_ok _).2

end Kernel

/-- 满射足够。沿无限路径逐点挑一个编号，所有条件都在解码后的顶点上检查。 -/
theorem translate {A S : Type} (g : Search A) (h : Search S) (p : A → S)
    (onto : ∀ s, ∃ x, p x=s)
    (a : ∀ x, g.start x ↔ h.start (p x))
    (b : ∀ x y, g.edge x y ↔ h.edge (p x) (p y))
    (c : ∀ x, g.first x ↔ h.first (p x))
    (d : ∀ x, g.second x ↔ h.second (p x)) : g.Accept ↔ h.Accept := by
  constructor
  · rintro ⟨s,u,v,r,t⟩
    refine ⟨fun i => p (s i),(a _).mp u,fun i => (b _ _).mp (v i),?_,?_⟩
    · intro n
      obtain ⟨j,l,e⟩ := r n
      exact ⟨j,l,(c _).mp e⟩
    · intro n
      obtain ⟨j,l,e⟩ := t n
      exact ⟨j,l,(d _).mp e⟩
  · rintro ⟨s,u,v,r,t⟩
    let q := fun i => Classical.choose (onto (s i))
    have e (i : Nat) : p (q i)=s i := Classical.choose_spec (onto (s i))
    refine ⟨q,(a _).mpr (by rw [e];exact u),fun i => (b _ _).mpr (by rw [e,e];exact v i),?_,?_⟩
    · intro n
      obtain ⟨j,l,z⟩ := r n
      exact ⟨j,l,(c _).mpr (by rw [e];exact z)⟩
    · intro n
      obtain ⟨j,l,z⟩ := t n
      exact ⟨j,l,(d _).mpr (by rw [e];exact z)⟩

namespace Tests
variable {Q : Type} [Enum Q] [DecidableEq Q] [Inhabited Q] (t : Tests Q)
    (f : BForm) (B : Nat)

/-- 每个测试从当前至多两个端点解码，不生成所有顶点组成的表。 -/
def kernel : Kernel (width Q f) B :=
  let read := fun i : Fin (2^width Q f) => Code.decode (t.schedule f) i.val
  { start := fun i => (t.initial f B (read i)).widen (by decide)
    edge := fun i j => (t.edge f B (read i) (read j)).widen (by decide)
    first := fun i => (t.green f B (read i)).widen (by decide)
    second := fun i => (t.clear f B (read i)).widen (by decide) }

def run : Peak := (t.kernel f B).run

theorem kernel_iff : (t.kernel f B).search.Accept ↔ (t.logical f).Accept :=
  translate _ _ (fun i => (Code.decode (t.schedule f) i.val).view)
    (Code.onto f (t.schedule_size f)) (fun _ => t.initial_iff f B _)
    (fun _ _ => t.edge_iff f B _ _) (fun _ => t.green_iff f B _) (fun _ => t.clear_iff f B _)

theorem correct : (t.run f B).1=true ↔ t.Goal f :=
  (t.kernel f B).correct.trans ((t.kernel_iff f B).trans (t.logical_iff f))

theorem peak : (t.run f B).2 ≤ B + bill (width Q f) :=
  (t.kernel f B).peak

end Tests
end Foundations.Lasso
