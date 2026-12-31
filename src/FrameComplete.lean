import ExpSpace
import FibUniversal
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

namespace FixedFrame
open Recall Encoding BinaryTree BitSyntax
open FibExt
variable {H : Type} {s : Slice H} {h : H}

/-- The frame and the distinguished history are held fixed over all inputs.
    Only the valuation can change. -/
def Realizes (s : Slice H) (h : H) (x : Word) :=
  ∃ (m : Nat) (f : BForm), (scopes f).length≤2 ∧
    x=packet (embed (Fin (m+1)) f) ∧ ∃ v, dst s v f 0 h

theorem semantics (m : Nat) (f : BForm) :
    Interpreted.Sat (embed (Fin (m+1)) f) ↔ FibExt.Sat f := by
  rw [Interpreted.sat_iff (0 : Fin (m+1)),Tableau.initial_iff (0 : Fin (m+1))]
  constructor
  · rintro ⟨A,M,g,t⟩
    exact ⟨A,M.slice,M.atom,g,forget (0 : Fin (m+1)) M.frame,(embed_iff ..).mp t⟩
  · rintro ⟨A,r,v,g,b,t⟩
    let M : Model (Fin (m+1)) A := ⟨r,extend _ b,v⟩
    exact ⟨A,M,g,(embed_iff M ..).mpr t⟩

theorem agrees (u : Memory s) (d : Universal s h) (x : Word) :
    History.language x=true ↔ Realizes s h x := by
  rw [History.language_iff]
  constructor
  · rintro ⟨k,f,z,e,b⟩
    exact ⟨k,f,z,e,d f z ((semantics k f).mp b)⟩
  · rintro ⟨k,f,z,e,v,b⟩
    exact ⟨k,f,z,e,(semantics k f).mpr ⟨H,s,v,h,u,b⟩⟩

theorem complete (u : Memory s) (d : Universal s h) :
    ∃ L : Language, (∀ x, L x=true ↔ Realizes s h x) ∧ Single.CleanSpace L ∧ Complete L :=
  ⟨History.language,agrees u d,History.tape_of onFragment,History.complete⟩

theorem probe (u : Memory s) :
    (∀ x, History.language x=true ↔ Realizes s h x) ↔ ∃ v, dst s v formula 0 h := by
  refine ⟨?_,fun b => agrees u ((universal_iff u).mpr b)⟩
  intro a
  have b : History.language (packet (embed (Fin 1) formula))=true :=
    (History.language_iff _).mpr ⟨0,formula,Nat.le_of_eq shape.1,rfl,
      (semantics ..).mpr ⟨_,_,_,_,repeated_mem,repeated_model⟩⟩
  obtain ⟨m,f,_,e,q⟩ := (a _).mp b
  have j : packet (embed (Fin 1) formula)=packet (embed (Fin 1) f) :=
    (History.shrink_packet formula 0).symm.trans
      ((congrArg History.shrink e).trans (History.shrink_packet f m))
  have k := congrArg Refine.form j
  rw [Refine.recover,Refine.recover] at k
  exact k.symm ▸ q

theorem countable_comb :
    ∃ L : Language, (∀ x, L x=true ↔ Realizes repeated center x) ∧
      Single.CleanSpace L ∧ Complete L :=
  complete repeated_mem fixed

theorem binary_tree (g : Path) :
    ∃ L : Language, (∀ x, L x=true ↔ Realizes through g x) ∧
      Single.CleanSpace L ∧ Complete L :=
  complete prefix_mem (binary g)

end FixedFrame


namespace FixedFrame
open Recall Encoding BinaryTree BitSyntax FibExt

/-- A single formula tests adequacy of the fixed-frame interpretation
    on every input. It need not ask the same valuation to work twice. -/
def Characterizes (a : BForm) :=
  ∀ {H : Type} {s : Slice H} {h : H}, Memory s →
    ((∀ x, History.language x=true ↔ Realizes s h x) ↔ ∃ v, dst s v a 0 h)

theorem minimal {a : BForm} (e : Characterizes a) : 2 ≤ (scopes a).length := by
  obtain ⟨v,p⟩ := (e (h:=center) repeated_mem).mp (agrees repeated_mem fixed)
  apply Nat.le_of_not_lt
  intro q
  obtain ⟨_,b⟩ := one (a:=a) (by omega) true
  have g := (e (h:=none) LinearSplit.memory).mpr (thin_model repeated_mem p b)
  exact once_left (((ext_frame LinearSplit.memory fan_dist).mp
    ((probe LinearSplit.memory).mp g)).2)

theorem probe_budget (k : Nat) :
    (∃ a, Characterizes a ∧ extent a=1 ∧ depth a=2 ∧ (scopes a).length≤k) ↔ 2≤k :=
  ⟨fun ⟨_,e,_,_,l⟩ => Nat.le_trans (minimal e) l,fun d =>
    ⟨formula,fun u => probe u,shape.2.2,shape.2.1,shape.1.symm ▸ d⟩⟩

end FixedFrame

end Foundations.Machine.Bounded
