import CellSearchJob

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Foundations.Machine.Bounded.Savitch
open Breakpoint Bits Stack Front
variable {X : Type} {n : X → Nat} {a : X → Word} {w : X → Nat}
  {D : (x : X) → Search (Vertex (w x))} [∀ x, DecidableRel (D x).edge]
  [∀ x, DecidablePred (D x).start] [∀ x, DecidablePred (D x).first]
  [∀ x, DecidablePred (D x).second]

theorem work (h : RealizableSearch n a w D) :
    K (fun j : Job w Work => n j.x) (fun j => packState a (activeJob j))
      (fun j => sendState a D (activeJob j)) := by
  let size := fun j : Job w Work => n j.x
  let data := fun j : Job w Work => packState a (activeJob j)
  have src : K size data (fun j => pair (a j.x) (code (j.f.focus,j.l))) :=
    (source h.width).pull activeJob
  have base := src.fst
  have head : K size data (fun j => activeWord j.f.c.isSome (bars j.f.d.val) (encode j.f.u)
      (encode j.f.v) j.f.counter (pending j.l)) := src.snd.eq (fun _ => work_code ..)
  have loop : Bit size data (fun j => j.f.c.isSome) := head.tail.head
  have args : K size data (fun j => pair (bars j.f.d.val) (pair (encode j.f.u)
      (pair (encode j.f.v) (pair j.f.counter (pending j.l))))) := head.tail.tail
  have dep := args.fst
  have u := args.snd.fst
  have v := args.snd.snd.fst
  have c := args.snd.snd.snd.fst
  have r := args.snd.snd.snd.snd
  have width : K size data (fun j => bars (w j.x)) := base.thenK (h.width.pull Job.x)
  have edge : Bit size data (fun j => decide ((D j.x).edge j.f.u j.f.v)) :=
    (base.pair (u.pair v)).thenK (h.edge.pull (fun j : Job w Work => ⟨j.x,j.f.u,j.f.v⟩))
  have test : Bit size data (fun j => decide (j.f.u=j.f.v ∨ (D j.x).edge j.f.u j.f.v)) := by
    refine ((u.same v).or edge).eq ?_
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bits.inj]
  have body := loop.ite (writeLoop dep u v c r) (writeCall test dep u v width r)
  exact ((base.pair body).mark true).eq (fun _ => (work_step ..).symm)

theorem back (h : RealizableSearch n a w D) :
    K (fun j : Returning w => n j.x) (fun j => packState a (retJob (popJob j)))
      (fun j => sendState a D (retJob (popJob j))) := by
  let size := fun j : Returning w => n j.x
  let data := fun j : Returning w => packState a (retJob (popJob j))
  have src : K size data (fun j => pair (a j.x) (retWord j.b (pending (j.r::j.l)))) :=
    (source h.width).pull (fun j => retJob (popJob j))
  have base := src.fst
  have b : Bit size data Returning.b := src.snd.tail.head
  have flag : Bit size data (fun j => j.r.right) := src.snd.tail.tail.head
  have args : K size data (fun j => pair (bars j.r.depth.val) (pair (encode j.r.x)
      (pair (encode j.r.y) (pair (encode j.r.z) (pending j.l))))) := src.snd.tail.tail.tail
  have body := writeBack b flag args.fst args.snd.fst args.snd.snd.fst
    args.snd.snd.snd.fst args.snd.snd.snd.snd
  exact ((base.pair body).mark true).eq (fun _ => (back_step ..).symm)

theorem returned (h : RealizableSearch n a w D) :
    K (fun j : Returned w => n j.x) (fun j => packState a (retJob j))
      (fun j => sendState a D (retJob j)) := by
  have src : K (fun j : Returned w => n j.x) (fun j => packState a (retJob j))
      (fun j => pair (a j.x) (retWord j.f (pending j.l))) :=
    (source h.width).pull retJob
  have b : Bit (fun j : Returned w => n j.x) (fun j => packState a (retJob j))
      (fun j => j.f) := src.snd.tail.head
  refine K.cover src.snd.tail.tail.empty (K.mark b false) (back h) ?_
  rintro ⟨x,b,l,z⟩
  cases l with
  | nil => exact ⟨⟨x,b,[],z⟩,rfl,rfl,rfl⟩
  | cons r l => exact ⟨⟨x,b,r,l,z⟩,rfl,rfl,rfl⟩

/-- A single bounded-space routine performs any nonterminal stack step or
    emits the final singleton at the terminal return. -/
theorem transition (h : RealizableSearch n a w D) :
    K (fun j : Current w => n j.x) (packState a) (sendState a D) := by
  have src : K (fun j : Current w => n j.x) (packState a)
      (fun j => pair (a j.x) (code (j.f,j.l))) := source h.width
  refine K.cover src.snd.head (work h) (returned h) ?_
  rintro ⟨x,f,l,z⟩
  cases f with
  | call d u v => exact ⟨⟨x,⟨d,u,v,none⟩,l,z⟩,rfl,rfl,rfl⟩
  | loop d u v c => exact ⟨⟨x,⟨d,u,v,some c⟩,l,z⟩,rfl,rfl,rfl⟩
  | ret b => exact ⟨⟨x,b,l,z⟩,rfl,rfl,rfl⟩

end Foundations.Machine.Bounded.Savitch
