import ExpMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Alternation Front
variable {X : Type} {n : X → Nat} {a b : X → Word} {u v : X → Nat}

/-- One unit per deletion, even after the data word has become empty. -/
theorem K.drop (h : K n a b) (j : K n a (fun x => bars (u x))) :
    K n a (fun x => (b x).drop (u x)) := by
  let c := fun x => bars (u x)
  let ix := Slices.x (b:=b) (c:=c)
  let code := fun y : Slices b c => Bounded.pair y.l y.r
  let tick := fun y : Slices b c =>
    if y.r.isEmpty then false::y.l else true::Bounded.pair (y.l.drop 1) (y.r.drop 1)
  have st : K (fun y => n (ix y)) code code :=
    K.source (Small.pair (l:=Slices.l) (r:=Slices.r)
      ((h.size.pull ix).le Slices.hl) ((j.size.pull ix).le Slices.hr))
  have tick_ok : K (fun y => n (ix y)) code tick :=
    (K.snd (b:=Slices.l) (c:=Slices.r) st).empty.ite (st.fst.mark false)
      ((st.fst.tail.pair st.snd.tail).mark true)
  refine (h.pair j).thenK (iterate (i:=ix) tick_ok ?_)
  intro x
  have path (w : Word) (i : Nat) (l : w.length ≤ (b x).length) (r : i ≤ u x) :
      Reach ix code tick x (Bounded.pair w (bars i)) (w.drop i) := by
    have t : (bars i).length ≤ (c x).length := by simp only [c,bars_len];exact r
    induction i generalizing w with
    | zero => exact Route.last ⟨⟨x,w,[],l,t⟩,rfl,rfl,rfl⟩
    | succ i ih =>
      refine Route.more ⟨⟨x,w,bars (i+1),l,t⟩,rfl,rfl,rfl⟩ ?_
      have q := ih (w.drop 1) (by rw [List.length_drop];omega) (by omega) (by
        simp only [c,bars_len];omega)
      cases w with
      | nil => simpa only [List.drop_nil] using q
      | cons _ _ => exact q
  exact path _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem K.nth (h : K n a b) (j : K n a (fun x => bars (u x))) :
    Bit n a (fun x => ((b x).get? (u x)).getD false) :=
  (h.drop j).head.eq (fun _ => by rw [Poly.At.at_head])

theorem K.sameBars (h : K n a (fun x => bars (u x))) (j : K n a (fun x => bars (v x))) :
    Bit n a (fun x => decide (u x=v x)) := by
  refine (h.same j).eq (fun x => ?_)
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun e => by simpa only [bars_len] using congrArg List.length e,congrArg bars⟩

theorem K.succBars (h : K n a (fun x => bars (u x))) :
    K n a (fun x => bars (u x+1)) := h.mark true

/-- Enumeration follows the existing Fin instance, in descending order. -/
theorem K.enumerate (h : K n a (fun x => bars (u x))) :
    K n a (fun x => Sweep.pack (fun i : Fin (u x) => bars i.val) Enum.vals) := by
  have e : K n a (fun x => BitSyntax.unary (u x) []) :=
    (h.cat (h.lit [false])).eq (fun x => tag_stop _ [])
  refine e.afterPoly (SourceCols.agents ())
    (.add (.add (.mul (.const 6) .id) (.mul .id (.add (.mul (.const 6) .id) (.const 8))))
      (.const 10)) (fun x => ?_)
  have v := Poly.agents_unary (fun _ : Unit => BitSyntax.unary (u x) []) () (u x) rfl
  have le : u x ≤ (BitSyntax.unary (u x) []).length := by rw [BitSyntax.unary_length];omega
  exact v.weaken (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul le (Nat.add_le_add_right (Nat.mul_le_mul_left 6 le) 8)) _) 10)

end Foundations.Machine.Bounded
