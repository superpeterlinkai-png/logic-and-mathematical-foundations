import Tableau

/- Two actual moments can yield the very same marked point while their
   predecessors have disjoint tables. This tests the quantifier over the
   representative history in Agency.Projection.repair. -/
set_option autoImplicit false

namespace Foundations.Predecessor
open Agency Tableau Tableau.Compress

def one : Holders Unit := ⟨(), (), fun _ i => by cases i; rfl⟩
def p : Formula Unit := .atom 0

def separate : Recall.Slice Bool := fun _ h g => h = g

def model : Model Unit Bool where
  slice := separate
  frame := Recall.extend Unit
    (show Recall.Memory separate from
      ⟨fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun _ _ _ e => e⟩)
  atom a n h := a = 0 ∧ (n ≠ 0 ∨ h = true)

abbrev Vertex := Point one p

theorem singleton_table (h : Bool) (n : Nat) (x : Row p) :
    table model p h n x = true ↔ Stamp model h n x := by
  rw [Compress.member]
  exact ⟨fun ⟨g,e,s⟩ => (show h = g from e).symm ▸ s, fun s => ⟨h,rfl,s⟩⟩

theorem only_column (j : Col p) : j.val = p := by
  have m : j.val ∈ [p] := j.property
  exact (List.mem_cons.mp m).resolve_right (fun e => by cases e)

open Classical in
theorem later_record (h g : Bool) (n : Nat) :
    record model p h (n+1) = record model p g (n+1) := by
  apply Prod.ext
  · funext j
    have eq := only_column j
    apply Bool.eq_iff_iff.mpr
    change decide (model.Holds j.val h (n+1)) = true ↔ decide (model.Holds j.val g (n+1)) = true
    rw [decide_eq_true_eq,decide_eq_true_eq,eq]
    exact ⟨fun _ => ⟨rfl,.inl (Nat.succ_ne_zero _)⟩,fun _ => ⟨rfl,.inl (Nat.succ_ne_zero _)⟩⟩
  · funext i
    apply Bool.eq_iff_iff.mpr
    change decide (model.frame.ought i (n+1) h h) = true ↔ decide (model.frame.ought i (n+1) g g) = true
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem later_stamp (h g : Bool) (n : Nat) (x : Row p) :
    Stamp model h (n+1) x ↔ Stamp model g (n+1) x := by
  have masks (a b : Mask p) : a = b := by
    funext j
    have eq := only_column j.val
    have impossible := j.property
    rw [eq] at impossible
    contradiction
  exact ⟨fun s => ⟨s.1.trans (later_record h g n),masks _ _⟩,
    fun s => ⟨s.1.trans (later_record g h n),masks _ _⟩⟩

theorem later_mark (h g : Bool) (n : Nat) (y : Vertex) :
    Mark model h (n+1) y ↔ Mark model g (n+1) y := by
  have eq : table model p h (n+1) = table model p g (n+1) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [singleton_table,singleton_table,later_stamp h g]
  unfold Mark
  rw [eq,later_stamp h g]

theorem earlier_separate {x w : Vertex} (a : Mark model false 0 x) (b : Mark model true 0 w) :
    ¬ (cells one p).same x w := by
  intro e
  obtain ⟨g,fg,c⟩ := representative a e
  have old : Mark model false 0 w := (show false = g from fg).symm ▸ c
  have yes : model.Holds p true 0 := ⟨rfl,.inr rfl⟩
  have bad := (bit old.2 (self_part p)).mp ((bit b.2 (self_part p)).mpr yes)
  exact bad.2.elim (fun h => h rfl) Bool.false_ne_true

/-- The actual step survives. The chosen target copy is also the copy of
    a different history, for which no joint predecessor can be found. -/
theorem counterexample :
    ∃ x y : Vertex, Mark model false 0 x ∧ Mark model false 1 y ∧ Mark model true 1 y ∧
      Elim.Within (edge one p) (Compress.image model) x y ∧
      ¬ ∃ w, Mark model true 0 w ∧ (cells one p).joint x w := by
  obtain ⟨x,a⟩ := marked model one p false 0
  obtain ⟨y,b⟩ := marked model one p false 1
  exact ⟨x,y,a,b,(later_mark false true 0 y).mp b,Compress.step a b,
    fun ⟨_,c,j⟩ => earlier_separate a c j.1⟩

theorem no_projection :
    ¬ ∃ q : Projection Bool (cells one p) Coherent pass,
      ∀ h n x, q.mark h n x ↔ Mark model h n x := by
  rintro ⟨q,eq⟩
  obtain ⟨x,y,a,b,c,_,bad⟩ := counterexample
  obtain ⟨w,hw,j⟩ := q.repair false true 0 x y y ((eq ..).mpr a) ((eq ..).mpr b)
    ((cells one p).eqM.refl y) ((eq ..).mpr c)
  exact bad ⟨w,(eq ..).mp hw,j⟩

end Foundations.Predecessor
