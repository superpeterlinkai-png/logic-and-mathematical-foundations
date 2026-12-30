import LassoTests
set_option autoImplicit false
namespace Foundations.Lasso
open Recall Tableau Breakpoint Breakpoint.Clock
variable {Q : Type}

/-- 带轮指针的类型。类型的前驱条件不涉及指针。 -/
abbrev Mark (L : Jobs Q) := Q × Index L

structure Vertex (L : Jobs Q) where
  live : Q → Prop
  debt : Mark L → Prop
  root : Mark L

variable (L : Jobs Q) (R : Q → Q → Prop) (exit : (Q → Prop) → Q → Prop)

def hop (v : Q → Prop) (x y : Mark L) :=
  (R x.1 y.1 ∧ Clock.Step L x.1 x.2 y.2) ∧ v y.1

def pending (s : Vertex L) (x : Mark L) :=
  (s.debt x ∨ (Breakpoint.Empty s.debt ∧ s.live x.1)) ∧
    ¬ Green L x.2 ∧ ¬ exit s.live x.1

/-- 两个标记分别检查主路径和清空轮次。出口只参与逐点的后继与待清条件。 -/
def diagram (OK : (Q → Prop) → Prop) (start : (Q → Prop) → Q → Prop) :
    Search (Vertex L) where
  start s := start s.live s.root.1 ∧ Breakpoint.Empty s.debt
  edge s t :=
    OK s.live ∧ s.live s.root.1 ∧ hop L R t.live s.root t.root ∧
    (∀ y, t.live y → ∃ x, s.live x ∧ R x y) ∧
    (∀ x : Mark L, s.live x.1 → exit s.live x.1 ∨ ∃ y, hop L R t.live x y) ∧
    (∀ x, s.debt x → s.live x.1) ∧
    (∀ x, pending L exit s x → ∃ y, hop L R t.live x y ∧ t.debt y)
  first s := Green L s.root.2
  second s := Breakpoint.Empty s.debt

/-- 由候选层序列解释轮次的四个局部关系。 -/
def tracked (U : Nat → Q → Prop) : Breakpoint.Layers (Mark L) where
  live n x := U n x.1
  green _ x := Green L x.2
  exit n x := exit (U n) x.1
  edge _ x y := R x.1 y.1 ∧ Clock.Step L x.1 x.2 y.2

variable {L R exit} {lab : Q → BForm → Prop} {f : BForm}
  {start : (Q → Prop) → Q → Prop}

theorem monitored [Enum Q] (U : Nat → Q → Prop) (h : Prev R U)
    (e : (graph lab R U h).jobs f = L) :
    ((graph lab R U h).ExitCover f (fun i => exit (U i)) ∧
      ∃ p, (graph lab R U h).Good f p 0 ∧ start (U 0) (p 0)) ↔
    ((tracked L R exit U).Total ∧ (∃ O, (tracked L R exit U).Round O) ∧
      ∃ r, U 0 (r 0).1 ∧ (tracked L R exit U).Forever r 0 ∧ start (U 0) (r 0).1) := by
  subst L
  let G := graph lab R U h
  let E := fun i => exit (U i)
  rw [G.exit_criterion, and_assoc]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨p,g,a⟩
    obtain ⟨r,d,w⟩ := G.lift_forever f E p 0 (Fin.last _) g
    exact ⟨r,by rw [d]; exact (g.1 0 (Nat.le_refl _)).1,w,by rw [d];exact a⟩
  · rintro ⟨r,z,w,a⟩
    exact ⟨_,G.drop_forever f E r 0 z w,a⟩

theorem diagram_iff [Enum Q] (OK : (Q → Prop) → Prop)
    (e : ∀ U h, (graph lab R U h).jobs f = L) :
    (diagram L R exit OK start).Accept ↔ Spec lab f OK R exit start := by
  constructor
  · rintro ⟨s,⟨initial,empty⟩,edge,green,clear⟩
    let U := fun n => (s n).live
    let r := fun n => (s n).root
    let O := fun n => (s n).debt
    have h : Prev R U := fun n => (edge n).2.2.2.1
    have c : (tracked L R exit U).Round O :=
      ⟨empty, fun n => (edge n).2.2.2.2.2.1, fun n => (edge n).2.2.2.2.2.2, clear⟩
    have total : (tracked L R exit U).Total := fun n => (edge n).2.2.2.2.1
    have stay : (tracked L R exit U).Forever r 0 :=
      ⟨fun n _ => (edge n).2.2.1,green⟩
    obtain ⟨cover,p,path,a⟩ := (monitored (start:=start) (exit:=exit) U h (e U h)).mpr
      ⟨total,⟨O,c⟩,r,(edge 0).2.1,stay,initial⟩
    exact ⟨U,h,p,fun n => (edge n).1,cover,path,a⟩
  · rintro ⟨U,h,p,ok,cover,path,a⟩
    obtain ⟨total,⟨O,c⟩,r,at0,stay,initial⟩ :=
      (monitored (start:=start) (exit:=exit) U h (e U h)).mp ⟨cover,p,path,a⟩
    have live (n : Nat) : U n (r n).1 := by
      cases n with
      | zero => exact at0
      | succ n => exact (stay.1 n (Nat.zero_le _)).2
    exact ⟨fun n => ⟨U n,O n,r n⟩,⟨initial,c.start⟩,fun n =>
      ⟨ok n,live n,stay.1 n (Nat.zero_le _),h n,total n,c.sub n,c.step n⟩,stay.2,c.clear⟩

end Foundations.Lasso
