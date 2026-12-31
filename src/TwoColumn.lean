import TwoRecords
set_option autoImplicit false
namespace Foundations.TwoColumn
open Recall Recall.BForm Blocks Encoding Two.Grid BitSyntax
variable {A H I : Type} {w : Nat}

structure Tape (A : Type) where
  input : List A
  blank : A
  step : Bool → A → A → A → A
  reject : A → Bool

structure View (A : Type) where
  l : A
  c : A
  r : A

structure Column (A : Type) where
  j : Nat
  row : Nat → View A

def Column.need (d : Column A) (t i : Nat) (a : A) :=
  (i+1=d.j ∧ (d.row t).l=a) ∨ (i=d.j+1 ∧ (d.row t).r=a)

def Column.gives (d : Column A) (t i : Nat) (a : A) :=
  d.j=i ∧ (d.row t).c=a

namespace Tape
variable (D : Tape A)

def initial (j : Nat) := (D.input.get? j).getD D.blank

def update (w j : Nat) (v : View A) : A :=
  D.step (decide (j=0)) (if j=0 then v.c else v.l) v.c
    (if j+1=w then D.blank else v.r)

def cell (w : Nat) : Nat → Nat → A
  | 0 => D.initial
  | t+1 => fun j => D.update w j ⟨cell w t (j-1),cell w t j,cell w t (j+1)⟩

def Safe (w : Nat) := ∀ t j, j<w → D.reject (D.cell w t j)=false

def Legal (w : Nat) (d : Column A) :=
  d.j<w ∧ (d.row 0).c=D.initial d.j ∧
  ∀ t, D.reject (d.row t).c=false ∧ (d.row (t+1)).c=D.update w d.j (d.row t)

def Covers (w : Nat) (R : H → Column A) :=
  ∀ g t i a, i<w → (R g).need t i a → ∃ h, (R h).gives t i a

def Good (w : Nat) (R : H → Column A) :=
  (∀ g, D.Legal w (R g)) ∧ Covers w R

variable {D} {R : H → Column A}

theorem covered (e : D.Good w R) (h : H) (j : Nat) (l : j<w) : ∃ g, (R g).j=j := by
  have down (n : Nat) (g : H) (a : (R g).j=n) : ∃ z, (R z).j=0 := by
    induction n generalizing g with
    | zero => exact ⟨g,a⟩
    | succ n ih =>
      have b := (e.1 g).1
      obtain ⟨z,u,_⟩ := e.2 g 0 n (R g |>.row 0).l (by omega) (.inl ⟨a.symm,rfl⟩)
      exact ih z u
  induction j with
  | zero => exact down _ h rfl
  | succ j ih =>
    obtain ⟨g,a⟩ := ih (by omega)
    obtain ⟨z,u,_⟩ := e.2 g 0 (j+1) (R g |>.row 0).r l (.inr ⟨by omega,rfl⟩)
    exact ⟨z,u⟩

theorem forced (e : D.Good w R) (t : Nat) (g : H) :
    ((R g).row t).c=D.cell w t (R g).j := by
  induction t generalizing g with
  | zero => exact (e.1 g).2.1
  | succ t ih =>
    have b := (e.1 g).1
    rw [((e.1 g).2.2 t).2,cell]
    simp only [update,ih g]
    congr 1
    · split
      · rfl
      · obtain ⟨h,u,v⟩ := e.2 g t ((R g).j-1) ((R g).row t).l (by omega)
          (.inl ⟨by omega,rfl⟩)
        exact v.symm.trans ((ih h).trans (by rw [u]))
    · split
      · rfl
      · obtain ⟨h,u,v⟩ := e.2 g t ((R g).j+1) ((R g).row t).r (by omega)
          (.inr ⟨rfl,rfl⟩)
        exact v.symm.trans ((ih h).trans (by rw [u]))

theorem sound (e : D.Good w R) (h : H) : D.Safe w := by
  intro t j l
  obtain ⟨g,rfl⟩ := covered e h j l
  rw [←forced e t g]
  exact ((e.1 g).2.2 t).1

variable (D)
def actual (w : Nat) (j : Fin w) : Column A :=
  ⟨j.val,fun t => ⟨D.cell w t (j.val-1), D.cell w t j.val, D.cell w t (j.val+1)⟩⟩

theorem complete (a : D.Safe w) : D.Good w (D.actual w) := by
  refine ⟨fun g => ⟨g.isLt,rfl,fun t => ⟨a t _ g.isLt,rfl⟩⟩,?_⟩
  rintro g t i _ l (⟨u,rfl⟩|⟨u,rfl⟩)
  · change i+1=g.val at u
    exact ⟨⟨i,l⟩,rfl,congrArg (D.cell w t) (show i=g.val-1 by omega)⟩
  · exact ⟨⟨i,l⟩,rfl,congrArg (D.cell w t) u⟩

theorem characterize (p : 0<w) :
    D.Safe w ↔ ∃ (S : Type) (_ : S) (X : S → Column A), D.Good w X :=
  ⟨fun a => ⟨Fin w,⟨0,p⟩,_,D.complete a⟩,fun ⟨_,g,_,a⟩ => sound a g⟩

/-- A word implements a column. Soundness only needs implications in the
    two directions stated here, without any implicit uniqueness of words. -/
structure Codec (w : Nat) (valid ask : BForm) (slot : Nat → Nat → A → Nat) : Prop where
  plain : depth valid=0 ∧ depth ask=0 ∧ extent valid=1 ∧ extent ask=1
  parse : ∀ q, holds q valid 0 → ∃ d, D.Legal w d ∧
    (∀ t i a, i<w → d.need t i a → holds q ask (slot t i a)) ∧
    (∀ t i a, i<w → ¬q (slot t i a) → d.gives t i a)
  write : ∀ d, D.Legal w d → ∃ q, holds q valid 0 ∧
    (∀ t i a, i<w → d.gives t i a → ¬q (slot t i a)) ∧
    ∀ n, holds q ask n → ∃ t i a, i<w ∧ d.need t i a ∧ n=slot t i a

variable {D} {valid ask : BForm} {slot : Nat → Nat → A → Nat}

theorem extract (c : D.Codec w valid ask slot) {s : Slice H} {v : Val H} {h : H}
    (m : Memory s) (e : dst s v (query valid ask) 0 h) :
    ∃ R : {g // s 0 h g} → Column A, D.Good w R := by
  let U := {g // s 0 h g}
  let word (g : U) := fun n => v 0 n g.val
  obtain ⟨p,q,b,a⟩ := c.plain
  have z (g : U) := c.parse (word g) ((along _ _ _ valid p (Nat.le_of_eq b) 0).mp
    (e g.val g.property).1)
  let R (g : U) := Classical.choose (z g)
  have Z (g : U) := Classical.choose_spec (z g)
  refine ⟨R,fun g => (Z g).1,?_⟩
  intro g t i y l r
  have hit := (along s v g.val ask q (Nat.le_of_eq a) _).mpr ((Z g).2.1 t i y l r)
  have test := (imp ..).mp ((glob ..).mp (e g.val g.property).2 _ (Nat.zero_le _)) hit
  apply Classical.byContradiction
  intro no
  apply test
  intro u x
  let d : U := ⟨u,(m.eqv 0).trans g.property (past m 0 _ _ _ (Nat.zero_le _) x)⟩
  exact Classical.byContradiction fun j => no ⟨d,(Z d).2.2 t i y l j⟩

theorem model (c : D.Codec w valid ask slot) (p : 0<w) (e : D.Safe w) :
    ∃ v : Val (Fin w), dst (fun _ _ _ => True) v (query valid ask) 0 ⟨0,p⟩ := by
  have ok := D.complete e
  have z (g : Fin w) := c.write (D.actual w g) (ok.1 g)
  let x (g : Fin w) := Classical.choose (z g)
  have W (g : Fin w) := Classical.choose_spec (z g)
  let u : Slice (Fin w) := fun _ _ _ => True
  let v : Val (Fin w) := fun _ n g => x g n
  obtain ⟨p,q,b,a⟩ := c.plain
  refine ⟨v,fun g _ => ⟨(along u v g valid p (Nat.le_of_eq b) 0).mpr (W g).1,(glob ..).mpr ?_⟩⟩
  intro n _
  apply (imp ..).mpr
  intro r l
  obtain ⟨t,i,y,f,d,h⟩ := (W g).2.2 n ((along u v g ask q (Nat.le_of_eq a) n).mp r)
  obtain ⟨k,j⟩ := ok.2 g t i y f d
  have w := l k trivial
  rw [h] at w
  exact (W k).2.1 t i y f j w

theorem two_boxes [DecidableEq I] [Tableau.Enum I] (i : I)
    (c : D.Codec w valid ask slot) (p : 0<w) :
    Tableau.Sat (embed I (query valid ask)) ↔ D.Safe w := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,h,e⟩
    have m := forget i M.frame
    obtain ⟨_,z⟩ := extract c m ((embed_iff ..).mp e)
    exact sound z ⟨h,(m.eqv 0).refl h⟩
  · intro a
    obtain ⟨v,e⟩ := model c p a
    let u : Slice (Fin w) := fun _ _ _ => True
    have m : Memory u :=
      ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ => id⟩
    exact ⟨Fin w,⟨u,extend I m,v⟩,⟨0,p⟩,(embed_iff ..).mpr e⟩
end Tape

/-- Deleting neighbour coverage allows a nonrejecting column to hide a
    rejecting first cell, even with deterministic, persistent data. -/
def hidden : Tape Bool := ⟨[true],false,fun _ _ c _ => c,id⟩

theorem missing :
    (∃ d, hidden.Legal 2 d) ∧ ¬hidden.Safe 2 := by
  refine ⟨⟨⟨1,fun _ => ⟨false,false,false⟩⟩,by decide,rfl,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
  intro s
  exact Bool.noConfusion (s 0 0 (by decide))

end Foundations.TwoColumn
