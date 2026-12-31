import Polarity
set_option autoImplicit false
namespace Foundations.Polarity
open Recall Recall.BForm Blocks Encoding BinaryTree
variable {H I : Type} {s : Slice H} {v : Val H} {h : H} {a : BForm}
abbrev Word := Nat → Nat → Prop
def read (w : Word) (a : BForm) (t : Nat) :=
  dst (point Unit) (fun i u _ => w i u) a t ()
def WSat (a : BForm) := ∃ w, read w a 0
def here (v : Val H) (g : H) : Word := fun i n => v i n g
def universal : Slice Word := fun _ _ _ => True
def letters : Val Word := fun i n w => w i n

def erase : BForm → BForm
  | .atom i => atom i
  | .neg f => neg (erase f)
  | .conj f g => conj (erase f) (erase g)
  | .next f => next (erase f)
  | .untilF f g => untilF (erase f) (erase g)
  | .box f => erase f

theorem diagonal (v : Val H) (g : H) (a : BForm) (t : Nat) :
    dst (point H) v a t g ↔ read (here v g) (erase a) t := by
  unfold read
  induction a generalizing t with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih t)
  | next _ ih => exact ih _
  | conj a b ih jh | untilF a b ih jh => simp only [erase,dst,ih,jh]
  | box a ih =>
    exact ⟨fun z => (ih t).mp (z g rfl),fun z _ e => (show g=_ from e) ▸ (ih t).mpr z⟩

theorem positive [DecidableEq I] [Tableau.Enum I] (i : I) (z : mono true a) :
    Tableau.Sat (embed I a) ↔ WSat (erase a) := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,g,e⟩
    have m := forget i M.frame
    have u : Incl (point S) M.slice := fun t _ _ h => h ▸ (m.eqv t).refl _
    exact ⟨_,(diagonal ..).mp ((restrict u M.atom a 0 g).1 z ((embed_iff ..).mp e))⟩
  · rintro ⟨w,e⟩
    let m : Memory (point Unit) := ⟨fun _ => ⟨Eq.refl,Eq.symm,Eq.trans⟩,fun _ _ _ => id⟩
    exact ⟨Unit,⟨point Unit,extend I m,fun i t _ => w i t⟩,(),(embed_iff ..).mpr
      ((diagonal (fun i t _ => w i t) () a 0).mpr e)⟩

theorem lift (s : Slice H) (v : Val H) (a : BForm) (g : H) (t : Nat) :
    (mono true a → dst universal letters a t (here v g) → dst s v a t g) ∧
    (mono false a → dst s v a t g → dst universal letters a t (here v g)) := by
  induction a generalizing t g with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e u => e ((ih g t).2 z u),fun z e u => e ((ih g t).1 z u)⟩
  | next _ ih => exact ih _ _
  | box _ ih =>
    exact ⟨fun z e w _ => (ih w t).1 z.2 (e (here v w) trivial),fun z => Bool.noConfusion z.1⟩
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih g t).1 z.1 e.1,(jh g t).1 z.2 e.2⟩,
      fun z e => ⟨(ih g t).2 z.1 e.1,(jh g t).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,u⟩ => ⟨n,l,(ih g n).1 z.1 e,fun j b d => (jh g j).1 z.2 (u j b d)⟩,
      fun z ⟨n,l,e,u⟩ => ⟨n,l,(ih g n).2 z.1 e,fun j b d => (jh g j).2 z.2 (u j b d)⟩⟩

def shift (w : Word) (n : Nat) : Word := fun i t => w i (n+t)

theorem offset (w : Word) (a : BForm) (n t : Nat) :
    read w a (n+t) ↔ read (shift w n) a t := by
  unfold read
  induction a generalizing t with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih t)
  | next _ ih => exact ih (t+1)
  | conj _ _ ih jh => exact and_congr (ih t) (jh t)
  | box _ ih => exact ⟨fun e _ _ => (ih t).mp (e () rfl),fun e _ _ => (ih t).mpr (e () rfl)⟩
  | untilF a b ih jh =>
    constructor
    · rintro ⟨u,l,e,z⟩
      refine ⟨u-n,by omega,(ih _).mp ?_,fun j d c => (jh j).mp (z _ (by omega) (by omega))⟩
      rw [show n+(u-n)=u by omega]
      exact e
    · rintro ⟨u,l,e,z⟩
      refine ⟨n+u,by omega,(ih _).mpr e,fun j d c => ?_⟩
      have y := (jh (j-n)).mpr (z _ (by omega) (by omega))
      rw [show n+(j-n)=j by omega] at y
      exact y

theorem all_words (a : BForm) (n : Nat) :
    (∀ w, read w a n) ↔ ∀ w, read w a 0 := by
  constructor
  · intro z w
    let q : Word := fun i t => w i (t-n)
    have e : shift q n=w := by funext i t;change w i (n+t-n)=w i t;rw [Nat.add_sub_cancel_left]
    exact e ▸ (offset q a n 0).mp (z q)
  · exact fun z w => (offset w a n 0).mpr (z _)

noncomputable def test (a : BForm) : BForm := by
  letI := Classical.propDecidable (∀ w, read w a 0)
  exact if ∀ w, read w a 0 then truth else neg truth

theorem tested (a : BForm) (w : Word) (t : Nat) :
    read w (test a) t ↔ ∀ g, read g a t := by
  rw [all_words]
  unfold test read
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => top (point Unit) (fun i u _ => w i u) t ()⟩
  · rename_i h
    exact ⟨fun x => False.elim (x (top (point Unit) (fun i u _ => w i u) t ())),fun x => False.elim (h x)⟩

noncomputable def evalBoxes : BForm → BForm
  | .atom i => atom i
  | .neg f => neg (evalBoxes f)
  | .conj f g => conj (evalBoxes f) (evalBoxes g)
  | .next f => next (evalBoxes f)
  | .untilF f g => untilF (evalBoxes f) (evalBoxes g)
  | .box f => test (evalBoxes f)

theorem eval_ok (a : BForm) (t : Nat) (w : Word) :
    dst universal letters a t w ↔ read w (evalBoxes a) t := by
  induction a generalizing t w with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih t w)
  | next _ ih => exact ih _ w
  | conj _ _ ih jh => exact and_congr (ih t w) (jh t w)
  | untilF _ _ ih jh =>
    unfold read at *
    simp only [dst,evalBoxes,ih,jh]
  | box _ ih =>
    rw [evalBoxes,tested]
    exact ⟨fun z g => (ih t g).mp (z g trivial),fun z g _ => (ih t g).mpr (z g)⟩

theorem negative [DecidableEq I] [Tableau.Enum I] (i : I) (z : mono false a) :
    Tableau.Sat (embed I a) ↔ WSat (evalBoxes a) := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,g,e⟩
    exact ⟨_,(eval_ok ..).mp ((lift M.slice M.atom a g 0).2 z ((embed_iff ..).mp e))⟩
  · rintro ⟨w,e⟩
    have m : Memory universal :=
      ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ => id⟩
    exact ⟨Word,⟨universal,extend I m,letters⟩,w,(embed_iff ..).mpr ((eval_ok ..).mpr e)⟩

theorem clean (a : BForm) : scopes (erase a)=[] ∧ scopes (evalBoxes a)=[] := by
  induction a with
  | atom _ => exact ⟨rfl,rfl⟩
  | neg _ ih | next _ ih => exact ih
  | conj _ _ ih jh | untilF _ _ ih jh =>
    simp only [erase,evalBoxes,scopes,ih.1,ih.2,jh.1,jh.2]
    exact ⟨rfl,rfl⟩
  | box _ ih =>
    refine ⟨ih.1,?_⟩
    rw [evalBoxes]
    unfold test
    split <;> rfl

theorem one_scope [DecidableEq I] [Tableau.Enum I] (i : I) (z : (scopes a).length ≤ 1) :
    (mono true a ∧ (Tableau.Sat (embed I a) ↔ WSat (erase a))) ∨
    (mono false a ∧ (Tableau.Sat (embed I a) ↔ WSat (evalBoxes a))) :=
  (single z).elim (fun d => .inl ⟨d,positive i d⟩) (fun d => .inr ⟨d,negative i d⟩)

theorem erased (z : depth a=0) : erase a=a := by
  induction a with
  | atom _ => rfl
  | neg _ ih | next _ ih => simp only [erase,ih z]
  | box _ _ => exact False.elim (Nat.succ_ne_zero _ z)
  | untilF x y ih jh | conj x y ih jh =>
    have l : depth x=0 := by simp only [depth] at z;omega
    have u : depth y=0 := by simp only [depth] at z;omega
    simp only [erase,ih l,jh u]

theorem zero_tree (z : depth a=0) :
    BinaryTree.Sat a ↔ ∃ q : Nat → Prop, read (fun _ => q) a 0 := by
  have eq (l : Label) (g : Path) :
      dst through (value l) a 0 g ↔ read (here (value l) g) a 0 := by
    have e := diagonal (value l) g a 0
    rw [erased z] at e
    exact (Three.pure_change _ _ _ _ _ _ z).trans e
  constructor
  · rintro ⟨l,e⟩
    let g : Path := fun _ => false
    exact ⟨fun n => l n (node n g),(eq l g).mp (e g)⟩
  · rintro ⟨q,e⟩
    exact ⟨fun n _ => q n,fun g => (eq _ g).mpr e⟩
end Foundations.Polarity
