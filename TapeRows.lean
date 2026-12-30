import Tape
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.TurnOrder.Challenge.Tape
open Tableau
variable {A P : Type} {r : Nat}

structure Tile (A P : Type) where
  prev : Option A
  here : A
  after : Option A
  pre : P
  post : P
  total : P
  branch : Bool
  deriving DecidableEq

instance tileEnum [Enum A] [Enum P] : Enum (Tile A P) where
  vals := (Enum.vals (A := Option A × A × Option A × P × P × P × Bool)).map
    fun (l,c,h,p,q,t,d) => ⟨l,c,h,p,q,t,d⟩
  all := by
    rintro ⟨l,c,h,p,q,t,d⟩
    exact List.mem_map.mpr ⟨(l,c,h,p,q,t,d),Enum.all _,rfl⟩

def centers (t : Row (Tile A P) r) : Row A r := fun j => (t j).here

def branch (t : Row (Tile A P) r) : Bool := (t ⟨0,Nat.two_pow_pos r⟩).branch

namespace Rule
variable (M : Rule A P)

def decorate (s : Row A r) (b : Bool) : Row (Tile A P) r := fun j =>
  ⟨left s j,s j,right s j,M.prefix s j.val,M.suffix s (2^r-1-j.val),M.prefix s (2^r),b⟩

def Ends (t : Tile A P) :=
  (t.prev = none → t.pre = M.beginLeft) ∧
  (t.after = none → t.post = M.beginRight ∧ t.total = M.pushLeft t.pre t.here)

def Cell (j : Fin (2^r)) (t : Tile A P) :=
  (j.val = 0 ↔ t.prev = none) ∧ (j.val+1 = 2^r ↔ t.after = none) ∧ M.Ends t

def Side (t u : Tile A P) :=
  t.after = some u.here ∧ u.prev = some t.here ∧
  u.pre = M.pushLeft t.pre t.here ∧ t.post = M.pushRight u.here u.post ∧
  t.total = u.total ∧ t.branch = u.branch

def Normal (t : Row (Tile A P) r) :=
  ∀ j, M.Cell j (t j) ∧ ∀ i : Fin (2^r), i.val = j.val+1 → M.Side (t j) (t i)

def evolve (t : Tile A P) (b : Bool) : A :=
  M.next t.pre t.prev t.here t.after t.post (if M.universal t.total then b else t.branch)

theorem advance (s : Row A r) (j : Fin (2^r)) :
    M.prefix s (j.val+1) = M.pushLeft (M.prefix s j.val) (s j) := by
  have eq : Grid.col r j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [Rule.prefix,eq]

theorem retreat (s : Row A r) (j : Fin (2^r)) :
    M.suffix s (2^r-1-j.val+1) = M.pushRight (s j) (M.suffix s (2^r-1-j.val)) := by
  have eq : Grid.col r (2^r-1-(2^r-1-j.val)) = j := by
    apply Fin.ext
    unfold Grid.col
    simp only [show 2^r-1-(2^r-1-j.val) = j.val by omega,Nat.mod_eq_of_lt j.isLt]
  rw [suffix,eq]

theorem left_adj (s : Row A r) (i j : Fin (2^r)) (e : j.val = i.val+1) :
    left s j = some (s i) := by
  rw [left,dif_pos (show 0 < j.val by omega)]
  exact congrArg (fun k => some (s k)) (Fin.ext (show j.val - 1 = i.val by omega))

theorem right_adj (s : Row A r) (i j : Fin (2^r)) (e : j.val = i.val+1) :
    right s i = some (s j) := by
  rw [right,dif_pos (show i.val+1 < 2^r by omega)]
  exact congrArg (fun k => some (s k)) (Fin.ext e.symm)

theorem left_none (s : Row A r) (i : Fin (2^r)) : i.val = 0 ↔ left s i = none := by
  unfold left
  split <;> simp <;> omega

theorem right_none (s : Row A r) (i : Fin (2^r)) : i.val+1 = 2^r ↔ right s i = none := by
  unfold right
  split <;> simp <;> omega

theorem normal_write (s : Row A r) (b : Bool) : M.Normal (M.decorate s b) := by
  intro j
  refine ⟨⟨left_none s j,right_none s j,?_,?_⟩,?_⟩
  · intro g
    change M.prefix s j.val = M.beginLeft
    rw [(left_none s j).mpr g,Rule.prefix]
  · intro g
    have e := (right_none s j).mpr g
    change M.suffix s (2^r-1-j.val) = M.beginRight ∧
      M.prefix s (2^r) = M.pushLeft (M.prefix s j.val) (s j)
    rw [show 2^r-1-j.val = 0 by omega,suffix,← advance]
    exact ⟨rfl,congrArg (M.prefix s) e.symm⟩
  · intro i e
    refine ⟨right_adj s j i e,left_adj s j i e,?_,?_,rfl,rfl⟩
    · change M.prefix s i.val = M.pushLeft (M.prefix s j.val) (s j)
      rw [e,advance]
    · change M.suffix s (2^r-1-j.val) = M.pushRight (s i) (M.suffix s (2^r-1-i.val))
      rw [show 2^r-1-j.val = 2^r-1-i.val+1 by omega,retreat]

variable {M} {t : Row (Tile A P) r}

theorem pre_eq (h : M.Normal t) (j : Fin (2^r)) :
    (t j).pre = M.prefix (centers t) j.val := by
  obtain ⟨n,b⟩ := j
  induction n with
  | zero =>
    exact (h _).1.2.2.1 ((h _).1.1.mp rfl)
  | succ n ih =>
    let i : Fin (2^r) := ⟨n,by omega⟩
    exact ((h i).2 ⟨n+1,b⟩ rfl).2.2.1.trans
      ((congrArg (fun p => M.pushLeft p (t i).here) (ih i.isLt)).trans
        (M.advance (centers t) i).symm)

theorem post_eq (h : M.Normal t) (j : Fin (2^r)) :
    (t j).post = M.suffix (centers t) (2^r-1-j.val) := by
  generalize e : 2^r-1-j.val = n
  induction n generalizing j with
  | zero =>
    exact ((h j).1.2.2.2 ((h j).1.2.1.mp (by omega))).1
  | succ n ih =>
    let i : Fin (2^r) := ⟨j.val+1,by omega⟩
    have l : 2^r-1-i.val = n := by change 2^r-1-(j.val+1) = n; omega
    have g := M.retreat (centers t) i
    rw [l] at g
    exact ((h j).2 i rfl).2.2.2.1.trans
      ((congrArg (M.pushRight (t i).here) (ih i l)).trans g.symm)

theorem total_eq (h : M.Normal t) (j : Fin (2^r)) :
    (t j).total = M.prefix (centers t) (2^r) := by
  have p := Nat.two_pow_pos r
  let z : Fin (2^r) := ⟨2^r-1,by omega⟩
  have ez : z.val+1 = 2^r := Nat.sub_add_cancel p
  have all := Head.shared (fun i => (t i).total)
    (fun i k e => ((h i).2 k e).2.2.2.2.1) p
  have g := ((h z).1.2.2.2 ((h z).1.2.1.mp ez)).2
  rw [pre_eq h z] at g
  exact (all j).trans ((all z).symm.trans (g.trans
    ((M.advance (centers t) z).symm.trans (congrArg (M.prefix (centers t)) ez))))

theorem prev_eq (h : M.Normal t) (j : Fin (2^r)) :
    (t j).prev = left (centers t) j := by
  by_cases e : j.val = 0
  · exact ((h j).1.1.mp e).trans ((left_none _ _).mp e).symm
  · let i : Fin (2^r) := ⟨j.val-1,by omega⟩
    have g : j.val = i.val+1 := (Nat.sub_add_cancel (by omega)).symm
    exact ((h i).2 j g).2.1.trans (left_adj (centers t) i j g).symm

theorem after_eq (h : M.Normal t) (j : Fin (2^r)) :
    (t j).after = right (centers t) j := by
  by_cases e : j.val+1 = 2^r
  · exact ((h j).1.2.1.mp e).trans ((right_none _ _).mp e).symm
  · let i : Fin (2^r) := ⟨j.val+1,by omega⟩
    exact ((h j).2 i rfl).1.trans (right_adj (centers t) j i rfl).symm

theorem branch_eq (h : M.Normal t) (j : Fin (2^r)) : (t j).branch = branch t :=
  Head.shared (fun i => (t i).branch) (fun i k e => ((h i).2 k e).2.2.2.2.2)
    (Nat.two_pow_pos r) j

theorem recover (h : M.Normal t) : t = M.decorate (centers t) (branch t) := by
  funext j
  simp only [decorate,← prev_eq h,← after_eq h,← pre_eq h,← post_eq h,← total_eq h j,
    ← branch_eq h j,centers]

theorem evolves (h : M.Normal t) (u : Bool) (j : Fin (2^r)) :
    M.evolve (t j) u = M.step (centers t)
      (if M.universal (M.prefix (centers t) (2^r)) then u else branch t) j := by
  rw [recover h]
  rfl

end Rule
end Foundations.TurnOrder.Challenge.Tape
