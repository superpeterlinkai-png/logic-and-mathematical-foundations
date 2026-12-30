import Definitions
set_option autoImplicit false
namespace Foundations.Shift
open Agency Agency.Formula Tableau Recall Definitions
variable {I H : Type}

inductive Step (I : Type) where
  | tick
  | see (m : Mode I)

abbrev Word (I : Type) := List (Step I)
def wrap : Word I → Formula I → Formula I
  | [],f => f
  | .tick::xs,f => .next (wrap xs f)
  | .see m::xs,f => .modal m (wrap xs f)

-- Endpoints keep both coordinates, also for words with unequal tick counts.
def ends (M : Model I H) : Word I → H → Nat → H → Nat → Prop
  | [],h,t,g,s => h=g ∧ t=s
  | .tick::xs,h,t,g,s => ends M xs h (t+1) g s
  | .see m::xs,h,t,g,s => ∃ z, M.Rel t m h z ∧ ends M xs z t g s

theorem reduction (M : Model I H) (v : Val H) (xs : Word I) (a : Formula I) (h : H) (t : Nat) :
    (setVal M v).Holds (wrap xs a) h t ↔
    ∀ g s, ends M xs h t g s → (setVal M v).Holds a g s := by
  induction xs generalizing h t with
  | nil =>
    refine ⟨?_,fun w => w h t ⟨rfl,rfl⟩⟩
    rintro r g s ⟨rfl,rfl⟩;exact r
  | cons x xs ih =>
    cases x with
    | tick => exact ih h (t+1)
    | see m =>
      constructor
      · rintro r g s ⟨z,e,b⟩
        exact (ih z t).mp (r z e) g s b
      · intro r z e
        exact (ih z t).mpr (fun g s b => r g s ⟨z,e,b⟩)

def Refines (M : Model I H) (b a : Word I) (h : H) (t : Nat) :=
  ∀ g s, ends M b h t g s → ends M a h t g s

def Transfer (M : Model I H) (a b : Word I) (h : H) (t : Nat) :=
  ∀ v : Val H, ∀ f : Formula I, (setVal M v).Holds (wrap a f) h t →
    (setVal M v).Holds (wrap b f) h t

def membership (M : Model I H) (a : Word I) (h : H) (t : Nat) : Val H :=
  fun _ s g => ends M a h t g s

theorem one_test (M : Model I H) (a b : Word I) (h : H) (t : Nat) :
    (setVal M (membership M a h t)).Holds (wrap b (atom 0)) h t ↔ Refines M b a h t :=
  reduction ..

theorem transfer_iff (M : Model I H) (a b : Word I) (h : H) (t : Nat) :
    Transfer M a b h t ↔ Refines M b a h t := by
  constructor
  · intro p
    exact (one_test ..).mp (p _ (atom 0) ((one_test ..).mpr (fun _ _ e => e)))
  · intro q v f w
    exact (reduction ..).mpr fun g s e => (reduction ..).mp w g s (q g s e)

theorem counter (M : Model I H) (a b : Word I) (h : H) (t : Nat)
    (bad : ¬Refines M b a h t) :
    ∃ v : Val H, (setVal M v).Holds (wrap a (atom 0)) h t ∧
      ¬ (setVal M v).Holds (wrap b (atom 0)) h t :=
  ⟨membership M a h t,(one_test ..).mpr (fun _ _ e => e),fun e => bad ((one_test ..).mp e)⟩

def before (m : Mode I) : Word I := [.see m,.tick]
def after (m : Mode I) : Word I := [.tick,.see m]

theorem move (M : Model I H) (k l : Mode I) (h : H) (t : Nat) :
    Transfer M (before k) (after l) h t ↔ ∀ g, M.Rel (t+1) l h g → M.Rel t k h g := by
  rw [transfer_iff]
  constructor
  · intro q g p
    obtain ⟨z,e,s,_⟩ := q g (t+1) ⟨g,p,rfl,rfl⟩
    exact s ▸ e
  · rintro q g s ⟨z,e,r⟩
    exact ⟨z,q z e,r⟩

theorem move_back (M : Model I H) (k l : Mode I) (h : H) (t : Nat) :
    Transfer M (after l) (before k) h t ↔ ∀ g, M.Rel t k h g → M.Rel (t+1) l h g := by
  rw [transfer_iff]
  constructor
  · intro q g p
    obtain ⟨z,e,s,_⟩ := q g (t+1) ⟨g,p,rfl,rfl⟩
    exact s ▸ e
  · rintro q g s ⟨z,e,r⟩
    exact ⟨z,q z e,r⟩

theorem historical (M : Model I H) (h : H) (t : Nat) :
    Transfer M (before .grand) (after .box) h t :=
  (move ..).mpr fun g p i => M.frame.d4 t h g p i

def split : Slice Bool
  | 0,_,_ => True
  | _+1,h,g => h=g

def allow : Slice Bool
  | 0,_,g => g=true
  | _+1,h,g => h=g

def frame : Expansion Unit split where
  act := fun _ _ => Eq
  ought := fun _ => allow
  boxEq := by
    intro t
    cases t
    · exact ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    · exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  actEq := fun _ _ => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  d1 := by rintro _ t x _ rfl;cases t <;> simp [split]
  d2 := fun _ _ f e => ⟨f (),e (),by intro i;cases i;rfl⟩
  d4 := by intro t h g p _;exact p
  d5 := by intro _ t h g p;cases t;exact trivial;exact p
  d6 := by intro _ t h;cases t;exact ⟨true,rfl⟩;exact ⟨h,rfl⟩
  d7 := by rintro _ _ _ _ _ p rfl;exact p
  d8 := by
    intro _ t a b c e p
    cases t
    · exact p
    · exact Eq.trans e p

def trial := Model.mk split frame (fun _ _ _ => False)
theorem neither :
    ¬Transfer trial (before (.ought ())) (after (.ought ())) false 0 ∧
    ¬Transfer trial (after (.ought ())) (before (.ought ())) false 0 := by
  rw [move,move_back]
  exact ⟨fun w => Bool.noConfusion (show false=true from w false rfl),
    fun w => Bool.noConfusion (show false=true from w true rfl)⟩

theorem failed {M : Model I H} {a b : Word I} {h : H} {t : Nat}
    (bad : ¬Transfer M a b h t) :
    Sat (neg (imp (wrap a (atom 0)) (wrap b (atom 0)))) := by
  obtain ⟨v,l,r⟩ := counter M a b h t (fun e => bad ((transfer_iff ..).mpr e))
  exact ⟨H,setVal M v,h,t,fun n => n ⟨l,r⟩⟩

local instance : Enum Unit := ⟨[()],fun x => by cases x;exact .head _⟩

theorem checked {a b : Word Unit} (bad : ¬Transfer trial a b false 0) :
    decideDTDS () (challenge (imp (wrap a (atom 0)) (wrap b (atom 0)))) = true := by
  rw [refute_check,decideDTDS_iff];exact failed bad

end Foundations.Shift
