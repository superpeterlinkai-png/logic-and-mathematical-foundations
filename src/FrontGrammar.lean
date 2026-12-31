import FrontFields
set_option autoImplicit false

namespace Foundations.Machine.Front
open BitSyntax Agency
open Fetch (act_eq save)
open Link (R)

/-- Exactly n consecutive formulas, with no unparsed tail. -/
def Forest (m : Nat) : Nat → Word → Prop
  | 0,xs => xs = []
  | n+1,xs => ∃ (f : Formula (Fin m)) (ys : Word), xs = write f ys ∧ Forest m n ys

def Body (m n : Nat) : Nat → Word → Prop
  | 0,xs => ∃ k zs, xs = put k zs ∧ Forest m n zs
  | 1,xs => Forest m (n+1) xs
  | 2,xs => Forest m (n+2) xs
  | 3,xs => ∃ k zs, xs = put k zs ∧ k < 2*m+2 ∧ Forest m (n+1) zs
  | 4,xs => Forest m (n+1) xs
  | 5,xs => Forest m (n+2) xs
  | _ + 6,_ => False

theorem mode_range (m k : Nat) (h : k < 2*m+2) : ∃ a : Mode (Fin m), k = mode a := by
  match k with
  | 0 => exact ⟨.box,rfl⟩
  | 1 => exact ⟨.grand,rfl⟩
  | k+2 =>
    have e : k/2 < m := by omega
    by_cases z : k%2=0
    · exact ⟨.stit ⟨k/2,e⟩,by simp [mode];omega⟩
    · exact ⟨.ought ⟨k/2,e⟩,by simp [mode];omega⟩

theorem grammar (m n tag : Nat) (xs : Word) :
    Forest m (n+1) (unary tag xs) ↔ Body m n tag xs := by
  rw [Forest]
  constructor
  · rintro ⟨f,ys,eq,h⟩
    cases f with
    | atom p =>
      rw [write,unary_eq] at eq
      rw [eq.1,eq.2]; exact ⟨p,ys,rfl,h⟩
    | neg f | next f =>
      rw [write,unary_eq] at eq
      rw [eq.1,eq.2]; exact ⟨f,ys,rfl,h⟩
    | both f g | untilF f g =>
      rw [write,unary_eq] at eq
      rw [eq.1,eq.2]; exact ⟨f,_,rfl,g,ys,rfl,h⟩
    | modal a f =>
      rw [write,unary_eq] at eq
      rw [eq.1,eq.2]; exact ⟨mode a,_,rfl,Nat.lt_succ_of_le (mode_bound a),f,ys,rfl,h⟩
  · match tag with
    | 0 =>
      rintro ⟨k,zs,rfl,h⟩
      exact ⟨.atom k,zs,rfl,h⟩
    | 1 =>
      rintro ⟨f,zs,rfl,h⟩
      exact ⟨.neg f,zs,rfl,h⟩
    | 2 =>
      rintro ⟨f,_,rfl,g,zs,rfl,h⟩
      exact ⟨.both f g,zs,rfl,h⟩
    | 3 =>
      rintro ⟨k,_,rfl,l,f,zs,rfl,h⟩
      obtain ⟨a,rfl⟩ := mode_range _ _ l
      exact ⟨.modal a f,zs,rfl,h⟩
    | 4 =>
      rintro ⟨f,zs,rfl,h⟩
      exact ⟨.next f,zs,rfl,h⟩
    | 5 =>
      rintro ⟨f,_,rfl,g,zs,rfl,h⟩
      exact ⟨.untilF f g,zs,rfl,h⟩
    | _+6 => exact False.elim

theorem tag_stop (k : Nat) (xs : Word) : bars k ++ false::xs = unary k xs := by
  induction k <;> simp [bars,unary, *]

theorem tag_more (k : Nat) (xs : Word) : bars k ++ true::xs = bars (k+1) ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) ih

theorem tag_missing (k j : Nat) (xs : Word) : bars k ≠ unary j xs := by
  induction k generalizing j with
  | zero => cases j <;> simp [bars,unary]
  | succ k ih => cases j <;> simp [bars,unary,ih]

theorem no_end (m n k : Nat) : ¬ Forest m (n+1) (bars k ++ []) := by
  rw [List.append_nil]
  rintro ⟨f,ys,e,_⟩
  cases f <;> rw [write] at e <;> exact tag_missing _ _ _ e

theorem too_long (m n : Nat) (xs : Word) : ¬ Forest m (n+1) (bars 6 ++ xs) := by
  rintro ⟨f,ys,e,_⟩
  cases f <;> simp [bars,write,unary] at e

variable {I : Type}

def adjust (op : Op) : Cmd (R I) := .act fun _ i => match i with
  | .clock => op
  | _ => .keep

def fail : Cmd (R I) := .act fun _ i => match i with
  | .ans => .push true
  | _ => .keep

def body : Nat → Cmd (R I)
  | 0 => .seq (adjust .pop) (field false)
  | 1 => adjust .keep
  | 2 => adjust (.push true)
  | 3 => field true
  | 4 => adjust .keep
  | 5 => adjust (.push true)
  | _ + 6 => fail

def tree : Nat → Cmd (R I)
  | 0 => fail
  | k+1 => .branch Sweep.source
      (.branch Sweep.marker (.seq marker (tree k)) (.seq marker (body (5-k)))) fail

def One (p : Cmd (R I)) (m n : Nat) (xs h : Word) (P : Prop) (time : Nat) :=
  ∃ ys g d b, Within p (ready I m (n+1) xs h false) (ready I m d ys g b) time ∧
    shifted xs h ys g ∧ ys.length ≤ xs.length ∧ d ≤ n+2 ∧
    (b = false ∧ Forest m d ys ↔ P)

variable (I : Type) (m n : Nat) (xs h : Word)

theorem failed :
    Exec fail (ready I m (n+1) xs h false) (ready I m (n+1) xs h true) 1 := by
  apply act_eq; intro i; cases i <;> rfl

theorem adjusted (op : Op) (k : Nat) (he : edit op (bars (n+1)) = bars k) :
    Exec (adjust op) (ready I m (n+1) xs h false) (ready I m k xs h false) 1 := by
  apply act_eq; intro i; cases i <;> first | rfl | exact he

theorem body_run (tag : Nat) :
    One (I:=I) (body tag) m n xs h (Body m n tag xs) (16*xs.length+18*m+30) := by
  match tag with
  | 0 =>
    obtain ⟨ys,g,b,a,u,w,r⟩ := field_run I m n xs h false
    refine ⟨ys,g,n,b,((adjusted I m n xs h .pop n rfl).within.seq a).weaken
      (by omega),u,w,by omega,?_⟩
    simpa [Body] using r (Forest m n)
  | 3 =>
    obtain ⟨ys,g,b,a,u,w,r⟩ := field_run I m (n+1) xs h true
    refine ⟨ys,g,n+1,b,a.weaken (by omega),u,w,by omega,?_⟩
    simpa [Body] using r (Forest m (n+1))
  | 1 | 4 =>
    exact ⟨xs,h,n+1,false,(adjusted I m n xs h .keep (n+1) rfl).within.weaken (by omega),
      rfl,Nat.le_refl _,by omega,by simp [Body]⟩
  | 2 | 5 =>
    exact ⟨xs,h,n+2,false,(adjusted I m n xs h (.push true) (n+2) rfl).within.weaken
      (by omega),rfl,Nat.le_refl _,by omega,by simp [Body]⟩
  | _+6 =>
    exact ⟨xs,h,n+1,true,(failed I m n xs h).within.weaken (by omega),rfl,Nat.le_refl _,
      by omega,by simp [Body]⟩


theorem taken (x : Bool) :
    Exec marker (ready I m (n+1) (x::xs) h false)
      (ready I m (n+1) xs (x::h) false) 1 := by
  apply act_eq; intro i; cases i <;> rfl

theorem tree_run (k t : Nat) (hk : k+t=6) :
    ∃ ys g d b, Within (tree k) (ready I m (n+1) xs h false)
      (ready I m d ys g b) (16*xs.length+18*m+32) ∧
      shifted xs h ys g ∧ ys.length ≤ xs.length ∧ (b = false → ys.length < xs.length) ∧
      d ≤ n+2 ∧ (b = false ∧ Forest m d ys ↔ Forest m (n+1) (bars t ++ xs)) := by
  induction k generalizing t xs h with
  | zero =>
    have ht : t=6 := by omega
    subst t
    exact ⟨xs,h,n+1,true,(failed I m n xs h).within.weaken (by omega),rfl,
      Nat.le_refl _,by simp,by omega,by simp [too_long]⟩
  | succ k ih =>
    rw [tree]
    cases xs with
    | nil =>
      refine ⟨[],h,n+1,true,?_,rfl,Nat.le_refl _,by simp,by omega,by rw [iff_false_intro (no_end m n t)];simp⟩
      refine Within.weaken (k:=2) ?_ (by omega)
      exact ⟨_,.no rfl (failed ..),Nat.le_refl _⟩
    | cons x xs =>
      cases x with
      | false =>
        rw [tag_stop,grammar,show 5-k=t by omega]
        obtain ⟨ys,g,d,b,w,a,u,l,v⟩ := body_run I m n xs (false::h) t
        refine ⟨ys,g,d,b,?_,(consumed ..).trans a,by simp only [List.length_cons];omega,
          by simp only [List.length_cons];omega,l,v⟩
        obtain ⟨_,e,r⟩ := w
        exact ⟨_,.yes rfl (.no rfl (.seq (taken ..) e)),by simp only [List.length_cons];omega⟩
      | true =>
        rw [tag_more]
        obtain ⟨ys,g,d,b,w,a,u,_,l,v⟩ := ih xs (true::h) (t+1) (by omega)
        refine ⟨ys,g,d,b,?_,(consumed ..).trans a,by simp only [List.length_cons];omega,
          by simp only [List.length_cons];omega,l,v⟩
        obtain ⟨_,e,r⟩ := w
        exact ⟨_,.yes rfl (.yes rfl (.seq (taken ..) e)),by simp only [List.length_cons];omega⟩

def active {I : Type} : Test (R I) := fun v => (v .clock).isSome && (v .ans).isNone

def scan {I : Type} : Cmd (R I) := .loop active (tree 6)

def good (n : Nat) (xs : Word) (b : Bool) := b = false ∧ n = 0 ∧ xs = []

theorem scan_run (N : Nat) (le : xs.length ≤ N) :
    ∃ ys g d b, Within scan (ready I m n xs h false)
      (ready I m d ys g b) ((xs.length+1)*(16*N+18*m+33)+1) ∧
      shifted xs h ys g ∧ d ≤ n+xs.length+1 ∧
      (good d ys b ↔ Forest m n xs) := by
  suffices ∀ L : Nat, xs.length = L →
      ∃ ys g d b, Within scan (ready I m n xs h false)
        (ready I m d ys g b) ((xs.length+1)*(16*N+18*m+33)+1) ∧
        shifted xs h ys g ∧ d ≤ n+xs.length+1 ∧
        (good d ys b ↔ Forest m n xs) from this _ rfl
  intro L
  induction L using Nat.strongInductionOn generalizing n xs h with
  | ind L ih =>
    intro e
    cases n with
    | zero =>
      refine ⟨xs,h,0,false,?_,rfl,by omega,by simp [good,Forest]⟩
      exact ⟨_,.done rfl,Nat.le_add_left _ _⟩
    | succ n =>
      obtain ⟨ys,g,d,b,z,a,u,r,l,v⟩ := tree_run I m n xs h 6 0 rfl
      change b = false ∧ Forest m d ys ↔ Forest m (n+1) xs at v
      obtain ⟨k,w,wc⟩ := z
      cases b with
      | true =>
        refine ⟨ys,g,d,true,?_,a,by omega,by rw [← v];simp [good]⟩
        refine ⟨_,.more rfl w (.done (by cases d <;> rfl)),?_⟩
        rw [Nat.succ_mul];have z := Nat.zero_le (xs.length*(16*N+18*m+33));omega
      | false =>
        have j := r rfl
        obtain ⟨zs,rh,d',b',z',a',l',v'⟩ :=
          ih ys.length (by omega) d ys g (by omega) rfl
        refine ⟨zs,rh,d',b',?_,a.trans a',by omega,by rw [← v,v'];simp⟩
        obtain ⟨t,w',wc'⟩ := z'
        refine ⟨_,.more rfl w w',?_⟩
        have p := Nat.mul_le_mul_right (16*N+18*m+33) (show ys.length+1 ≤ xs.length from j)
        rw [Nat.succ_mul];omega

end Foundations.Machine.Front

