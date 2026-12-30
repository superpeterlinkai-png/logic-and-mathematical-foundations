import MachineCmd
import BitSyntax
set_option autoImplicit false

namespace Foundations.Machine.Fetch
open Tableau Tableau.LocalCost Tableau.LocalCost.Storage

inductive Reg where
  | table | query | back | tmp | bad | ans
  deriving DecidableEq

instance registers : Enum Reg := ⟨[.table,.query,.back,.tmp,.bad,.ans],by
  intro r;cases r <;> simp⟩

def flag : Bool → Word
  | false => []
  | true => [true]

def slot : Cell → Word
  | none => []
  | some b => [b]

def state (w q b t : Word) (m : Bool) (a : Cell) : Data Reg
  | .table => w
  | .query => q
  | .back => b
  | .tmp => t
  | .bad => flag m
  | .ans => slot a

/-- A key uses two cells per bit, followed by a single zero.
    One value cell follows the key. The blank marks the end of the table. -/
def field : Word → Word
  | [] => [false]
  | x::xs => true::x::field xs

def encode {A : Type} (key : A → Word) : List (A × Bool) → Word
  | [] => []
  | (x,v)::xs => field (key x) ++ v::encode key xs

theorem width (k : Word) : (field k).length = 2*k.length+1 := by
  induction k <;> simp [field, *] <;> omega

theorem nonempty (k s : Word) : (field k ++ s).head?.isSome = true := by
  cases k <;> rfl

def save : Cell → Op
  | some b => .push b
  | none => .keep

def shift : Ops Reg := fun v r => match r with
  | .table => .pop
  | .back => save (v .table)
  | _ => .keep

def digit : Ops Reg := fun v r => match r with
  | .table => .pop
  | .back => save (v .table)
  | .query => .pop
  | .tmp => save (v .query)
  | .bad => if (v .bad).isNone && decide (v .table ≠ v .query) then .push true else .keep
  | .ans => .keep

def compareKey : Cmd Reg :=
  .loop (fun v => decide (v .table = some true)) (.seq (.act shift) (.act digit))

def record : Ops Reg := fun v r => match r with
  | .table => .pop
  | .back => save (v .table)
  | .bad => .pop
  | .ans => if (v .ans).isNone && (v .bad).isNone && (v .query).isNone
    then save (v .table) else .keep
  | _ => .keep

def rewindQuery : Cmd Reg := .loop (fun v => (v .tmp).isSome) (.act fun v r =>
  match r with
  | .tmp => .pop
  | .query => save (v .tmp)
  | _ => .keep)

def rewindTable : Cmd Reg := .loop (fun v => (v .back).isSome) (.act fun v r =>
  match r with
  | .back => .pop
  | .table => save (v .back)
  | _ => .keep)

def entry : Cmd Reg := .seq compareKey (.seq (.act shift) (.seq (.act record) rewindQuery))
def scan : Cmd Reg := .loop (fun v => (v .table).isSome) entry
def finish : Cmd Reg := .act fun v r =>
  if r = .ans ∧ (v .ans).isNone then .push false else .keep
def lookup : Cmd Reg := .seq scan (.seq rewindTable finish)

theorem act_eq {I : Type} {f : Ops I} {d e : Data I}
    (h : ∀ i, edit (f (view d) i) (d i) = e i) : Exec (.act f) d e 1 := by
  have u : update (f (view d)) d = e := funext h
  exact u ▸ Exec.act f d

theorem shifted (x : Bool) (w q b t : Word) (m : Bool) (a : Cell) :
    Exec (.act shift) (state (x::w) q b t m a) (state w q (x::b) t m a) 1 := by
  apply act_eq;intro i;cases i <;> rfl

theorem short (x : Bool) (w b t : Word) (m : Bool) (a : Cell) :
    Exec (.act digit) (state (x::w) [] b t m a) (state w [] (x::b) t true a) 1 := by
  apply act_eq;intro i;cases i <;> cases m <;> rfl

theorem paired (x y : Bool) (w q b t : Word) (m : Bool) (a : Cell) :
    Exec (.act digit) (state (x::w) (y::q) b t m a)
      (state w q (x::b) (y::t) (m || decide (x ≠ y)) a) 1 := by
  apply act_eq;intro i;cases i <;> cases m <;> cases x <;> cases y <;> rfl

/-- t stores the already popped part of the query, in reverse order. -/
theorem compared (k w q b t : Word) (m : Bool) (a : Cell) :
    ∃ q' t' m',
      Exec compareKey (state (field k ++ w) q b t m a)
        (state (false::w) q' ((field k).reverse ++ b |>.drop 1) t' m' a)
        (4*k.length+1) ∧
      t'.reverse ++ q' = t.reverse ++ q ∧ t'.length ≤ t.length + k.length ∧
      (m'=false ∧ q'=[] ↔ m=false ∧ k=q) := by
  induction k generalizing q b t m with
  | nil =>
    refine ⟨q,t,m,?_,rfl,by simp,by simp [eq_comm]⟩
    exact .done rfl
  | cons x k ih =>
    have rev : ((field (x::k)).reverse ++ b).drop 1 =
        ((field k).reverse ++ x::true::b).drop 1 := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [rev,List.length_cons,show 4*k.length.succ+1 = 3+(4*k.length+1)+1 by omega]
    cases q with
    | nil =>
      obtain ⟨q',t',m',h,r,l,e⟩ := ih [] (x::true::b) t true
      refine ⟨q',t',m',?_,r,by omega,?_⟩
      · exact .more rfl (.seq (shifted ..) (short ..)) h
      · simp [e]
    | cons y q =>
      obtain ⟨q',t',m',h,r,l,e⟩ := ih q (x::true::b) (y::t) (m || decide (x ≠ y))
      refine ⟨q',t',m',?_,?_,?_,?_⟩
      · exact .more rfl (.seq (shifted ..) (paired ..)) h
      · simpa [List.reverse_cons,List.append_assoc] using r
      · simp only [List.length_cons] at l;omega
      · simp [e,and_assoc]

theorem rewoundQuery (w q b t : Word) (a : Cell) :
    Exec rewindQuery (state w q b t false a) (state w (t.reverse ++ q) b [] false a)
      (2*t.length+1) := by
  induction t generalizing q with
  | nil => exact .done rfl
  | cons x t ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*t.length.succ+1=1+(2*t.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::q))
    apply act_eq;intro i;cases i <;> rfl

theorem rewoundTable (w q b : Word) (a : Cell) :
    Exec rewindTable (state w q b [] false a) (state (b.reverse ++ w) q [] [] false a)
      (2*b.length+1) := by
  induction b generalizing w with
  | nil => exact .done rfl
  | cons x b ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*b.length.succ+1=1+(2*b.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::w))
    apply act_eq;intro i;cases i <;> rfl

theorem mark_back (k b : Word) :
    false::((field k).reverse ++ b).drop 1 = (field k).reverse ++ b := by
  induction k generalizing b with
  | nil => rfl
  | cons x k ih =>
    simp only [field,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact ih (x::true::b)

def next (a : Cell) (v m : Bool) (q : Word) : Cell :=
  if a = none ∧ m = false ∧ q = [] then some v else a

theorem recorded (v : Bool) (w q b t : Word) (m : Bool) (a : Cell) :
    Exec (.act record) (state (v::w) q b t m a)
      (state w q (v::b) t false (next a v m q)) 1 := by
  apply act_eq;intro i;cases i <;> cases m <;> cases a <;> cases q <;> rfl

def found (k q : Word) (a : Cell) (v : Bool) : Cell :=
  if a = none ∧ k = q then some v else a

theorem one (k q b w : Word) (v : Bool) (a : Cell) :
    Within entry (state (field k ++ v::w) q b [] false a)
      (state w q (v::((field k).reverse ++ b)) [] false (found k q a v))
      (6*k.length+7) := by
  obtain ⟨q',t',m',h,r,l,e⟩ := compared k (v::w) q b [] false a
  have f : next a v m' q' = found k q a v := by simp [next,found,e]
  have u := Exec.seq h (Exec.seq
    (shifted false (v::w) q' (((field k).reverse ++ b).drop 1) t' m' a)
    (Exec.seq (recorded ..) (rewoundQuery ..)))
  rw [mark_back,f,r] at u
  simp only [List.length_nil] at l
  exact ⟨_,u,by omega⟩

variable {A : Type} [DecidableEq A] (key : A → Word)

def answer (a : Cell) (b : Bool) : Bool := a.getD b

theorem first_match (x y : A) (v : Bool) (a : Cell) (xs : List (A × Bool))
    (inj : ∀ x y, key x = key y ↔ x = y) :
    answer (found (key x) (key y) a v) (decode xs y) =
      answer a (decode ((x,v)::xs) y) := by
  cases a <;> simp [answer,found,inj,decode,eq_comm]
  split <;> rfl

theorem scanned (inj : ∀ x y, key x = key y ↔ x = y)
    (xs : List (A × Bool)) (y : A) (b : Word) (a : Cell) :
    ∃ u, Within scan (state (encode key xs) (key y) b [] false a)
      (state [] (key y) ((encode key xs).reverse ++ b) [] false u)
      (6*(encode key xs).length+1) ∧ u.getD false = answer a (decode xs y) := by
  induction xs generalizing b a with
  | nil => exact ⟨a,⟨1,.done rfl,Nat.le_refl 1⟩,rfl⟩
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    obtain ⟨u,⟨n,h,s⟩,e⟩ := ih (v::((field (key x)).reverse ++ b))
      (found (key x) (key y) a v)
    obtain ⟨m,g,t⟩ := one (key x) (key y) b (encode key xs) v a
    refine ⟨u,?_,e.trans (first_match key _ _ _ _ _ inj)⟩
    rw [encode,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.length_append,List.length_cons,width]
    exact ⟨_,.more (nonempty _ _) g h,by omega⟩

def start (w q : Word) : Data Reg := state w q [] [] false none
def result (w q : Word) (u : Bool) : Data Reg := state w q [] [] false (some u)

theorem finished (w q : Word) (a : Cell) :
    Exec finish (state w q [] [] false a) (result w q (a.getD false)) 1 := by
  apply act_eq;intro i;cases i <;> cases a <;> rfl

theorem correct (inj : ∀ x y, key x = key y ↔ x = y)
    (xs : List (A × Bool)) (y : A) :
    Within lookup (start (encode key xs) (key y))
      (result (encode key xs) (key y) (decode xs y)) (8*(encode key xs).length+5) := by
  obtain ⟨a,⟨n,h,s⟩,e⟩ := scanned key inj xs y [] none
  rw [List.append_nil] at h
  have w := rewoundTable [] (key y) (encode key xs).reverse a
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at w
  have g := finished (encode key xs) (key y) a
  rw [e] at g
  exact ⟨_,.seq h (.seq w g),by omega⟩

theorem simulation (inj : ∀ x y, key x = key y ↔ x = y)
    (xs : List (A × Bool)) (y : A) :
    let w := encode key xs
    iter lookup.machine.step (16*w.length+10) (Stacks.lift (lookup.entry,start w (key y))) =
      Stacks.lift (lookup.exit,result w (key y) (decode xs y)) := by
  have h := lookup.bounded (correct key inj xs y)
  rw [show 2*(8*(encode key xs).length + 5) = 16*(encode key xs).length+10 by omega] at h
  exact h

theorem length_le (xs : List (A × Bool)) {k : Nat} (h : ∀ x, (key x).length ≤ k) :
    (encode key xs).length ≤ xs.length * (2*k+2) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    rw [encode,List.length_append,width,List.length_cons,List.length_cons,Nat.succ_mul xs.length]
    have z := h x
    omega

end Foundations.Machine.Fetch
