import MachineKeys
set_option autoImplicit false

namespace Foundations.Machine.Sweep
open Tableau Meter
open Fetch (act_eq field save)
variable {A I : Type}

inductive Reg (I : Type) where
  | clock | old | src | hist | tmp | dst | query | ans
  | aux (i : I)
  deriving DecidableEq

instance regs [Enum I] : Enum (Reg I) where
  vals := .clock::.old::.src::.hist::.tmp::.dst::.query::.ans::Enum.vals.map Reg.aux
  all r := by
    cases r with
    | aux i =>
      have h : Reg.aux i ∈ Enum.vals.map Reg.aux := List.mem_map.mpr ⟨i,Enum.all i,rfl⟩
      simp [h,Enum.all]
    | _ => simp

def mem (u : Data I) (c l s h t d q a : Word) : Data (Reg I)
  | .clock => c
  | .old => l
  | .src => s
  | .hist => h
  | .tmp => t
  | .dst => d
  | .query => q
  | .ans => a
  | .aux i => u i

def pack (key : A → Word) : List A → Word
  | [] => []
  | x::xs => field (key x) ++ pack key xs

def source (v : View (Reg I)) : Bool := (v .src).isSome
def marker (v : View (Reg I)) : Bool := decide (v .src = some true)
def yes (v : View (Reg I)) : Bool := decide (v .ans = some true)

def take (payload : Bool) : Ops (Reg I) := fun v i => match i with
  | .src => .pop
  | .hist => save (v .src)
  | .tmp => if payload then save (v .src) else .keep
  | _ => .keep

def readKey : Cmd (Reg I) := .loop marker (.seq (.act (take false)) (.act (take true)))

def toQuery : Cmd (Reg I) := .loop (fun v => (v .tmp).isSome) (.act fun v i =>
  match i with
  | .tmp => .pop
  | .query => save (v .tmp)
  | _ => .keep)

def next : Cmd (Reg I) := .seq readKey (.seq (.act (take false)) toQuery)

def send : Cmd (Reg I) := .loop (fun v => (v .query).isSome) (.seq
  (.act (fun v i => match i with
    | .dst => if yes v then .push true else .keep
    | _ => .keep))
  (.act (fun v i => match i with
    | .query => .pop
    | .dst => if yes v then save (v .query) else .keep
    | _ => .keep)))

def endKey : Cmd (Reg I) := .act fun v i => match i with
  | .ans => .pop
  | .dst => if yes v then .push false else .keep
  | _ => .keep

def forward (p : Cmd (Reg I)) : Cmd (Reg I) :=
  .loop source (.seq next (.seq p (.seq send endKey)))

def restore (initial : Bool) : Cmd (Reg I) :=
  .loop (fun v => (v .hist).isSome) (.act fun v i => match i with
  | .hist => .pop
  | .src => save (v .hist)
  | .old => if initial then save (v .hist) else .keep
  | _ => .keep)

def clear : Cmd (Reg I) := .loop (fun v => (v .old).isSome)
  (.act fun _ i => match i with | .old => .pop | _ => .keep)

def swap : Cmd (Reg I) := .loop (fun v => (v .dst).isSome)
  (.act fun v i => match i with
    | .dst => .pop
    | .old => save (v .dst)
    | _ => .keep)

def sieve (p : Cmd (Reg I)) : Cmd (Reg I) :=
  .seq (forward p) (.seq (restore false) (.seq clear swap))

def tick : Cmd (Reg I) := .act fun _ i => match i with
  | .clock => .pop
  | _ => .keep

def cycle (p : Cmd (Reg I)) : Cmd (Reg I) :=
  .loop (fun v => (v .clock).isSome) (.seq tick (sieve p))

variable (u : Data I) (c l s h t d q a : Word)

theorem skip (x : Bool) :
    Exec (.act (take false)) (mem u c l (x::s) h t d q a) (mem u c l s (x::h) t d q a) 1 := by
  apply act_eq;intro i;cases i <;> rfl

theorem grab (x : Bool) :
    Exec (.act (take true)) (mem u c l (x::s) h t d q a) (mem u c l s (x::h) (x::t) d q a) 1 := by
  apply act_eq;intro i;cases i <;> rfl

theorem read_key (k : Word) :
    Exec readKey (mem u c l (field k ++ s) h t d [] [])
      (mem u c l (false::s) (((field k).reverse ++ h).drop 1) (k.reverse ++ t) d [] [])
      (4*k.length+1) := by
  induction k generalizing h t with
  | nil => exact .done rfl
  | cons x k ih =>
    have rev : ((field (x::k)).reverse ++ h).drop 1 =
        ((field k).reverse ++ x::true::h).drop 1 := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [rev,List.reverse_cons,List.append_assoc,List.length_cons,
      show 4*k.length.succ+1 = 3+(4*k.length+1)+1 by omega]
    exact .more rfl (.seq (skip ..) (grab ..)) (ih (x::true::h) (x::t))

theorem to_query :
    Exec toQuery (mem u c l s h t d q []) (mem u c l s h [] d (t.reverse ++ q) [])
      (2*t.length+1) := by
  induction t generalizing q with
  | nil => exact .done rfl
  | cons x t ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*t.length.succ+1=1+(2*t.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::q))
    apply act_eq;intro i;cases i <;> rfl

theorem next_key (k : Word) :
    Exec next (mem u c l (field k ++ s) h [] d [] [])
      (mem u c l s ((field k).reverse ++ h) [] d k []) (6*k.length+5) := by
  have x := read_key u c l s h [] d k
  rw [List.append_nil] at x
  have z := to_query u c l s ((field k).reverse ++ h) k.reverse d []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at z
  have w := skip u c l s (((field k).reverse ++ h).drop 1) k.reverse d [] [] false
  rw [Fetch.mark_back] at w
  rw [show 6*k.length+5 = (4*k.length+1)+(1+(2*k.length+1)+1)+1 by omega]
  exact .seq x (.seq w z)

def emit (k d : Word) (b : Bool) : Word :=
  if b then ((field k).reverse ++ d).drop 1 else d

theorem sent (k : Word) (b : Bool) :
    Exec send (mem u c l s h [] d k [b]) (mem u c l s h [] (emit k d b) [] [b])
      (4*k.length+1) := by
  induction k generalizing d with
  | nil => cases b <;> exact .done rfl
  | cons x k ih =>
    rw [List.length_cons,show 4*k.length.succ+1=3+(4*k.length+1)+1 by omega]
    cases b with
    | false =>
      refine .more rfl (.seq (n:=1) (m:=1) (u := mem u c l s h [] d (x::k) [false]) ?_ ?_) (ih d)
      all_goals apply act_eq;intro i;cases i <;> rfl
    | true =>
      have z : emit (x::k) d true = emit k (x::true::d) true := by
        simp [emit,field,List.reverse_cons,List.append_assoc]
      rw [z]
      refine .more rfl (.seq (n:=1) (m:=1) (u := mem u c l s h [] (true::d) (x::k) [true]) ?_ ?_)
        (ih (x::true::d))
      all_goals apply act_eq;intro i;cases i <;> rfl

theorem sent_key (k : Word) (b : Bool) :
    Exec (.seq send endKey) (mem u c l s h [] d k [b])
      (mem u c l s h [] (if b then (field k).reverse ++ d else d) [] []) (4*k.length+3) := by
  refine .seq (m:=1) (sent u c l s h d k b) ?_
  cases b with
  | false => apply act_eq;intro i;cases i <;> rfl
  | true =>
    have h := Fetch.mark_back k d
    apply act_eq;intro i;cases i <;> first | rfl | exact h

theorem restored (b : Bool) :
    Exec (restore b) (mem u c l s h [] d [] [])
      (mem u c (if b then h.reverse ++ l else l) (h.reverse ++ s) [] [] d [] [])
      (2*h.length+1) := by
  induction h generalizing s l with
  | nil => cases b <;> exact .done rfl
  | cons x h ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      List.length_cons,show 2*h.length.succ+1=1+(2*h.length+1)+1 by omega]
    cases b with
    | false =>
      refine .more rfl ?_ (ih l (x::s))
      apply act_eq;intro i;cases i <;> rfl
    | true =>
      refine .more rfl ?_ (ih (x::l) (x::s))
      apply act_eq;intro i;cases i <;> rfl

theorem cleared :
    Exec clear (mem u c l s [] [] d [] []) (mem u c [] s [] [] d [] []) (2*l.length+1) := by
  induction l with
  | nil => exact .done rfl
  | cons x l ih =>
    rw [List.length_cons,show 2*l.length.succ+1=1+(2*l.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq;intro i;cases i <;> rfl

theorem swapped :
    Exec swap (mem u c l s [] [] d [] []) (mem u c (d.reverse ++ l) s [] [] [] [] [])
      (2*d.length+1) := by
  induction d generalizing l with
  | nil => exact .done rfl
  | cons x d ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*d.length.succ+1=1+(2*d.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::l))
    apply act_eq;intro i;cases i <;> rfl

def countKey : Cmd (Reg I) := .loop marker (.seq (.act (take false)) (.act (take false)))

def bar : Cmd (Reg I) := .act fun v i => match i with
  | .clock => .push true
  | .src => .pop
  | .hist => save (v .src)
  | _ => .keep

def countAll : Cmd (Reg I) := .loop source (.seq countKey bar)

def seed : Cmd (Reg I) := .seq countAll (restore true)

def marks : Nat → Word
  | 0 => []
  | n+1 => true::marks n

theorem counted_key (k : Word) :
    Exec countKey (mem u c [] (field k ++ s) h [] [] [] [])
      (mem u c [] (false::s) (((field k).reverse ++ h).drop 1) [] [] [] []) (4*k.length+1) := by
  induction k generalizing h with
  | nil => exact .done rfl
  | cons x k ih =>
    have rev : ((field (x::k)).reverse ++ h).drop 1 =
        ((field k).reverse ++ x::true::h).drop 1 := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [rev,List.length_cons,show 4*k.length.succ+1 = 3+(4*k.length+1)+1 by omega]
    exact .more rfl (.seq (skip ..) (skip ..)) (ih (x::true::h))

theorem barred (k : Word) :
    Exec (.seq countKey bar) (mem u c [] (field k ++ s) h [] [] [] [])
      (mem u (true::c) [] s ((field k).reverse ++ h) [] [] [] []) (4*k.length+3) := by
  refine .seq (m:=1) (counted_key ..) ?_
  apply act_eq
  intro i
  cases i <;> first | rfl | exact Fetch.mark_back _ _

variable (key : A → Word)

theorem counted (xs : List A) (n : Nat) :
    Within countAll (mem u (marks n) [] (pack key xs) h [] [] [] [])
      (mem u (marks (n+xs.length)) [] [] ((pack key xs).reverse ++ h) [] [] [] [])
      (4*(pack key xs).length+1) := by
  induction xs generalizing h n with
  | nil => exact ⟨1,.done rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨m,a,b⟩ := ih ((field (key x)).reverse ++ h) (n+1)
    rw [pack,List.reverse_append,List.append_assoc,List.length_cons,List.length_append,
      Fetch.width,show n+xs.length.succ=n+1+xs.length by omega]
    exact ⟨_,.more (Fetch.nonempty _ _) (barred ..) a,by omega⟩

def loaded (xs ys : List A) (n : Nat) : Data (Reg I) :=
  mem u (marks n) (pack key ys) (pack key xs) [] [] [] [] []

theorem seeded (xs : List A) :
    Within seed (loaded u key xs [] 0) (loaded u key xs xs xs.length)
      (6*(pack key xs).length+3) := by
  obtain ⟨m,a,b⟩ := counted u [] key xs 0
  rw [Nat.zero_add,List.append_nil] at a
  have z := restored u (marks xs.length) [] [] (pack key xs).reverse [] true
  simp only [if_true,List.reverse_reverse,List.append_nil,List.length_reverse] at z
  exact ⟨_,.seq a z,by omega⟩

/-- The program takes the item in the query register, returns one bit, and
    preserves the caller's words. All work tapes and their final contents are
    explicit. The bound may depend on the charged cost of this very item. -/
def Tests (p : Cmd (Reg I)) (l : Word) (f : A → Meter.Bit) (F : Nat) : Prop :=
  ∀ x c s h d, Within p (mem u c l s h [] d (key x) [])
    (mem u c l s h [] d (key x) [(f x).1]) (F*((f x).2+1))

variable {p : Cmd (Reg I)} {f : A → Meter.Bit} {F : Nat}

theorem packed_keep (xs : List A) :
    (pack key (Meter.keep f xs).1).length ≤ (pack key xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [Meter.keep,pack,List.length_append]
    split <;> (try simp only [pack,List.length_append]) <;> omega

theorem forward_run (hp : Tests u key p l f F) (xs : List A) :
    Within (forward p) (mem u c l (pack key xs) h [] d [] [])
      (mem u c l [] ((pack key xs).reverse ++ h) [] ((pack key (Meter.keep f xs).1).reverse ++ d) [] [])
      (11*(pack key xs).length + F*(Meter.keep f xs).2 + 1) := by
  induction xs generalizing h d with
  | nil => exact ⟨1,.done rfl,Nat.le_add_left _ _⟩
  | cons x xs ih =>
    let h' := (field (key x)).reverse ++ h
    let d' := if (f x).1 then (field (key x)).reverse ++ d else d
    obtain ⟨n,hx,bx⟩ := hp x c (pack key xs) h' d
    obtain ⟨m,hs,bs⟩ := ih h' d'
    have z := Exec.seq (next_key u c l (pack key xs) h d (key x))
      (Exec.seq hx (sent_key u c l (pack key xs) h' d (key x) (f x).1))
    have o : (pack key (Meter.keep f (x::xs)).1).reverse ++ d =
        (pack key (Meter.keep f xs).1).reverse ++ d' := by
      simp only [Meter.keep,d']
      split <;> simp only [pack,List.reverse_append,List.append_assoc]
    rw [o,pack,List.length_append,Fetch.width,List.reverse_append,List.append_assoc]
    refine ⟨_,.more (Fetch.nonempty _ _) z hs,?_⟩
    simp only [Meter.keep,Nat.mul_add] at *
    omega

theorem sieve_run (hp : Tests u key p l f F) (xs : List A) :
    Within (sieve p) (mem u c l (pack key xs) [] [] [] [] [])
      (mem u c (pack key (Meter.keep f xs).1) (pack key xs) [] [] [] [] [])
      (15*(pack key xs).length+2*l.length+F*(Meter.keep f xs).2+7) := by
  obtain ⟨m,e,b⟩ := forward_run u c l [] [] key hp xs
  simp only [List.append_nil] at e
  let w := pack key xs
  let r := pack key (Meter.keep f xs).1
  have a := restored u c l [] w.reverse r.reverse false
  have v := cleared u c l w r.reverse
  have z := swapped u c [] w r.reverse
  simp only [Bool.false_eq_true,if_false,List.reverse_reverse,List.append_nil,List.length_reverse] at a z
  have g := packed_keep (f:=f) key xs
  refine ⟨_,.seq e (.seq a (.seq v z)),?_⟩
  dsimp only [w,r]
  omega

end Foundations.Machine.Sweep
