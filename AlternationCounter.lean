import AlternationBits
set_option autoImplicit false
namespace Foundations.Alternation
open TurnOrder.Challenge Tape Tableau

/-- A fixed controller can test zero, add or subtract one, and scroll the
    input track. It sees the symbol at the origin only in the final test. -/
structure Command (R : Type) where
  state : R
  clock : Direction := .stay
  pos : Direction := .stay
  scroll : Bool := false

structure Control (R A : Type) where
  start : R
  blank : A
  final : R → A → Bool
  universal : R → Bool
  command : R → Bool → Bool → Bool → Command R

structure Reg (R : Type) where
  state : R
  clock : Nat
  pos : Nat
  off : Nat

variable {R A S : Type} {r : Nat}

def applyCmd (u : Reg R) (d : Command R) : Reg R :=
  ⟨d.state,shift u.clock d.clock,shift u.pos d.pos,if d.scroll then u.off+1 else u.off⟩

def read (x : List A) (blank : A) (j : Nat) : A := (x.get? j).getD blank

structure Lane (R A : Type) where
  state : R
  clock : Bool
  pos : Bool
  input : A
  deriving DecidableEq

structure Scan (R A : Type) where
  seen : Option (R × A)
  zt : Bool
  ot : Bool
  zp : Bool
  op : Bool
  deriving DecidableEq

instance laneEnum [Enum R] [Enum A] : Enum (Lane R A) where
  vals := (Enum.vals (A:=R × Bool × Bool × A)).map fun (s,t,j,a) => ⟨s,t,j,a⟩
  all l := List.mem_map.mpr ⟨(l.state,l.clock,l.pos,l.input),Enum.all _,rfl⟩

instance scanEnum [Enum R] [Enum A] : Enum (Scan R A) where
  vals := (Enum.vals (A:=Option (R × A) × Bool × Bool × Bool × Bool)).map
    fun (s,a,b,c,d) => ⟨s,a,b,c,d⟩
  all l := List.mem_map.mpr ⟨(l.seen,l.zt,l.ot,l.zp,l.op),Enum.all _,rfl⟩

namespace Scan

def empty : Scan R A := ⟨none,true,true,true,true⟩

def push (s : Scan R A) (l : Lane R A) : Scan R A :=
  ⟨some (s.seen.getD (l.state,l.input)),s.zt && !l.clock,s.ot && l.clock,
    s.zp && !l.pos,s.op && l.pos⟩

def Good (s : Scan R A) (u : Reg R) (a k : Nat) :=
  (s.zt=true ↔ block u.clock a k false) ∧
  (s.ot=true ↔ block u.clock a k true) ∧
  (s.zp=true ↔ block u.pos a k false) ∧
  (s.op=true ↔ block u.pos a k true)

theorem empty_good (u : Reg R) (a : Nat) : (empty : Scan R A).Good u a 0 := by
  simp only [Good,empty,block_zero,true_iff,and_self]

theorem push_last (u : Reg R) (k : Nat) (a : A) (s : Scan R A) (h : s.Good u 0 k) :
    (s.push ⟨u.state,digit u.clock k,digit u.pos k,a⟩).Good u 0 (k+1) := by
  simp only [Good,push,Bool.and_eq_true,Bool.not_eq_true',block_last,h.1,h.2.1,h.2.2.1,h.2.2.2,
    and_self,iff_self]

theorem push_first (u : Reg R) (i k : Nat) (a : A) (s : Scan R A)
    (h : s.Good u (i+1) k) :
    (s.push ⟨u.state,digit u.clock i,digit u.pos i,a⟩).Good u i (k+1) := by
  simp only [Good,push,Bool.and_eq_true,Bool.not_eq_true',block_first,h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨and_comm,and_comm,and_comm,and_comm⟩

end Scan

namespace Control

variable (C : Control R A) (x : List A)

def abstractStep (u : Reg R) (b : Bool) : Reg R :=
  applyCmd u (C.command u.state (decide (u.clock=0)) (decide (u.pos=0)) b)

def abstractGame (limit : Nat) : Alternating (Reg R) where
  start := ⟨C.start,limit,0,0⟩
  final u := C.final u.state (read x C.blank u.off) = true
  universal u := C.universal u.state
  next := C.abstractStep

def initialLane (a : A) : Lane R A := ⟨C.start,true,false,a⟩

def update (l : Scan R A) (c : Lane R A) (a : Option (Lane R A)) (h : Scan R A)
    (b : Bool) : Lane R A :=
  let tz := l.zt && (!c.clock && h.zt)
  let pz := l.zp && (!c.pos && h.zp)
  let d := C.command c.state tz pz b
  ⟨d.state,adjust c.clock l.zt l.ot tz d.clock,adjust c.pos l.zp l.op pz d.pos,
    if d.scroll then (a.map Lane.input).getD C.blank else c.input⟩

def compile : Tape.Rule (Lane R A) (Scan R A) where
  blank := C.initialLane C.blank
  beginLeft := .empty
  beginRight := .empty
  pushLeft := Scan.push
  pushRight := fun l s => s.push l
  final := fun s => match s.seen with | some (q,a) => C.final q a | none => false
  universal := fun s => match s.seen with | some (q,_) => C.universal q | none => false
  next := fun l _ c a h b => C.update l c a h b

def physical (r : Nat) := C.compile.game (x.map C.initialLane) r

def pack (r : Nat) (u : Reg R) : Row (Lane R A) r :=
  fun i => ⟨u.state,digit u.clock i.val,digit u.pos i.val,read x C.blank (i.val + u.off)⟩

theorem pack_col (u : Reg R) (n : Nat) (hn : n < 2^r) :
    C.pack x r u (Grid.col r n) =
      ⟨u.state,digit u.clock n,digit u.pos n,read x C.blank (n + u.off)⟩ := by
  simp [pack,Grid.col,Nat.mod_eq_of_lt hn]

theorem prefix_good (u : Reg R) (n : Nat) (hn : n ≤ 2^r) :
    (C.compile.prefix (C.pack x r u) n).Good u 0 n := by
  induction n with
  | zero => exact Scan.empty_good u 0
  | succ n ih =>
    rw [Tape.Rule.prefix,pack_col C x u n hn]
    exact Scan.push_last u n _ _ (ih (Nat.le_of_lt hn))

theorem prefix_seen (u : Reg R) (n : Nat) :
    (C.compile.prefix (C.pack x r u) (n+1)).seen =
      some (u.state,read x C.blank u.off) := by
  induction n with
  | zero =>
    rw [Tape.Rule.prefix,pack_col C x u 0 (Nat.two_pow_pos _)]
    simp [Tape.Rule.prefix,compile,Scan.push,Scan.empty]
  | succ n ih =>
    rw [Tape.Rule.prefix]
    change some ((C.compile.prefix (C.pack x r u) (n+1)).seen.getD _) = _
    rw [ih]
    rfl

theorem scanned (u : Reg R) :
    (C.compile.prefix (C.pack x r u) (2^r)).seen = some (u.state,read x C.blank u.off) := by
  have h := C.prefix_seen (r:=r) x u (2^r-1)
  rwa [Nat.sub_add_cancel (Nat.two_pow_pos r)] at h

theorem suffix_good (u : Reg R) (n : Nat) (hn : n ≤ 2^r) :
    (C.compile.suffix (C.pack x r u) n).Good u (2^r-n) n := by
  induction n with
  | zero => exact Scan.empty_good u _
  | succ n ih =>
    rw [Tape.Rule.suffix,pack_col C x u _ (by omega),show 2^r-(n+1)=2^r-1-n by omega]
    have prev := ih (by omega)
    rw [show 2^r-n=2^r-1-n+1 by omega] at prev
    exact Scan.push_first u _ n _ _ prev

theorem right_input (hx : x.length ≤ 2^r) (u : Reg R) (j : Fin (2^r)) :
    ((right (C.pack x r u) j).map Lane.input).getD C.blank =
      read x C.blank (j.val+(u.off+1)) := by
  unfold right
  split
  · simp [pack,show j.val+1+u.off=j.val+(u.off+1) by omega]
  · rw [read,List.get?_eq_none.mpr (by omega)]
    rfl

theorem step_eq (hx : x.length ≤ 2^r) (u : Reg R)
    (ht : u.clock < 2^(2^r)) (hp : u.pos < 2^(2^r)) (b : Bool) :
    C.compile.step (C.pack x r u) b = C.pack x r (C.abstractStep u b) := by
  funext j
  let l := C.compile.prefix (C.pack x r u) j.val
  let h := C.compile.suffix (C.pack x r u) (2^r-1-j.val)
  have L : l.Good u 0 j.val := C.prefix_good x u _ (Nat.le_of_lt j.isLt)
  have H : h.Good u (j.val+1) (2^r-1-j.val) := by
    have H := C.suffix_good (r:=r) x u (2^r-1-j.val) (by omega)
    rw [show 2^r-(2^r-1-j.val)=j.val+1 by omega] at H
    exact H
  have tz : (l.zt && (!digit u.clock j.val && h.zt)) = decide (u.clock=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',L.1,H.1,decide_eq_true_eq,block_all ht j.isLt]
  have pz : (l.zp && (!digit u.pos j.val && h.zp)) = decide (u.pos=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',L.2.2.1,H.2.2.1,decide_eq_true_eq,
      block_all hp j.isLt]
  change C.update l ⟨u.state,digit u.clock j.val,digit u.pos j.val,read x C.blank (j.val+u.off)⟩
    (right (C.pack x r u) j) h b = _
  simp only [update,tz,pz,right_input C x hx]
  have tt := adjust_digit u.clock j.val (decide (u.clock=0)) l.zt l.ot
    (by simp) L.1 L.2.1
  have pp := adjust_digit u.pos j.val (decide (u.pos=0)) l.zp l.op
    (by simp) L.2.2.1 L.2.2.2
  rw [tt,pp]
  simp only [pack,abstractStep,applyCmd]
  split <;> rfl

def horizon (r : Nat) := 2^(2^r)-1

theorem start_eq (r : Nat) :
    (C.physical x r).start =
      C.pack x r (C.abstractGame x (horizon r)).start := by
  funext j
  simp only [physical,Tape.Rule.game,Tape.Rule.start,abstractGame,pack,horizon,
    top_digit j.isLt,bottom_digit,Nat.add_zero,List.get?_map,read]
  cases x.get? j.val <;> rfl

theorem final_eq (u : Reg R) :
    (C.physical x r).final (C.pack x r u) ↔
      (C.abstractGame x (horizon r)).final u := by
  let s := C.compile.prefix (C.pack x r u) (2^r)
  change (match s.seen with | some (q,a) => C.final q a | none => false) = true ↔ _
  have e : s.seen=some (u.state,read x C.blank u.off) := C.scanned x u
  rw [e]
  rfl

theorem universal_eq (u : Reg R) :
    (C.physical x r).universal (C.pack x r u) = C.universal u.state := by
  let s := C.compile.prefix (C.pack x r u) (2^r)
  change (match s.seen with | some (q,_) => C.universal q | none => false) = _
  have e : s.seen=some (u.state,read x C.blank u.off) := C.scanned x u
  rw [e]

end Control

/-- The refinement only needs an invariant on reachable configurations.
    No inverse is required on arbitrary, malformed physical rows. -/
theorem refine_accept (M : Alternating R) (N : Alternating S)
    (pack : R → S) (ok : R → Prop)
    (goal : ∀ u, N.final (pack u) ↔ M.final u)
    (mode : ∀ u, N.universal (pack u) = M.universal u)
    (move : ∀ u, ok u → ∀ b, N.next (pack u) b = pack (M.next u b))
    (closed : ∀ u, ok u → ∀ b, ok (M.next u b))
    (u : R) (hu : ok u) : M.Accept u ↔ N.Accept (pack u) := by
  constructor
  · intro a
    induction a with
    | done f => exact .done ((goal _).mpr f)
    | someBranch h b _ ih =>
      exact .someBranch ((mode _).trans h) b (by rw [move _ hu];exact ih (closed _ hu b))
    | bothBranches h _ ih =>
      exact .bothBranches ((mode _).trans h) (fun b => by rw [move _ hu];exact ih b (closed _ hu b))
  · intro a
    generalize eq : pack u = v at a
    induction a generalizing u with
    | done f => exact .done ((goal u).mp (eq.symm ▸ f))
    | someBranch h b _ ih =>
      subst_vars
      exact .someBranch ((mode _).symm.trans h) b (ih _ (closed _ hu b) (move _ hu b).symm)
    | bothBranches h _ ih =>
      subst_vars
      exact .bothBranches ((mode _).symm.trans h)
        (fun b => ih b _ (closed _ hu b) (move _ hu b).symm)

namespace Control
variable (C : Control R A) (x : List A)

def Nonexpanding := ∀ (u : Reg R) (b : Bool),
  (C.abstractStep u b).clock + (C.abstractStep u b).pos ≤ u.clock + u.pos

theorem physical_iff (h : C.Nonexpanding) (hx : x.length ≤ 2^r) :
    (C.abstractGame x (horizon r)).Accept (C.abstractGame x (horizon r)).start ↔
    (C.physical x r).Accept (C.physical x r).start := by
  rw [start_eq]
  apply refine_accept _ _ _ (fun u => u.clock+u.pos < 2^(2^r))
    (C.final_eq x) (C.universal_eq x)
  · intro u e b
    exact C.step_eq x hx u (by omega) (by omega) b
  · intro u e b
    exact Nat.lt_of_le_of_lt (h u b) e
  · change horizon r + 0 < 2^(2^r)
    have p := Nat.two_pow_pos (2^r)
    unfold horizon
    omega

end Control
end Foundations.Alternation
