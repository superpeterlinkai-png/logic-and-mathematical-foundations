import ThreeProbeBase
/-!
# A three-box family requiring many names on one departing ray

A single occurrence of p marks a witness. Two consecutive occurrences form
the signal. Every witness keeps its whole class signal-free forever but
requires a signal in a successor class at each step. In a binary frame this
fixes the other successor. The designated history first signals at n+1.
-/
set_option autoImplicit false
namespace Foundations.ThreeProbe
open Recall Recall.BForm BinaryTree FibExt Blocks
open FibArity (possible)
variable {H : Type} {s : Slice H} {v : Val H} {h x y : H} {n k i j t : Nat}

def signal := conj (atom 0) (next (atom 0))
def pulsePath :=
  conj (atom 0) (conj (next (always (neg (atom 0))))
    (always (conj (box (neg signal)) (neg (box (next (neg signal)))))))

def clock : Nat → BForm
  | 0 => signal
  | n+1 => conj (neg signal) (next (clock n))

def demand (n : Nat) := conj (clock (n+1)) (untilF signal (possible pulsePath))

theorem clock_data (n : Nat) : scopes (clock n)=[] ∧ Encoding.depth (clock n)=0 ∧
    BitSyntax.extent (clock n)=1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    unfold BitSyntax.extent at *
    simp [clock,scopes,Encoding.depth,signal,Encoding.embed,Definitions.limit,ih]

theorem demand_shape (n : Nat) : (scopes (demand n)).length=3 ∧
    Encoding.depth (demand n)=2 ∧ BitSyntax.extent (demand n)=1 := by
  obtain ⟨a,b,c⟩ := clock_data n
  unfold BitSyntax.extent at *
  simp [demand,scopes,a,pulsePath,possible,signal,always,sometimes,truth,implies,
    Encoding.depth,b,Encoding.embed,Definitions.limit,c]

theorem clock_iff (n t : Nat) : dst s v (clock n) t h ↔
    dst s v signal (t+n) h ∧ ∀ i, i<n → ¬dst s v signal (t+i) h := by
  induction n generalizing t with
  | zero => simp [clock,Nat.not_lt_zero]
  | succ n ih =>
    rw [clock]
    change (¬dst s v signal t h ∧ dst s v (clock n) (t+1) h) ↔ _
    rw [ih,show t+1+n=t+(n+1) by omega]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨b,?_⟩
      rintro (_|i) l
      · exact a
      rw [show t+(i+1)=t+1+i by omega]
      exact c _ (by omega)
    · rintro ⟨a,b⟩
      refine ⟨b 0 (Nat.succ_pos n),a,fun i l => ?_⟩
      rw [show t+1+i=t+(i+1) by omega]
      exact b _ (by omega)

/-- The fan has countably many copies of its continuing ray. A departing
    history first shows p immediately after the departure. -/
def marks : Val Duplicates := fun _ t x =>
  match x.1 with
  | none => t=x.2
  | some j => j<t

theorem pulse (j t : Nat) :
    dst repeated marks signal t (some j,0) ↔ j<t :=
  ⟨fun e => e.1,fun e => ⟨e,Nat.lt_succ_of_lt e⟩⟩

theorem marked (i : Nat) : dst repeated marks pulsePath i (none,i) := by
  refine ⟨rfl,(glob ..).mpr ?_,(glob ..).mpr ?_⟩
  · intro t l
    change t≠i
    omega
  · intro t _
    constructor
    · rintro ⟨x,k⟩ d e
      cases x with
      | none =>
        change (t=k ∧ t+1=k) at e
        omega
      | some j =>
        have l : t≤j := (d t (Nat.le_refl _)).mp trivial
        exact Nat.not_lt_of_le l e.1
    · intro p
      exact p (some t,0) (fun _ l => ⟨fun _ => l,fun _ => trivial⟩)
        ((pulse t (t+1)).mpr (Nat.lt_succ_self _))

theorem demand_sat (n : Nat) : FibExt.Sat (demand n) := by
  refine ⟨Duplicates,repeated,marks,(some n,0),repeated_mem,(clock_iff ..).mpr ?_,
    n+1,Nat.zero_le _,(pulse ..).mpr (Nat.lt_succ_self _),?_⟩
  · simp only [Nat.zero_add,pulse]
    exact ⟨Nat.lt_succ_self _,fun i l => by omega⟩
  intro i _ l p
  exact p (none,i) (fun j b => ⟨fun _ => trivial,fun _ => show j≤n by omega⟩) (marked i)

theorem demands (e : dst s v (demand n) 0 h) :
    dst s v signal (n+1) h ∧
    ∀ i, i≤n → ∃ x, s i h x ∧ dst s v pulsePath i x := by
  have a := (clock_iff ..).mp e.1
  simp only [Nat.zero_add] at a
  obtain ⟨u,_,b,d⟩ := e.2
  have l : n+1≤u := Nat.le_of_not_lt (fun z => a.2 _ z b)
  refine ⟨a.1,fun i k => ?_⟩
  exact Classical.byContradiction fun bad => d i (Nat.zero_le _) (by omega)
    fun y w q => bad ⟨y,w,q⟩

theorem clean (e : dst s v pulsePath i x) (l : i≤t) (d : s t x y) :
    ¬dst s v signal t y := ((glob ..).mp e.2.2 t l).1 y d

/-- A marked witness and a second signal-free class already sharing a node
    must take the same successor. The required signal uses the other one. -/
theorem keep (bin : Binary s) (p : dst s v pulsePath i x) (l : i≤t)
    (u : s t x y) (d : ∀ z, s (t+1) y z → ¬dst s v signal (t+1) z) : s (t+1) x y := by
  apply Classical.byContradiction
  intro b
  apply ((glob ..).mp p.2.2 t l).2
  intro z w
  rcases (bin t x y z u w).resolve_left b with a|a
  · exact clean p (Nat.le.step l) a
  · exact d _ a

theorem follows (m : Memory s) (bin : Binary s)
    (e : dst s v (demand n) 0 h) (p : dst s v pulsePath i x) (d : s i h x)
    (l : i≤t) (k : t≤n) : s t h x := by
  induction l with
  | refl => exact d
  | @step t b ih =>
    obtain ⟨y,u,q⟩ := (demands e).2 (t+1) k
    apply (m.eqv _).symm
    exact keep bin p b ((m.eqv _).symm (ih (by omega)))
      fun _ z => clean q (Nat.le_refl _) ((m.eqv _).trans ((m.eqv _).symm u) z)

theorem departs (m : Memory s) (bin : Binary s)
    (e : dst s v (demand n) 0 h) (p : dst s v pulsePath i x)
    (d : s i h x) (l : i≤n) : Leaves s h x n :=
  ⟨follows m bin e p d l (Nat.le_refl _),
    fun z => clean p (Nat.le.step l) ((m.eqv _).symm z) (demands e).1⟩

theorem together (m : Memory s) (bin : Binary s)
    (p : dst s v pulsePath i x) (q : dst s v pulsePath j y)
    (u : s n h x) (w : s n h y) (l : i≤n) (k : j≤n) (t : Nat) : s t x y := by
  have a := (m.eqv n).trans ((m.eqv n).symm u) w
  rcases Nat.le_total t n with b|b
  · exact past m _ _ _ _ b a
  induction b with
  | refl => exact a
  | step b ih =>
    exact keep bin p (Nat.le_trans l b) ih fun _ z => clean q (Nat.le.step (Nat.le_trans k b)) z

theorem unique_mark (p : dst s v pulsePath i x) (q : dst s v pulsePath j x) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((glob ..).mp p.2.1 j l q.1)
  · exact l
  · exact False.elim ((glob ..).mp q.2.1 i l p.1)

/-- n+1 distinct histories leave after n and never separate from one another.
    No cardinal bound on the total number of departing rays is used. -/
theorem one_ray (m : Memory s) (bin : Binary s) (e : dst s v (demand n) 0 h) :
    ∃ f : Fin (n+1) → H, (∀ i, Leaves s h (f i) n) ∧
      (∀ i j t, s t (f i) (f j)) ∧ ∀ i j, f i=f j → i=j := by
  have a (i : Fin (n+1)) := (demands e).2 i.val (Nat.le_of_lt_succ i.isLt)
  let f (i : Fin (n+1)) := (a i).choose
  have d (i : Fin (n+1)) : s i.val h (f i) ∧ dst s v pulsePath i.val (f i) := (a i).choose_spec
  have g (i : Fin (n+1)) := departs m bin e (d i).2 (d i).1 (Nat.le_of_lt_succ i.isLt)
  refine ⟨f,g,fun i j => together m bin (d i).2 (d j).2 (g i).1 (g j).1
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),fun i j z => ?_⟩
  exact Fin.ext (unique_mark (d i).2 (z.symm ▸ (d j).2))

theorem fails (m : Memory s) (bin : Binary s) (b : Bound s h n k) (l : k < n+1) :
    ¬Universal s h := by
  intro a
  obtain ⟨v,e⟩ := a (demand n) (Nat.le_of_eq (demand_shape n).1) (demand_sat n)
  obtain ⟨f,d,g,r⟩ := one_ray m bin e
  obtain ⟨c,x⟩ := b
  exact Nat.not_le_of_lt l (LinearSplit.limit_of_injection (fun i => c (f i))
    (fun i j u => r i j (x _ _ (d i) (d j) (g i j) u)))

end Foundations.ThreeProbe
