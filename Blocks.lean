import TraceGame
set_option autoImplicit false
namespace Foundations.Blocks
open Foundations.Recall Foundations.TraceGame
open Foundations.Recall.BForm
variable {k m : Nat} {H : Type} {r : Slice H} {v : Val H} {h : H}

def implies (a b : BForm) := neg (conj a (neg b))
def truth := implies (atom 0) (atom 0)
def sometimes (a : BForm) := untilF a truth
def always (a : BForm) := neg (sometimes (neg a))
def adv : Nat → BForm → BForm
  | 0,a => a
  | n+1,a => next (adv n a)
def allFin (n : Nat) : (Fin n → BForm) → BForm :=
  match n with
  | 0 => fun _ => truth
  | n+1 => fun f => conj (f (Fin.last n)) (allFin n (fun j => f (Fin.castSucc j)))

theorem imp (r : Slice H) (v : Val H) (a b : BForm) (t : Nat) (h : H) :
    dst r v (implies a b) t h ↔ (dst r v a t h → dst r v b t h) := by
  simp [implies,dst]
theorem top (r : Slice H) (v : Val H) (t : Nat) (h : H) :
    dst r v truth t h := (imp ..).mpr id
theorem eventually (r : Slice H) (v : Val H) (a : BForm) (t : Nat) (h : H) :
    dst r v (sometimes a) t h ↔ ∃ u, t ≤ u ∧ dst r v a u h := by
  simp [sometimes,dst,truth,implies]
theorem glob (r : Slice H) (v : Val H) (a : BForm) (t : Nat) (h : H) :
    dst r v (always a) t h ↔ ∀ u, t ≤ u → dst r v a u h := by
  simp [always,dst,eventually]
theorem advance (r : Slice H) (v : Val H) (a : BForm) (t n : Nat) (h : H) :
    dst r v (adv n a) t h ↔ dst r v a (t+n) h := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n ih => simp only [adv,dst,ih,show t+1+n=t+(n+1) from by omega]
theorem finiteAnd (r : Slice H) (v : Val H) (t : Nat) (h : H) (n : Nat) (f : Fin n → BForm) :
    dst r v (allFin n f) t h ↔ ∀ j, dst r v (f j) t h := by
  induction n with
  | zero =>
    rw [allFin]
    exact ⟨fun _ j => Fin.elim0 j,fun _ => top r v t h⟩
  | succ n ih =>
    simp only [allFin,dst,ih]
    constructor
    · rintro ⟨a,b⟩ j
      by_cases e : j.val=n
      · have eq : j=Fin.last n := Fin.ext e
        rw [eq]; exact a
      · exact b ⟨j.val,by omega⟩
    · exact fun q => ⟨q _,fun j => q _⟩

theorem step (k i : Nat) : start k (i+1)=start k i+(k+1) :=
  Nat.succ_mul i (k+1)
theorem strict (k i j : Nat) : start k i < start k j ↔ i < j := by
  exact Nat.mul_lt_mul_right (Nat.succ_pos k)
theorem leStart (k i j : Nat) : start k i ≤ start k j ↔ i ≤ j := by
  rw [←Nat.not_lt,←Nat.not_lt,strict]

def clockRule (k : Nat) :=
  conj (atom 1) (conj (allFin k (fun j => neg (adv (j.val+1) (atom 1))))
    (always (conj (implies (atom 1) (adv (k+1) (atom 1)))
      (implies (adv (k+1) (atom 1)) (atom 1)))))

theorem schedule (k : Nat) (P : Nat → Prop) :
    (P 0 ∧ (∀ j : Fin k, ¬P (j.val+1)) ∧ ∀ t, (P t → P (t+(k+1))) ∧
      (P (t+(k+1)) → P t)) ↔ (∀ t, P t ↔ ∃ i, t=start k i) := by
  constructor
  · rintro ⟨p,b,c⟩ t
    constructor
    · induction t using Nat.strongInductionOn with
      | _ t ih =>
        intro v
        by_cases big : k+1 ≤ t
        · have eq : t-(k+1)+(k+1)=t := by omega
          obtain ⟨i,w⟩ := ih (t-(k+1)) (by omega) ((c _).2 (eq.symm ▸ v))
          exact ⟨i+1,by rw [step,←w,eq]⟩
        · cases t with
          | zero => exact ⟨0,by simp [start]⟩
          | succ t => exact False.elim (b ⟨t,by omega⟩ v)
    · rintro ⟨i,rfl⟩
      induction i with
      | zero => simpa [start] using p
      | succ i ih => rw [step];exact (c _).1 ih
  · intro e
    refine ⟨(e _).mpr ⟨0,by simp [start]⟩,?_,?_⟩
    · intro j a
      obtain ⟨i,u⟩ := (e _).mp a
      cases i with
      | zero => simp [start] at u
      | succ i => rw [step] at u; omega
    · intro t
      constructor
      · intro a
        obtain ⟨i,rfl⟩ := (e _).mp a
        exact (e _).mpr ⟨i+1,(step k i).symm⟩
      · intro a
        obtain ⟨i,w⟩ := (e _).mp a
        cases i with
        | zero => simp [start] at w; omega
        | succ i => rw [step] at w; exact (e _).mpr ⟨i,by omega⟩

theorem atAtom (i t : Nat) : dst r v (atom i) t h ↔ v i t h := Iff.rfl
theorem atConj (a b : BForm) (t : Nat) : dst r v (conj a b) t h ↔ dst r v a t h ∧ dst r v b t h := Iff.rfl
theorem atNeg (a : BForm) (t : Nat) : dst r v (neg a) t h ↔ ¬dst r v a t h := Iff.rfl
theorem clock (r : Slice H) (v : Val H) (k : Nat) (h : H) :
    dst r v (clockRule k) 0 h ↔ (∀ t, v 1 t h ↔ ∃ i, t=start k i) := by
  rw [←schedule k (fun t => v 1 t h)]
  simp only [clockRule,atConj,finiteAnd,glob,imp,atAtom,atNeg,advance,Nat.zero_add,Nat.zero_le,forall_const,true_implies]

def stop := conj (atom 1) (atom 0)
def goal (a : BForm) := conj (neg stop) (conj (atom 1) a)
def guard (a : BForm) := conj (neg stop) (implies (atom 1) a)

def code : Finite k m → BForm
  | .play j => adv (j.val+1) (atom 0)
  | .reply j => adv k (atom (j.val+2))
  | .neg f => neg (code f)
  | .conj f g => conj (code f) (code g)
  | .next f => adv (k+1) (conj (neg stop) (code f))
  | .untilF f g => untilF (goal (code g)) (guard (code f))

theorem noStop {last : Nat} (clk : ∀ t, v 1 t h ↔ ∃ i, t=start k i)
    (s : First k v h last) {t : Nat} (b : t < start k (last+1)) :
    ¬ dst r v stop t h := by
  intro q
  obtain ⟨i,rfl⟩ := (clk t).mp q.1
  exact s.2 i (Nat.le_of_lt_succ ((strict ..).mp b)) q.2

theorem atStop {last : Nat} (clk : ∀ t, v 1 t h ↔ ∃ i, t=start k i)
    (s : First k v h last) : dst r v stop (start k (last+1)) h :=
  ⟨(clk _).mpr ⟨_,rfl⟩,s.1⟩

theorem trace (r : Slice H) {last : Nat} (clk : ∀ t, v 1 t h ↔ ∃ i, t=start k i)
    (s : First k v h last) (f : Finite k m) (i : Nat) (le : i ≤ last) :
    dst r v (code f) (start k i) h ↔
      read (moves k v h) (replies k m v h) last f i := by
  induction f generalizing i with
  | play j => exact advance ..
  | reply j => exact advance ..
  | neg f ih => rw [code,atNeg,TraceGame.read,ih i le]
  | conj f g a b => rw [code,atConj,TraceGame.read,a i le,b i le]
  | next f ih =>
    rw [code,advance,←step,atConj,atNeg,TraceGame.read]
    constructor
    · rintro ⟨a,b⟩
      have lt : i < last := by
        by_cases e : i=last
        · subst i; exact False.elim (a (atStop clk s))
        · omega
      exact ⟨lt,(ih _ lt).mp b⟩
    · rintro ⟨a,b⟩
      exact ⟨noStop clk s ((strict ..).mpr (by omega)),(ih _ a).mpr b⟩
  | untilF f g a b =>
    rw [code,TraceGame.read]
    constructor
    · rintro ⟨u,iu,⟨nstop,ph,tg⟩,bef⟩
      obtain ⟨n,rfl⟩ := (clk u).mp ph
      have bound : n ≤ last := by
        by_cases e : n=last+1
        · subst n; exact False.elim (nstop (atStop clk s))
        by_cases l : last+1<n
        · exact False.elim ((bef _ ((leStart ..).mpr (by omega))
            ((strict ..).mpr l)).1 (atStop clk s))
        omega
      refine ⟨n,(leStart ..).mp iu,bound,(b n bound).mp tg,?_⟩
      intro u low high
      have p := (bef _ ((leStart ..).mpr low) ((strict ..).mpr high)).2
      exact (a u (by omega)).mp ((imp ..).mp p ((clk _).mpr ⟨_,rfl⟩))
    · rintro ⟨n,lo,hi,vn,pre⟩
      have u := (strict k n (last+1)).mpr (by omega)
      refine ⟨start k n,(leStart ..).mpr lo,
        ⟨noStop clk s u,(clk _).mpr ⟨_,rfl⟩,(b n hi).mpr vn⟩,?_⟩
      intro t low high
      refine ⟨noStop clk s (Nat.lt_trans high u),(imp ..).mpr ?_⟩
      intro ph
      obtain ⟨j,rfl⟩ := (clk t).mp ph
      have lt := (strict ..).mp high
      exact (a j (by omega)).mpr (pre j ((leStart ..).mp low) lt)

def binary (a : BForm) := conj (implies a (box a)) (implies (neg a) (box (neg a)))
def either := conj (neg (box (neg (next (atom 0))))) (neg (box (next (atom 0))))
def body (m : Nat) :=
  conj (binary (atom 0)) (conj (allFin m (fun j => binary (atom (j.val+2)))) either)
def encode (f : Finite k m) :=
  box (conj (neg (atom 0)) (conj (clockRule k)
    (conj (always (body m)) (implies (sometimes stop) (neg (code f))))))

theorem binary_iff (a : BForm) (t : Nat) :
    dst r v (binary a) t h ↔ ∀ g, r t h g → (dst r v a t h ↔ dst r v a t g) := by
  rw [binary,atConj,imp,imp]
  constructor
  · rintro ⟨l,u⟩ g e
    exact ⟨fun p => l p g e,fun q => Classical.byContradiction fun n => u n g e q⟩
  · intro a
    exact ⟨fun p g e => (a g e).mp p,fun n g e q => n ((a g e).mpr q)⟩

theorem either_iff (t : Nat) :
    dst r v either t h ↔ ∀ b : Prop, ∃ g, r t h g ∧ (v 0 (t+1) g ↔ b) := by
  constructor
  · rintro ⟨l,u⟩ b
    apply Classical.byContradiction
    intro no
    by_cases p : b
    · exact l fun g e q => no ⟨g,e,⟨fun _ => p,fun _ => q⟩⟩
    · exact u fun g e => Classical.byContradiction fun n =>
        no ⟨g,e,⟨fun v => False.elim (n v),fun b => False.elim (p b)⟩⟩
  · intro a
    obtain ⟨g,e,b⟩ := a True
    obtain ⟨w,k,c⟩ := a False
    exact ⟨fun n => n g e (b.mpr trivial),fun l => c.mp (l w k)⟩

theorem first_iff (k : Nat) (clk : ∀ t, v 1 t h ↔ ∃ i, t=start k i)
    (ini : ¬ v 0 0 h) : dst r v (sometimes stop) 0 h ↔ ∃ last, First k v h last := by
  rw [eventually]
  constructor
  · rintro ⟨t,_,⟨ph,q⟩⟩
    obtain ⟨i,rfl⟩ := (clk _).mp ph
    clear ph
    induction i using Nat.strongInductionOn with
    | _ i ih =>
      cases i with
      | zero => exact False.elim (ini (by simpa [start] using q))
      | succ i =>
        by_cases no : ∀ j, j ≤ i → ¬v 0 (start k j) h
        · exact ⟨i,q,no⟩
        · apply Classical.byContradiction
          intro bad
          exact no fun j le a => bad (ih j (by omega) (Nat.zero_le _) a)
  · rintro ⟨last,s⟩
    exact ⟨_,Nat.zero_le _,atStop clk s⟩

theorem encode_iff (f : Finite k m) (mem : Memory r) :
    dst r v (encode f) 0 h ↔ Tree f r v h := by
  have t : ∀ g, dst r v (always (body m)) 0 g ↔
      ∀ u, (∀ w, r u g w → (v 0 u g ↔ v 0 u w)) ∧
        (∀ j : Fin m, ∀ w, r u g w → (v (j.val+2) u g ↔ v (j.val+2) u w)) ∧
        ∀ b : Prop, ∃ w, r u g w ∧ (v 0 (u+1) w ↔ b) := by
    intro g
    simp only [glob,Nat.zero_le,true_implies,body,atConj,binary_iff,atAtom,finiteAnd,either_iff]
  constructor
  · intro p
    refine ⟨mem,fun g e => (p g e).1,fun g e => (clock ..).mp (p g e).2.1,
      fun g e u => ((t g).mp (p g e).2.2.1 u).1,
      fun g e u w k j => ((t g).mp (p g e).2.2.1 u).2.1 j w k,
      fun g e u => ((t g).mp (p g e).2.2.1 u).2.2,?_⟩
    intro g e last s l
    have c := (clock ..).mp (p g e).2.1
    exact (imp ..).mp (p g e).2.2.2 ((first_iff k c (p g e).1).mpr ⟨last,s⟩)
      (by simpa [start] using (trace r c s f 0 (Nat.zero_le last)).mpr l)
  · intro T g e
    have c := T.clock g e
    refine ⟨T.initial g e,(clock ..).mpr c,(t g).mpr (fun u =>
      ⟨T.constBit g e u,fun j w k => T.constReply g e u w k j,T.branch g e u⟩),(imp ..).mpr ?_⟩
    intro s l
    obtain ⟨last,a⟩ := (first_iff k c (T.initial g e)).mp s
    exact T.reject g e last a ((trace r c a f 0 (Nat.zero_le _)).mp (by simpa [start] using l))
end Foundations.Blocks
