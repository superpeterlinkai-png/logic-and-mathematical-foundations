import Review
set_option autoImplicit false

namespace Foundations.OneLetter
open Recall Recall.BForm TraceGame Blocks Encoding BitSyntax
variable {H I : Type} {s : Slice H} {v : Val H} {h : H}

def tick := conj (atom 0) (next (atom 0))
def rule := conj tick (conj (allFin 11 (fun j => neg (adv (j.val+1) tick)))
    (always (conj (implies tick (adv 12 tick)) (implies (adv 12 tick) tick))))

theorem cycle (s : Slice H) (v : Val H) (h : H) :
    dst s v rule 0 h ↔ ∀ t, dst s v tick t h ↔ ∃ i, t=start 11 i := by
  rw [← schedule 11 (fun t => dst s v tick t h)]
  simp only [rule,atConj,finiteAnd,glob,imp,atNeg,advance,Nat.zero_add,Nat.zero_le,
    forall_const,true_implies]

def enc : BForm → BForm
  | .atom i => adv (2*i+3) (atom 0)
  | .neg f => neg (enc f)
  | .conj f g => conj (enc f) (enc g)
  | .box f => box (enc f)
  | .next f => adv 12 (enc f)
  | .untilF f g => untilF (conj tick (enc f)) (implies tick (enc g))

def closed (f : BForm) := conj (box rule) (enc f)
def takeR (s : Slice H) : Slice H := fun t => s (start 11 t)
def takeV (v : Val H) : Val H := fun j t => v 0 (start 11 t + (2*j+3))

theorem memory (m : Memory s) : Memory (takeR s) :=
  ⟨fun _ => m.eqv _,fun t a b e => past m _ _ a b
    ((leStart 11 t _).mpr (Nat.le_succ t)) e⟩

theorem decode (m : Memory s) (ok : dst s v (box rule) 0 h) (f : BForm)
    (t : Nat) (u : H) (e : s 0 h u) :
    dst s v (enc f) (start 11 t) u ↔ dst (takeR s) (takeV v) f t u := by
  induction f generalizing t u with
  | atom i => exact advance ..
  | neg f ih => exact not_congr (ih t u e)
  | conj f g ih jh => exact and_congr (ih t u e) (jh t u e)
  | next f ih =>
    rw [enc,advance,← show start 11 (t+1) = start 11 t+12 from step 11 t]
    exact ih (t+1) u e
  | box f ih =>
    have child (b : H) (a : s (start 11 t) u b) : s 0 h b :=
      (m.eqv 0).trans e (past m 0 _ u b (Nat.zero_le _) a)
    exact ⟨fun a b p => (ih t b (child b p)).mp (a b p),
      fun a b p => (ih t b (child b p)).mpr (a b p)⟩
  | untilF f g ih jh =>
    have mark := (cycle s v u).mp (ok u e)
    constructor
    · rintro ⟨n,l,⟨hit,a⟩,b⟩
      obtain ⟨i,rfl⟩ := (mark n).mp hit
      refine ⟨i,(leStart ..).mp l,(ih i u e).mp a,fun j lo hi => (jh j u e).mp ?_⟩
      exact (imp ..).mp (b (start 11 j) ((leStart ..).mpr lo) ((strict ..).mpr hi))
        ((mark _).mpr ⟨j,rfl⟩)
    · rintro ⟨i,l,a,b⟩
      refine ⟨start 11 i,(leStart ..).mpr l,⟨(mark _).mpr ⟨i,rfl⟩,
        (ih i u e).mpr a⟩,fun n lo hi => (imp ..).mpr ?_⟩
      intro z
      obtain ⟨j,rfl⟩ := (mark n).mp z
      exact (jh j u e).mpr (b j ((leStart ..).mp lo) ((strict ..).mp hi))

def spreadR (s : Slice H) : Slice H := fun n => s (n/12)
def spreadV (v : Val H) : Val H := fun _ n h =>
  n%12 < 2 ∨ (n%12 < 11 ∧ (n%12)%2=1 ∧ v ((n%12-3)/2) (n/12) h)

theorem spread_mem (m : Memory s) : Memory (spreadR s) :=
  ⟨fun _ => m.eqv _,fun n a b e => past m (n/12) ((n+1)/12) a b (by omega) e⟩

theorem markers (s : Slice H) (v : Val H) (h : H) : dst (spreadR s) (spreadV v) rule 0 h := by
  rw [cycle]
  intro t
  simp only [tick,dst,spreadV,start]
  constructor
  · intro e; exact ⟨t/12,by omega⟩
  · rintro ⟨i,e⟩; exact ⟨.inl (by omega),.inl (by omega)⟩

theorem recoverR (s : Slice H) : takeR (spreadR s) = s := by
  funext t
  exact congrArg s (by change t*12/12 = t; omega)

theorem recoverV (v : Val H) {i : Nat} (p : i < 4) (t : Nat) (h : H) :
    takeV (spreadV v) i t h ↔ v i t h := by
  simp only [takeV,spreadV,start]
  have a : (t*12+(2*i+3))%12=2*i+3 := by omega
  have b : (t*12+(2*i+3))/12=t := by omega
  have c : (2*i+3-3)/2=i := by omega
  rw [a,b,c]
  exact ⟨fun h => (h.resolve_left (by omega)).2.2,
    fun z => .inr ⟨by omega,by omega,z⟩⟩

theorem recover (s : Slice H) (v : Val H) (f : BForm) (b : extent f ≤ 4) (t : Nat) (h : H) :
    dst s (takeV (spreadV v)) f t h ↔ dst s v f t h := by
  induction f generalizing t h with
  | atom i => exact recoverV v b t h
  | neg a ih => exact not_congr (ih b t h)
  | next a ih => exact ih b (t+1) h
  | box a ih => exact ⟨fun z u e => (ih b t u).mp (z u e),fun z u e => (ih b t u).mpr (z u e)⟩
  | conj a c ih jh | untilF a c ih jh =>
    have z := Nat.max_le.mp (show max (extent a) (extent c) ≤ 4 from b)
    simp only [dst,ih z.1,jh z.2]

theorem equisat [DecidableEq I] [Tableau.Enum I] (i : I) (f : BForm) (b : extent f ≤ 4) :
    Tableau.Sat (embed I (closed f)) ↔ Tableau.Sat (embed I f) := by
  rw [Tableau.initial_iff i,Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,h,r⟩
    have m := forget i M.frame
    have z := (embed_iff ..).mp r
    let N : Tableau.Model I S := ⟨takeR M.slice,extend I (memory m),takeV M.atom⟩
    refine ⟨S,N,h,(embed_iff ..).mpr ?_⟩
    exact (decode m z.1 f 0 h ((m.eqv 0).refl h)).mp z.2
  · rintro ⟨S,M,h,r⟩
    have m := spread_mem (forget i M.frame)
    let N : Tableau.Model I S := ⟨spreadR M.slice,extend I m,spreadV M.atom⟩
    have a : dst (spreadR M.slice) (spreadV M.atom) (box rule) 0 h :=
      fun u _ => markers _ _ u
    refine ⟨S,N,h,(embed_iff ..).mpr ⟨a,?_⟩⟩
    apply (decode m a f 0 h ((m.eqv 0).refl h)).mpr
    rw [recoverR,recover _ _ f b]
    exact (embed_iff ..).mp r

theorem one (f : BForm) : extent (enc f) = 1 := by
  induction f <;>
    simp only [extent,enc,implies,tick,adv_limit,embed,Definitions.limit] at * <;> omega

theorem depth_eq (f : BForm) : depth (enc f) = depth f := by
  induction f <;>
    simp only [enc,implies,tick,depth,adv_depth] at * <;> omega

theorem linear (f : BForm) (b : extent f ≤ 4) : nodes (enc f) ≤ 13 * nodes f := by
  induction f with
  | atom j =>
    change j+1 ≤ 4 at b
    simp only [enc,adv_size,nodes]
    omega
  | neg f ih | box f ih | next f ih =>
    have e := ih b
    simp only [enc,adv_size,nodes]
    omega
  | conj f g ih jh | untilF f g ih jh =>
    have z := Nat.max_le.mp (show max (extent f) (extent g) ≤ 4 from b)
    have e := ih z.1
    have a := jh z.2
    simp only [enc,tick,implies,nodes]
    omega

theorem limits (f : BForm) (b : extent f ≤ 4) :
    extent (closed f) = 1 ∧ depth (closed f) = max 1 (depth f) ∧
    nodes (closed f) ≤ 13*nodes f+200 := by
  have t : extent rule = 1 := by decide
  have d : depth rule = 0 := by decide
  have l : nodes rule = 198 := by decide
  refine ⟨?_,?_,?_⟩
  · change max (extent rule) (extent (enc f)) = 1
    rw [t,one];decide
  · change max (depth rule+1) (depth (enc f)) = _
    rw [d,depth_eq]
  · have z := linear f b
    simp only [closed,nodes,l]
    omega

open TurnOrder.Challenge
variable {k r : Nat}

def goal (D : Input k 1 r) := closed D.target
def formula (D : Input k 1 r) := embed (Fin 1) (goal D)

theorem restricted (D : Input k 1 r) :
    (D.Wins ↔ ¬Tableau.Sat (formula D)) ∧
    Definitions.limit (formula D)=1 ∧ depth (goal D) = 2 ∧
    nodes (goal D) ≤ 13*Input.bound D.length+200 ∧
    (packet (formula D)).length ≤ 2 + (13*Input.bound D.length+200)*13 := by
  have b : extent D.target ≤ 4 := names D.output
  obtain ⟨u,t,n⟩ := limits D.target b
  have a : nodes (goal D) ≤ 13*Input.bound D.length+200 :=
    Nat.le_trans n (Nat.add_le_add_right (Nat.mul_le_mul_left _ D.target_size.2) _)
  refine ⟨?_,u,?_,a,?_⟩
  · exact (D.complement (0 : Fin 1)).trans (not_congr (equisat (0 : Fin 1) D.target b).symm)
  · rw [goal,t,D.target_size.1];decide
  · have z := (bytes (formula D) [] (Nat.le_of_eq u)).2
    have l : (Tableau.parts (formula D)).length = nodes (goal D) := Integration.embed_size ..
    rw [l,List.length_nil] at z
    rw [packet,unary_length]
    omega

theorem run (D : Input k 1 r) :
    let ans := Preparation.search (Tableau.holders (0 : Fin 1)) (formula D)
    (ans.1=false ↔ D.Wins) ∧
    ans.2 ≤ TotalCost.tower (6*(packet (formula D)).length + 7) := by
  have h := Preparation.by_bits (0 : Fin 1) (formula D)
  refine ⟨?_,h.2⟩
  rw [← Bool.not_eq_true,h.1,(restricted D).1]
end Foundations.OneLetter
