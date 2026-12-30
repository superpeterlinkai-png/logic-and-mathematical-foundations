import TwoColumnLocal
set_option autoImplicit false
namespace Foundations.TwoColumn
open TurnOrder.Challenge Tableau Wire Recall Encoding BitSyntax Two.Grid
variable {A : Type} [Enum A] [DecidableEq A] {r : Nat}

def stream (r : Nat) (d : Column A) : Stream (Wire A r) := fun n w =>
  match w with
  | .dummy => False
  | .offer a => ¬d.gives (n/2^r) (n%2^r) a
  | .ask a => d.need (n/2^r) (n%2^r) a
  | .counter i => Binary.bit (n%2^r) i.val
  | .pin i => Binary.bit d.j i.val
  | .view i => Enum.vals.get i = d.row (n/2^r)

theorem div_next (n w : Nat) (h : 0<w) :
    (n+1)/w=if n%w+1=w then n/w+1 else n/w := by
  have a := Nat.div_add_mod n w
  have b := Nat.mod_lt n h
  split
  · have e : n+1=w*(n/w+1) := by rw [Nat.mul_succ];omega
    exact (congrArg (fun t => t/w) e).trans (Nat.mul_div_cancel_left _ h)
  · have e : n+1=w*(n/w)+(n%w+1) := by omega
    exact (congrArg (fun t => t/w) e).trans (by rw [Nat.mul_add_div h,
      Nat.div_eq_of_lt (show n%w+1<w by omega),Nat.add_zero])

theorem split_time (n w : Nat) (h : 0<w) :
    ∃ t i, i<w ∧ n=w*t+i := ⟨n/w,n%w,Nat.mod_lt _ h,(Nat.div_add_mod n w).symm⟩

theorem div_at {i w : Nat} (h : i<w) (t : Nat) : (w*t+i)/w=t := by
  rw [Nat.mul_add_div (show 0<w by omega),Nat.div_eq_of_lt h,Nat.add_zero]

theorem mod_at {i w : Nat} (h : i<w) (t : Nat) : (w*t+i)%w=i := by
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

namespace Tape
variable (D : Tape A)

theorem data_stream (d : Column A) (n : Nat) : D.data (stream r d) n=d.row (n/2^r) :=
  TurnOrder.Challenge.Tape.read_code D.fallback (Enum.all (d.row (n/2^r)))

theorem encode_stream {d : Column A} (e : D.Legal (2^r) d) :
    Layout.Good (stream r d) (D.init r) (D.runRule r) := by
  apply (D.rules _).mpr
  refine ⟨?_,d.j,e.1,?_,?_,?_⟩
  · intro n i h
    simp only [pair,addr,idx,dif_pos h,index,stream]
    rfl
  · intro n i h
    simp only [pair,addr,idx,dif_pos h,index,stream]
  · rw [data_stream,Nat.zero_div]
    exact e.2.1
  · intro n
    rw [data_stream,data_stream,div_next n _ (Nat.two_pow_pos _)]
    refine ⟨(e.2.2 _).1,?_,?_⟩
    · split
      · exact (e.2.2 _).2
      · rfl
    · intro a
      exact ⟨Classical.not_not,Iff.rfl⟩

/-- All positions in the scan of a row read the same three symbols. -/
theorem decode_stream {x : Stream (Wire A r)} (e : Layout.Good x (D.init r) (D.runRule r)) :
    ∃ d, D.Legal (2^r) d ∧ ∀ t i, i<2^r → ∀ a,
      (¬x (2^r*t+i) (.offer a) ↔ d.gives t i a) ∧ (x (2^r*t+i) (.ask a) ↔ d.need t i a) := by
  obtain ⟨_,j,u,_,a,b⟩ := (D.rules x).mp e
  let w := 2^r
  have p : 0<w := Nat.two_pow_pos _
  let d : Column A := ⟨j,fun t => D.data x (w*t)⟩
  have flat (t i : Nat) (h : i<w) : D.data x (w*t+i)=d.row t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have l := (b (w*t+i)).2.1
      rw [mod_at (w:=w) (by omega : i<w),if_neg (show i+1≠w by omega)] at l
      exact l.trans (ih (by omega))
  refine ⟨d,⟨u,?_,?_⟩,?_⟩
  · change (D.data x (w*0)).c=D.initial j
    rwa [Nat.mul_zero]
  · intro t
    refine ⟨(b (w*t)).1,?_⟩
    have l := (b (w*t+(w-1))).2.1
    have h : w-1<w := by omega
    rw [mod_at h,if_pos (show w-1+1=w by omega),flat t _ h, Nat.add_assoc,
      Nat.sub_add_cancel p,← Nat.mul_succ] at l
    exact l
  · intro t i h y
    have l := (b (w*t+i)).2.2 y
    rw [mod_at h,flat t i h] at l
    exact l

def valid (r : Nat) := (layout A r).valid (D.init r) (D.runRule r)
def askForm (A : Type) [Enum A] [DecidableEq A] (r : Nat) := (layout A r).askForm
def slot (r t i : Nat) (a : A) := (layout A r).point (2^r*t+i) (.offer a)
def formula (r : Nat) := query (D.valid r) (askForm A r)

theorem codec (r : Nat) : D.Codec (2^r) (D.valid r) (askForm A r) (slot r) := by
  let L := layout A r
  refine ⟨L.plain _ _,?_,?_⟩
  · intro q h
    obtain ⟨m,e⟩ := (L.valid_iff q (D.init r) (D.runRule r)).mp h
    obtain ⟨d,b,g⟩ := D.decode_stream e
    refine ⟨d,b,?_,?_⟩
    · intro t i a u z
      exact (L.hit q m _).mpr ⟨_,a,rfl,((g t i u a).2.mpr z)⟩
    · intro t i a u
      exact (g t i u a).1.mp
  · intro d h
    let x := stream r d
    have m := L.clocked x
    refine ⟨L.write x,(L.valid_iff _ _ _).mpr ⟨m,by rw [L.recover];exact D.encode_stream h⟩,?_,?_⟩
    · intro t i a u g
      change ¬L.read (L.write x) (2^r*t+i) (.offer a)
      rw [L.recover]
      change ¬¬d.gives ((2^r*t+i)/2^r) ((2^r*t+i)%2^r) a
      rw [div_at u,mod_at u]
      exact fun f => f g
    · intro n z
      obtain ⟨k,a,e,y⟩ := (L.hit _ m n).mp z
      rw [L.recover] at y
      obtain ⟨t,i,u,rfl⟩ := split_time k _ (Nat.two_pow_pos r)
      change d.need ((2^r*t+i)/2^r) ((2^r*t+i)%2^r) a at y
      rw [div_at u,mod_at u] at y
      exact ⟨t,i,a,u,y,e⟩

theorem reduction (r : Nat) {I : Type} [DecidableEq I] [Enum I] (i : I) :
    Tableau.Sat (embed I (D.formula r)) ↔ D.Safe (2^r) :=
  two_boxes i (D.codec r) (Nat.two_pow_pos r)

theorem form (r : Nat) :
    (BinaryTree.scopes (D.formula r)).length=2 ∧ depth (D.formula r)=2 ∧ extent (D.formula r)=1 := by
  obtain ⟨a,b,u,v⟩ := (D.codec r).plain
  exact shape a b u v
end Tape
end Foundations.TwoColumn
