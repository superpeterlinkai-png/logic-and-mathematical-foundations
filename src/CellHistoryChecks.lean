import CellHistory

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation

theorem packet_bound (m : Nat) (f : BForm) :
    Packet (packet (embed (Fin (m+1)) f)) ↔ (scopes f).length≤2 := by
  rw [← check_iff,check_packet (shrink_packet f m),boxes,decide_eq_true_eq]

theorem answer (m : Nat) (f : BForm) :
    language (packet (embed (Fin (m+1)) f))=true ↔
      (scopes f).length≤2 ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [language,Bool.and_eq_true,decide_eq_true_eq,packet_bound,on_packet]

theorem empty_reject : language []=false := by
  apply reject
  rintro ⟨m,f,_,e⟩
  contradiction

theorem zero_reject (x : Word) : language (false::x)=false := by
  apply reject
  rintro ⟨m,f,_,e⟩
  have c : false=true := (List.cons.inj e).1
  contradiction

theorem unterminated (k : Nat) : language (Front.bars k)=false := by
  have mismatch (m : Nat) (v : Word) : Front.bars k≠unary m v := by
    induction k generalizing m with
    | zero => cases m <;> intro h <;> contradiction
    | succ k ih =>
      cases m with
      | zero => intro h;have c : true=false := (List.cons.inj h).1;contradiction
      | succ m => exact fun h => ih m (List.cons.inj h).2
  apply reject
  rintro ⟨m,f,_,e⟩
  exact mismatch _ _ e

theorem forbidden (m : Nat) (a : Mode (Fin (m+1))) (g : Formula (Fin (m+1)))
    (h : a ≠ .box) : language (packet (.modal a g))=false := by
  apply reject
  rintro ⟨k,f,_,e⟩
  have z := BitSyntax.header _ _ e
  have t := Nat.succ.inj z
  subst k
  have eq := (BitSyntax.injective ..).mp e
  cases f <;> simp [embed] at eq
  exact h eq.1

/-- One level of nesting, three occurrences of the very same subtree. -/
def repeated : BForm :=
  let a : BForm := .box (.atom 0)
  .conj a (.conj a a)

theorem repeated_out (m : Nat) :
    depth repeated=1 ∧ (scopes repeated).length=3 ∧
      Pure (packet (embed (Fin (m+1)) repeated)) ∧
      language (packet (embed (Fin (m+1)) repeated))=false := by
  refine ⟨rfl,rfl,⟨m,_,rfl⟩,reject ?_⟩
  rw [packet_bound]
  exact (by decide : ¬3≤2)

/-- Distinct atoms can receive different valuations even with one history. -/
theorem two_atoms (m p q : Nat) :
    language (packet (embed (Fin (m+1)) (.conj (.atom p) (.neg (.atom q)))))=true ↔ p≠q := by
  rw [answer,Interpreted.sat_iff (0 : Fin (m+1))]
  constructor
  · rintro ⟨_,_,M,g,n,e⟩ rfl
    exact e.2 e.1
  · intro h
    let r : Slice Unit := fun _ _ _ => True
    have mem : Memory r :=
      ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩
    let model : Model (Fin (m+1)) Unit := ⟨r,Recall.extend _ mem,fun i _ _ => p=i⟩
    exact ⟨(by decide : 0≤2),Unit,model,(),0,rfl,h⟩

/-- With no agents, D4 has no individual consequences. The historical
    equivalence may merge histories that were previously separate. -/
def emptySystem : Interpreted.System (Fin 0) Bool where
  histories := ⟨false⟩
  r a x y := match a with
    | .box => x.2=y.2 ∧ (x.2=0 → x.1=y.1)
    | _ => True
  atom _ x := x.1=false
  boxEq := ⟨fun _ => ⟨rfl,fun _ => rfl⟩,fun v => ⟨v.1.symm,fun e => (v.2 (v.1.trans e)).symm⟩,
    fun v z => ⟨v.1.trans z.1,fun e => (v.2 e).trans (z.2 (v.1.symm.trans e))⟩⟩
  actEq i := Fin.elim0 i
  d0 _ _ e := e.1
  d1 i := Fin.elim0 i
  d2 _ _ _ _ := ⟨(false,0),fun i => Fin.elim0 i⟩
  d3 _ _ := ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  d4 _ _ _ _ := trivial
  d5 i := Fin.elim0 i
  d6 i := Fin.elim0 i
  d7 i := Fin.elim0 i
  d8 i := Fin.elim0 i

def merge : BForm := .conj (.box (.next (.atom 0))) (.next (.neg (.box (.atom 0))))

theorem merge_zero : Interpreted.Sat (embed (Fin 0) merge) := by
  refine ⟨Bool,emptySystem,(false,0),?_,?_⟩
  · intro y e
    exact (e.2 rfl).symm
  · intro h
    have c : true=false := h (true,1) ⟨rfl,fun e => False.elim (Nat.succ_ne_zero 0 e)⟩
    contradiction

theorem merge_impossible {I : Type} (i : I) : ¬Interpreted.Sat (embed I merge) := by
  rw [Interpreted.sat_iff i]
  rintro ⟨H,M,g,t,e⟩
  have q := (embed_iff M ..).mp e
  exact q.2 (fun z hz => q.1 z ((Recall.forget i M.frame).back t g z hz))

theorem merge_out (m : Nat) :
    Packet (packet (embed (Fin (m+1)) merge)) ∧
      language (packet (embed (Fin (m+1)) merge))=false := by
  refine ⟨⟨m,merge,Nat.le_refl 2,rfl⟩,Bool.eq_false_iff.mpr ?_⟩
  exact fun h => merge_impossible (0 : Fin (m+1)) ((answer m merge).mp h).2

end Foundations.Machine.Bounded.History
