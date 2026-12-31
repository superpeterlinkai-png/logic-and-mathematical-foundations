import ColumnParseColumns

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Tableau Agency BitSyntax Encoding Recall BinaryTree

def Packet (x : Word) :=
  ∃ f : BForm, extent f=1 ∧ (scopes f).length≤2 ∧ x=packet (embed (Fin 1) f)

namespace Fragment
variable {I : Type}

/-- Any forbidden leaf or modality alone exceeds the allowance. -/
def weight : Formula I → Nat
  | .atom 0 => 0
  | .atom (_+1) => 3
  | .modal .box _ => 1
  | .modal _ _ => 3
  | _ => 0

def tally : List (Formula I) → Nat
  | [] => 0
  | f::fs => weight f + tally fs

def score (f : Formula I) := tally (parts f)

theorem tally_append (l r : List (Formula I)) : tally (l++r) = tally l + tally r := by
  induction l <;> simp [tally,Nat.add_assoc, *]

theorem recover (f : Formula (Fin 1)) (h : score f ≤ 2) :
    ∃ g : BForm, extent g = 1 ∧ (scopes g).length=score f ∧ f=embed (Fin 1) g := by
  unfold score at *
  induction f with
  | atom j =>
    cases j with
    | zero => exact ⟨.atom 0,rfl,rfl,rfl⟩
    | succ j => exact False.elim (by change 3≤2 at h;omega)
  | neg f ih | next f ih =>
    simp only [parts,tally,weight,Nat.zero_add] at h ⊢
    obtain ⟨g,e,l,u⟩ := ih h
    first
    | exact ⟨.neg g,e,l,by rw [u];rfl⟩
    | exact ⟨.next g,e,l,by rw [u];rfl⟩
  | modal m f ih =>
    cases m with
    | box =>
      simp only [parts,tally,weight] at h ⊢
      obtain ⟨g,e,l,u⟩ := ih (by omega)
      exact ⟨.box g,e,by rw [scopes,List.length_cons,l,Nat.add_comm],by rw [u];rfl⟩
    | _ => simp only [parts,tally,weight] at h;omega
  | both f t ih jh | untilF f t ih jh =>
    simp only [parts,tally,weight,Nat.zero_add,tally_append] at h ⊢
    obtain ⟨g,e,l,u⟩ := ih (by omega)
    obtain ⟨k,d,m,v⟩ := jh (by omega)
    have z : max (extent g) (extent k)=1 := by rw [e,d];rfl
    first
    | exact ⟨.conj g k,z,by rw [scopes,List.length_append,l,m],by rw [u,v];rfl⟩
    | exact ⟨.untilF g k,z,by rw [scopes,List.length_append,l,m],by rw [u,v];rfl⟩

theorem boxes (f : BForm) (h : extent f ≤ 1) :
    score (embed (Fin 1) f) = (scopes f).length := by
  unfold score at *
  induction f with
  | atom j =>
    change j+1≤1 at h
    have z : j=0 := by omega
    subst j
    rfl
  | neg f ih | next f ih => simpa only [embed,parts,tally,weight,Nat.zero_add,scopes] using ih h
  | box f ih =>
    simp only [embed,parts,tally,weight,ih h,scopes,List.length_cons,Nat.add_comm 1]
  | conj f g ih jh | untilF f g ih jh =>
    have p := Nat.max_le.mp (show max (extent f) (extent g) ≤ 1 from h)
    rw [embed,parts,tally,weight,Nat.zero_add,tally_append,ih p.1,jh p.2,scopes,List.length_append]

def check (x : Word) :=
  match Parser.parse x with
  | none => false
  | some v => decide (v.extra=0 ∧ score v.formula≤2)

theorem check_packet (f : Formula (Fin 1)) : check (packet f) = decide (score f≤2) := by
  rw [check,Parser.roundtrip 0 f]
  simp

theorem check_iff (x : Word) : check x = true ↔ Packet x := by
  constructor
  · intro h
    unfold check at h
    cases u : Parser.parse x with
    | none => rw [u] at h;contradiction
    | some v =>
      obtain ⟨m,f⟩ := v
      rw [u] at h
      obtain ⟨rfl,k⟩ := of_decide_eq_true (show decide (m=0 ∧ score f≤2)=true from h)
      obtain ⟨g,e,l,w⟩ := recover f k
      exact ⟨g,e,by omega,((Parser.parse_iff ..).mp u).trans (congrArg packet w)⟩
  · rintro ⟨f,e,h,rfl⟩
    rw [check_packet,boxes f (Nat.le_of_eq e),decide_eq_true h]

end Fragment

instance packetDecidable (x : Word) : Decidable (Packet x) :=
  decidable_of_iff (Fragment.check x=true) (Fragment.check_iff x)

theorem decide_packet (x : Word) : decide (Packet x) = Fragment.check x := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Fragment.check_iff]

end Foundations.Machine.Bounded
