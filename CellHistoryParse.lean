import CellHistorySpec

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation
variable {I : Type}

/-- Count every historical box separately, and disallow any other modality.
    Atom numbers do not contribute to the count. -/
def weight : Formula I → Nat
  | .modal .box _ => 1
  | .modal _ _ => 3
  | _ => 0

def tally : List (Formula I) → Nat
  | [] => 0
  | f::fs => weight f+tally fs

def score (f : Formula I) := tally (parts f)

theorem tally_append (l r : List (Formula I)) : tally (l++r)=tally l+tally r := by
  induction l <;> simp [tally,Nat.add_assoc, *]

theorem recover (f : Formula (Fin 1)) (h : score f ≤ 2) :
    ∃ g : BForm, (scopes g).length=score f ∧ f=embed (Fin 1) g := by
  unfold score at *
  induction f with
  | atom j => exact ⟨.atom j,rfl,rfl⟩
  | neg f ih | next f ih =>
    simp only [parts,tally,weight,Nat.zero_add] at h ⊢
    obtain ⟨g,l,u⟩ := ih h
    first
    | exact ⟨.neg g,l,by rw [u];rfl⟩
    | exact ⟨.next g,l,by rw [u];rfl⟩
  | modal m f ih =>
    cases m with
    | box =>
      simp only [parts,tally,weight] at h ⊢
      obtain ⟨g,l,u⟩ := ih (by omega)
      exact ⟨.box g,by rw [scopes,List.length_cons,l,Nat.add_comm],by rw [u];rfl⟩
    | _ => simp only [parts,tally,weight] at h;omega
  | both f t ih jh | untilF f t ih jh =>
    simp only [parts,tally,weight,Nat.zero_add,tally_append] at h ⊢
    obtain ⟨g,l,u⟩ := ih (by omega)
    obtain ⟨k,m,v⟩ := jh (by omega)
    first
    | exact ⟨.conj g k,by rw [scopes,List.length_append,l,m],by rw [u,v];rfl⟩
    | exact ⟨.untilF g k,by rw [scopes,List.length_append,l,m],by rw [u,v];rfl⟩

theorem boxes (f : BForm) : score (embed (Fin 1) f)=(scopes f).length := by
  unfold score
  induction f <;> simp only [embed,parts,tally,weight,Nat.zero_add,tally_append,
    scopes,List.length_append,List.length_nil,List.length_cons,Nat.add_comm 1, *]

def check (x : Word) :=
  match Parser.parse (shrink x) with
  | none => false
  | some v => decide (v.extra=0 ∧ score v.formula≤2)

theorem check_packet {x : Word} {f : Formula (Fin 1)} (e : shrink x=packet f) :
    check x=decide (score f≤2) := by
  rw [check,e,Parser.roundtrip 0 f]
  simp

theorem check_iff (x : Word) : check x=true ↔ Packet x := by
  rw [packet_iff]
  constructor
  · intro h
    unfold check at h
    cases u : Parser.parse (shrink x) with
    | none => rw [u] at h;contradiction
    | some v =>
      obtain ⟨m,f⟩ := v
      rw [u] at h
      obtain ⟨rfl,k⟩ := of_decide_eq_true (show decide (m=0 ∧ score f≤2)=true from h)
      obtain ⟨g,l,w⟩ := recover f k
      exact ⟨g,by omega,((Parser.parse_iff ..).mp u).trans (congrArg packet w)⟩
  · rintro ⟨f,h,e⟩
    rw [check_packet e,boxes,decide_eq_true h]

instance packetDecidable (x : Word) : Decidable (Packet x) :=
  decidable_of_iff (check x=true) (check_iff x)

theorem decide_packet (x : Word) : decide (Packet x)=check x := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,check_iff]

def language : Language := fun x => decide (Packet x) && Single.language x

theorem language_iff (x : Word) :
    language x=true ↔ ∃ (m : Nat) (f : BForm), (scopes f).length≤2 ∧
      x=packet (embed (Fin (m+1)) f) ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [language,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m,f,n,rfl⟩,e⟩
    exact ⟨m,f,n,rfl,(on_packet m f).mp e⟩
  · rintro ⟨m,f,n,rfl,e⟩
    exact ⟨⟨m,f,n,rfl⟩,(on_packet m f).mpr e⟩

theorem reject {x : Word} (h : ¬Packet x) : language x=false := by
  rw [language,decide_eq_false h];rfl

end Foundations.Machine.Bounded.History
