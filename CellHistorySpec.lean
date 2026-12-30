import ColumnResult

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation

/-- Pure historical formulas only see the slice relation and valuation.
    A nonempty agent set supplies the memory law for the source model. -/
theorem change_agents {I J : Type} (i : I) (j : J) (f : BForm) :
    Interpreted.Sat (embed I f) ↔ Interpreted.Sat (embed J f) := by
  rw [Interpreted.sat_iff i, Interpreted.sat_iff j]
  have go {A B : Type} (t : A) (h : Tableau.Sat (embed A f)) : Tableau.Sat (embed B f) := by
    obtain ⟨H,M,g,n,z⟩ := h
    let N : Model B H := ⟨M.slice,Recall.extend B (Recall.forget t M.frame),M.atom⟩
    exact ⟨H,N,g,n,(embed_iff ..).mpr ((embed_iff M ..).mp z)⟩
  exact ⟨go i,go j⟩

theorem on_packet (m : Nat) (f : BForm) :
    Single.language (packet (embed (Fin (m+1)) f))=true ↔
      Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [Interpreted.language_iff]
  constructor
  · rintro ⟨k,_,g,e,b⟩
    have t := BitSyntax.header _ _ e
    subst k
    rw [(BitSyntax.injective ..).mp e]
    exact b
  · exact fun e => ⟨m+1,Nat.zero_lt_succ _,_,rfl,e⟩

theorem payload (f : BForm) (m k : Nat) (xs : Word) :
    write (embed (Fin m) f) xs = write (embed (Fin k) f) xs := by
  induction f generalizing xs <;> simp only [embed,write,mode, *]

def dropHeader : Word → Word
  | [] => []
  | true::xs => dropHeader xs
  | false::xs => false::xs

theorem dropHeader_unary (m : Nat) (xs : Word) :
    dropHeader (unary m xs)=false::xs := by
  induction m <;> simp [unary,dropHeader, *]

theorem dropHeader_eq (x y : Word) : dropHeader x=false::y ↔ ∃ m, x=unary m y := by
  refine ⟨?_,fun ⟨m,e⟩ => e.symm ▸ dropHeader_unary m y⟩
  induction x with
  | nil => intro h;contradiction
  | cons d x ih =>
    cases d with
    | false => exact fun h => ⟨0,h⟩
    | true =>
      intro h
      obtain ⟨m,e⟩ := ih h
      exact ⟨m+1,congrArg (List.cons true) e⟩

theorem dropHeader_length (x : Word) : (dropHeader x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons d x ih =>
    cases d with
    | false => exact Nat.le_refl _
    | true => exact Nat.le_trans ih (Nat.le_succ _)

/-- Keep the first one, remove the other header ones, and retain the
    separator. Zero-agent and unterminated headers cannot become packets. -/
def shrink (x : Word) : Word :=
  if x.head?.getD false then true::dropHeader (x.drop 1) else []

theorem shrink_length (x : Word) : (shrink x).length ≤ x.length := by
  cases x with
  | nil => exact Nat.le_refl _
  | cons d x =>
    cases d with
    | false => exact Nat.zero_le _
    | true => exact Nat.succ_le_succ (dropHeader_length x)

theorem shrink_packet (f : BForm) (m : Nat) :
    shrink (packet (embed (Fin (m+1)) f)) = packet (embed (Fin 1) f) := by
  change true::dropHeader (unary m (write (embed (Fin (m+1)) f) [])) =
    true::false::write (embed (Fin 1) f) []
  rw [dropHeader_unary,payload f (m+1) 1]

theorem shrink_iff (f : BForm) (x : Word) :
    shrink x=packet (embed (Fin 1) f) ↔ ∃ m, x=packet (embed (Fin (m+1)) f) := by
  refine ⟨?_,fun ⟨m,e⟩ => e.symm ▸ shrink_packet f m⟩
  cases x with
  | nil => intro h;contradiction
  | cons d x =>
    cases d with
    | false => intro h;contradiction
    | true =>
      intro h
      have q : dropHeader x=false::write (embed (Fin 1) f) [] := (List.cons.inj h).2
      obtain ⟨m,e⟩ := (dropHeader_eq ..).mp q
      rw [payload f 1 (m+1)] at e
      exact ⟨m,congrArg (List.cons true) e⟩

theorem single_iff {x : Word} {f : BForm} (e : shrink x=packet (embed (Fin 1) f)) :
    Single.language x=true ↔ Tableau.Sat (embed (Fin 1) f) := by
  obtain ⟨m,rfl⟩ := (shrink_iff f x).mp e
  rw [on_packet,change_agents (0 : Fin (m+1)) (0 : Fin 1),Interpreted.sat_iff (0 : Fin 1)]

def Packet (x : Word) :=
  ∃ (m : Nat) (f : BForm), (scopes f).length≤2 ∧ x=packet (embed (Fin (m+1)) f)

theorem packet_iff (x : Word) : Packet x ↔
    ∃ f : BForm, (scopes f).length≤2 ∧ shrink x=packet (embed (Fin 1) f) := by
  constructor
  · rintro ⟨m,f,n,e⟩
    exact ⟨f,n,(shrink_iff f x).mpr ⟨m,e⟩⟩
  · rintro ⟨f,n,e⟩
    obtain ⟨m,r⟩ := (shrink_iff f x).mp e
    exact ⟨m,f,n,r⟩

end Foundations.Machine.Bounded.History
