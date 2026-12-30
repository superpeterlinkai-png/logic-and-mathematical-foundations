import CellHistorySpec

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation Binary Front
open Breakpoint.Bits (isZero)
open SourceCols (matchesHead)
variable {X : Type} {n : X → Nat} {a b : X → Word}

def trimStep (v : Word) : Word := if v.head?.getD false then true::v.drop 1 else false::v

theorem trimRoute (b : X → Word) (x : X) (v : Word) (l : v.length ≤ (b x).length) :
    Reach (Rest.x (b:=b)) Rest.v (fun j => trimStep j.v) x v (dropHeader v) := by
  induction v with
  | nil => exact Route.last ⟨⟨x,[],l⟩,rfl,rfl,rfl⟩
  | cons d v ih =>
    cases d with
    | false => exact Route.last ⟨⟨x,false::v,l⟩,rfl,rfl,rfl⟩
    | true => exact Route.more ⟨⟨x,true::v,l⟩,rfl,rfl,rfl⟩ (ih (Nat.le_of_succ_le l))

theorem trimK (h : K n a b) : K n a (fun x => dropHeader (b x)) := by
  have s : K (fun r : Rest b => n r.x) Rest.v Rest.v :=
    K.source ((h.size.pull Rest.x).le (fun r => r.limit))
  exact h.thenK (iterate (i:=Rest.x) (t:=fun r => trimStep r.v)
    (s.head.ite (s.tail.mark true) (s.mark false))
    (fun x => trimRoute b x (b x) (Nat.le_refl _)))

theorem shrinkK (h : K n a b) : K n a (fun x => shrink (b x)) :=
  h.head.ite ((trimK h.tail).mark true) (h.lit [])

def Pure (x : Word) := ∃ (m : Nat) (f : BForm), x=packet (embed (Fin (m+1)) f)

theorem pure_iff (x : Word) :
    Pure x ↔ ∃ f : BForm, shrink x=packet (embed (Fin 1) f) := by
  constructor
  · rintro ⟨m,f,e⟩
    exact ⟨f,(shrink_iff f x).mpr ⟨m,e⟩⟩
  · rintro ⟨f,e⟩
    obtain ⟨m,u⟩ := (shrink_iff f x).mp e
    exact ⟨m,f,u⟩

def blocked {I : Type} : Formula I → Bool
  | .modal .box _ => false
  | .modal _ _ => true
  | _ => false

theorem blocking (f : Formula (Fin 1)) :
    matchesHead [true,true,true,false,true] (Keys.key f) = blocked f := by
  cases f with
  | modal m f =>
    by_cases e : m=.box
    · subst m
      rw [Keys.key,write,mode,put,dif_pos rfl]
      rfl
    · have q : mode m≠0 := fun h => e ((mode_eq m .box).mp h)
      rw [Keys.key,write,put,dif_neg q]
      cases m <;> first | rfl | contradiction
  | _ => rfl

theorem pure_body (f : Formula (Fin 1)) :
    (∀ g ∈ parts f, ¬ blocked g=true) ↔ ∃ φ : BForm, f=embed (Fin 1) φ := by
  constructor
  · induction f with
    | atom p => exact fun _ => ⟨.atom p,rfl⟩
    | neg f ih | next f ih =>
      intro h
      obtain ⟨φ,e⟩ := ih (fun _ i => h _ (.tail _ i))
      first
      | exact ⟨.neg φ,by rw [e];rfl⟩
      | exact ⟨.next φ,by rw [e];rfl⟩
    | modal m f ih =>
      intro h
      have z := h _ (.head _)
      cases m with
      | box =>
        obtain ⟨φ,e⟩ := ih (fun _ i => h _ (.tail _ i))
        exact ⟨.box φ,by rw [e];rfl⟩
      | _ => exact False.elim (z rfl)
    | both f g ih jh | untilF f g ih jh =>
      intro h
      obtain ⟨φ,e⟩ := ih (fun _ i => h _ (.tail _ (List.mem_append_of_mem_left _ i)))
      obtain ⟨ψ,d⟩ := jh (fun _ i => h _ (.tail _ (List.mem_append_of_mem_right _ i)))
      first
      | exact ⟨.conj φ ψ,by rw [e,d];rfl⟩
      | exact ⟨.untilF φ ψ,by rw [e,d];rfl⟩
  · rintro ⟨φ,rfl⟩ g i
    rw [Fragment.part_map] at i
    obtain ⟨ψ,_,rfl⟩ := List.mem_map.mp i
    cases ψ <;> intro z <;> contradiction

def bodyCheck {I : Type} (f : Formula I) := isZero (concat (fun g => [blocked g]) (parts f))

theorem bodyCheck_iff (f : Formula (Fin 1)) :
    bodyCheck f=true ↔ ∃ φ : BForm, f=embed (Fin 1) φ := by
  rw [bodyCheck,zeros,pure_body]

theorem bodyK {f : X → Formula (Fin 1)} (h : K n a (fun x => packet (f x))) :
    Bit n a (fun x => bodyCheck (f x)) := by
  have l : Listed n a (A:=fun _ => Formula (Fin 1)) (fun _ => Keys.key)
      (fun x => parts (f x)) := h.formulaColumns
  have s := Fragment.starts_bit l.item.snd [true,true,true,false,true]
  exact (l.flat (o:=fun _ g => [blocked g])
    (s.eq (fun z => blocking z.2.val))).isZero

def pureCheck (x : Word) :=
  match Parser.parse (shrink x) with
  | none => false
  | some v => decide (v.extra=0) && bodyCheck v.formula

theorem pureCheck_packet {x : Word} {f : Formula (Fin 1)} (e : shrink x=packet f) :
    pureCheck x=bodyCheck f := by
  rw [pureCheck,e,Parser.roundtrip 0 f]
  rfl

theorem pureCheck_iff (x : Word) : pureCheck x=true ↔ Pure x := by
  rw [pure_iff]
  constructor
  · intro h
    unfold pureCheck at h
    cases u : Parser.parse (shrink x) with
    | none => rw [u] at h;contradiction
    | some v =>
      obtain ⟨m,f⟩ := v
      rw [u] at h
      obtain ⟨e,k⟩ := Bool.and_eq_true _ _ |>.mp (show (decide (m=0) && bodyCheck f)=true from h)
      have p := of_decide_eq_true e
      subst m
      obtain ⟨g,w⟩ := (bodyCheck_iff f).mp k
      exact ⟨g,((Parser.parse_iff ..).mp u).trans (congrArg packet w)⟩
  · rintro ⟨f,e⟩
    rw [pureCheck_packet e,bodyCheck_iff]
    exact ⟨f,rfl⟩

instance pureDecidable (x : Word) : Decidable (Pure x) :=
  decidable_of_iff (pureCheck x=true) (pureCheck_iff x)

theorem pureBit (h : K n a b) : Bit n a (fun x => pureCheck (b x)) := by
  have c := shrinkK h
  apply K.byCases (Fragment.header c)
  · let Y := {x // Fragment.one (shrink (b x))=true}
    have valid (y : Y) := (Fragment.one_iff _).mp y.property
    let f (y : Y) := Classical.choose (valid y)
    have e (y : Y) : shrink (b y.val)=packet (f y) := Classical.choose_spec (valid y)
    have good := (c.pull (fun y : Y => y.val)).eq e
    exact K.eq (bodyK (f:=f) good) (fun y => congrArg (fun d => [d]) (pureCheck_packet (e y)).symm)
  · let Y := {x // Fragment.one (shrink (b x))=false}
    refine ((h.pull (fun y : Y => y.val)).lit [false]).eq (fun y => ?_)
    have z : ¬ pureCheck (b y.val)=true := by
      intro q
      obtain ⟨f,p⟩ := (pure_iff _).mp ((pureCheck_iff _).mp q)
      have g := (Fragment.one_iff _).mpr ⟨_,p⟩
      rw [y.property] at g
      contradiction
    exact congrArg (fun d => [d]) (Bool.eq_false_iff.mpr z).symm

theorem pureTest : Testable List.length (fun x : Word => x) Pure :=
  ⟨pureCheck,pureBit (K.source (.id List.length)),pureCheck_iff⟩

theorem extract (h : ∀ x, Pure (a x)) :
    ∃ φ : X → BForm, Input (fun x => (a x).length) a φ ∧
      ∀ x, shrink (a x)=packet (embed (Fin 1) (φ x)) := by
  let v x := (pure_iff _).mp (h x)
  let φ x := Classical.choose (v x)
  have e (x : X) : shrink (a x)=packet (embed (Fin 1) (φ x)) := Classical.choose_spec (v x)
  have s := K.source (a:=a) (.id (fun x => (a x).length))
  exact ⟨φ,⟨(shrinkK s).eq e,fun x => by rw [← e x];exact shrink_length _⟩,e⟩

end Foundations.Machine.Bounded.History
