import ExpSolve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Encoding Recall BitSyntax BinaryTree
variable {X : Type} {n : X → Nat} {a : X → Word} {f : X → BForm}

/- A refinement is checked on the formula recovered from a valid packet.
    On malformed inputs and other signatures the language is false. -/
namespace Refine

def project {I : Type} : Agency.Formula I → BForm
  | .atom j => .atom j
  | .neg u => .neg (project u)
  | .both u v => .conj (project u) (project v)
  | .modal _ u => .box (project u)
  | .next u => .next (project u)
  | .untilF u v => .untilF (project u) (project v)

def form (x : Word) : BForm :=
  match Parser.parse x with
  | none => .atom 0
  | some v => project v.formula

theorem recover (f : BForm) : form (packet (embed (Fin 1) f))=f := by
  rw [form,Parser.roundtrip 0]
  change project (embed (Fin 1) f)=f
  induction f <;> simp only [embed,project, *]

def selected (p : BForm → Bool) : Language := fun x =>
  decide (Packet x) && (p (form x) && Single.language x)

theorem specification (p : BForm → Bool) (x : Word) :
    selected p x=true ↔ ∃ f : BForm, extent f=1 ∧ (scopes f).length≤2 ∧ p f=true ∧
      x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f) := by
  rw [selected,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨f,s,l,rfl⟩,e,z⟩
    rw [recover] at e
    exact ⟨f,s,l,e,rfl,(Interpreted.sat_iff (0 : Fin 1) _).mpr ((single_packet f).mp z)⟩
  · rintro ⟨f,s,l,e,rfl,z⟩
    rw [recover]
    exact ⟨⟨f,s,l,rfl⟩,e,(single_packet f).mpr ((Interpreted.sat_iff (0 : Fin 1) _).mp z)⟩

def UniformCheck (p : BForm → Bool) : Prop :=
  ∀ {X : Type} {n : X → Nat} {a : X → Word} {f : X → BForm},
    Input n a f → Bit n a (fun x => p (f x))

theorem syntax_check {p : BForm → Bool} (u : UniformCheck p) :
    Bit List.length (fun x : Word => x) (fun x => decide (Packet x) && p (form x)) := by
  apply K.byCases fragment
  · let V := {x : Word // decide (Packet x)=true}
    have exactPacket (v : V) : v.val=packet (embed (Fin 1) (form v.val)) := by
      obtain ⟨f,_,_,e⟩ := (of_decide_eq_true v.property : Packet v.val)
      rw [e,recover]
    have src : Input (fun v : V => v.val.length) (fun v => v.val) (fun v => form v.val) :=
      ⟨(K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))).eq exactPacket,
        fun v => Nat.le_of_eq (congrArg List.length (exactPacket v).symm)⟩
    exact K.eq (u src) (fun v => by dsimp only;rw [v.property,Bool.true_and])
  · let V := {x : Word // decide (Packet x)=false}
    have src := K.source (a:=fun v : V => v.val) (.id (fun v => v.val.length))
    exact (src.lit [false]).eq (fun v => by dsimp only;rw [v.property];rfl)

theorem upper {p : BForm → Bool} (u : UniformCheck p) : Single.StandardSpace (selected p) := by
  have bit : Bit List.length (fun x : Word => x) (selected p) := by
    refine ((syntax_check u).and (algorithm_of onFragment)).eq (fun x => ?_)
    dsimp only [language,selected]
    cases decide (Packet x) <;> simp
  obtain ⟨t,q,e,w⟩ := K.fixed bit
  exact Tiny.standardSpace t e w

theorem lower {p : BForm → Bool}
    (accept : ∀ {b f w k}, TwoColumn.SafetyShape f → TwoColumn.ReductionAt b f w k → p f=true)
    (L : Language) (h : Single.StandardSpace L) :
    DTDS.Reduces L (selected p) := by
  obtain ⟨F,g,_,e,_,w⟩ := exact_lower L h
  refine ⟨g,e,fun x => ?_⟩
  obtain ⟨ans,s,r⟩ := w x
  have check : p (form (g x))=true := by rw [r.encoded,recover,accept s r]
  rw [selected,check,Bool.true_and]
  exact ans

end Refine

def exactlyTwo := Refine.selected (fun f => decide ((scopes f).length=2))

theorem exactlyTwo_iff (x : Word) :
    exactlyTwo x=true ↔ ∃ f : BForm, extent f=1 ∧ (scopes f).length=2 ∧
      x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f) := by
  rw [exactlyTwo,Refine.specification]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨f,s,_,e,v⟩ => ⟨f,s,e,v⟩,fun ⟨f,s,e,v⟩ => ⟨f,s,Nat.le_of_eq e,e,v⟩⟩

/-- A box always starts with tag 3. The column pass includes repeated
    occurrences, even when their raw formula keys are identical. -/
def boxMark : BForm → Word
  | .box _ => [true]
  | _ => []

theorem box_count (f : BForm) :
    Front.concat boxMark (Layers.parts f) = Front.bars (scopes f).length := by
  induction f <;> simp only [Layers.parts,Front.concat,Front.concat_append,scopes,boxMark,
    List.length_append,List.length_cons,List.nil_append,List.singleton_append,← Poly.bars_cat, *]
  all_goals rfl

theorem K.scopeCount (h : K n a (fun x => packet (embed (Fin 1) (f x)))) :
    K n a (fun x => Front.bars (scopes (f x)).length) := by
  have u : Listed n a (A:=fun _ => BForm) (fun _ => PrintLower.raw)
      (fun x => Layers.parts (f x)) := h.columns
  have v := Fragment.starts_bit u.item.snd (unary 3 [])
  have branch := v.ite (u.item.lit [true]) (u.item.lit [])
  refine (u.flat (o:=fun _ => boxMark) (branch.eq ?_)).eq (fun _ => box_count _)
  intro z
  dsimp only
  cases z.2.val <;> rfl

theorem exactlyTwo_complete : Complete exactlyTwo := by
  refine ⟨Refine.upper ?_,Refine.lower (fun _ r => decide_eq_true r.two.1)⟩
  intro X n a f h
  exact h.text.scopeCount.sameBars (v:=fun _ => 2) (h.text.lit (Front.bars 2))

end Foundations.Machine.Bounded
