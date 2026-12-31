import Encoding
import Strategy
import Canonical
set_option autoImplicit false
namespace Foundations.Decision
open TraceGame Recall Blocks Encoding Singleton Repair
variable {k m : Nat} {I H : Type}

/-- The same source instance reduces to every nonempty finite agent signature. -/
theorem simulates [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    Tableau.decideDTDS i (embed I (encode f)) = true ↔ Avoid f :=
  (Tableau.decideDTDS_iff ..).trans ((sat_tree i f).trans (tree_iff f))

def one : BForm → F
  | .atom j => .atom j
  | .neg a => .neg (one a)
  | .conj a b => .meet (one a) (one b)
  | .box a => .app (.modal .box) (one a)
  | .next a => .app .next (one a)
  | .untilF a b => .untilF (one a) (one b)

theorem unaffected (a : BForm) : erase (one a) = one a := by
  induction a <;> simp [one,erase,reduceOp,reduceRel, *]

theorem atOne (s : Auxiliary H) (v : Recall.Val H) (a : BForm) (t : Nat) (h : H) :
    eval s v (one a) t h ↔ dst (s.r .box) v a t h := by
  induction a generalizing t h <;> simp_all only [one,eval,dst]

theorem remembers (s : Auxiliary H) : Memory (s.r .box) :=
  ⟨s.eqv .box (by intro n; cases n), fun t h k p => s.d1 t h k (s.d3sub t h k (s.d4 t h k p))⟩

def trivialFrame (h : H) {r : Slice H} (b : Memory r) : Auxiliary H where
  inhabited := ⟨h⟩
  r := fun _ => r
  eqv := fun _ _ => b.eqv
  d1 := fun _ _ _ x => x
  d2 := fun t _ k p => ⟨k,p,(b.eqv t).refl _⟩
  d3sub := fun _ _ _ p => p
  d4 := b.back
  d5 := fun _ _ _ p => p
  d6 := fun t a => ⟨a,(b.eqv t).refl _⟩
  d7 := fun t _ _ _ p q => (b.eqv t).trans p q
  d8 := fun t _ _ _ p q => (b.eqv t).trans p q

def sentence (f : Finite k m) := F.neg (one (encode f))

theorem repaired (f : Finite k m) : Repaired (sentence f) ↔ ¬Avoid f := by
  rw [← tree_iff]
  constructor
  · rintro pf ⟨S,r,v,h,a⟩
    let M := trivialFrame h a.mem
    have valid := repaired_sound pf S M (fun _ _ _ p => p) v 0 h
    exact valid ((atOne M v (encode f) 0 h).mpr ((encode_iff _ a.mem).mpr a))
  · intro no
    apply Classical.byContradiction
    intro n
    obtain ⟨S,s,v,h,_,p⟩ := Canonical.exact_countermodel n
    have u : eval s v (one (encode f)) 0 h := Classical.byContradiction p
    exact no ⟨S,s.r .box,v,h,(encode_iff _ (remembers s)).mp ((atOne ..).mp u)⟩

theorem original (f : Finite k m) : Provable (sentence f) ↔ ¬Avoid f :=
  (conservative (a := sentence f) (by rw [sentence,erase,unaffected])).symm.trans (repaired f)

theorem shared [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k m) :
    Tableau.decideDTDS i (embed I (encode f)) = false ↔
      Provable (sentence f) ∧ Repaired (sentence f) := by
  rw [original,repaired,and_self,←simulates i]
  simp

end Foundations.Decision
