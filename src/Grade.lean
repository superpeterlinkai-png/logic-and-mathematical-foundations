import Levels
import Integration
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Grade
open Agency Tableau Polynomial Support Coverage Levels
attribute [local instance] Enum.eqDec Enum.allDec Enum.someDec columnEnum readDec actDec domDec
  testDec goodDec linkDec passDec sameDec jointDec cohDec
variable {I K : Type} [DecidableEq I] [Enum I] {u : Holders I} {f : Formula I}
variable [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K] [DecidableEq K] [Enum K]
local infix:50 " ≼ " => Below
variable {t d : K}
abbrev Weights (u : Holders I) (f : Formula I) (K : Type) := Point u f → Point u f → K

def grade (r : Weights u f K) :=
  total (fun x => if readBit x.val.2 f then score (cells u f) pass r x else 0) (points u f)

theorem cert (o : Ordered K) (p : Prime t) (r : Weights u f K) :
    t ≼ grade r ↔
    ∃ x : Point u f, Live (cells u f) (graph (cells u f) r t) pass x ∧ readBit x.val.2 f := by
  rw [grade,cutTotal o p]
  constructor
  · rintro ⟨x,_,h⟩
    split at h
    · exact ⟨x,(score_iff _ _ _ o p x).mp h,by assumption⟩
    · exact False.elim (p.proper (o _ _ h (le0 _)))
  · rintro ⟨x,l,b⟩
    refine ⟨x,points_cover x,?_⟩
    rw [if_pos b]
    exact (score_iff _ _ _ o p x).mpr l

theorem reliable (o : Ordered K) (p : Prime t) (r : Weights u f K)
    (soundEdge : ∀ x y, r x y ≠ 0 → Coherent x y) (e : t ≼ grade r) : Sat f := by
  have sub : ∀ x y, graph (cells u f) r t x y → edge u f x y :=
    (cells u f).max_greatest _ _ ((cells u f).max_lifts _) fun x y a =>
      soundEdge x y (fun z => p.proper (o _ _ (z ▸ a.1) (le0 _)))
  obtain ⟨x,h,b⟩ := (cert o p r).mp e
  exact (tableau_iff u f).mpr ⟨x,Levels.monotone _ _ sub x h,b⟩

theorem nonzero (o : Ordered K) (top : Top K) (fl : Floor d) (r : Weights u f K)
    (soundEdge : ∀ x y, r x y ≠ 0 → Coherent x y) (h : grade r ≠ 0) : Sat f := by
  obtain ⟨t,p,l,_⟩ := Cuts.separates o top fl Enum.vals Enum.all
    (x:=grade r) (y:=0) (fun e => h (o _ _ e (le0 _)))
  exact reliable o p r soundEdge l

def uniform (u : Holders I) (f : Formula I) (b : K) : Weights u f K :=
  fun x y => if Coherent x y then b else 0

theorem uniform_iff (o : Ordered K) (p : Prime t) (u : Holders I) (f : Formula I) (b : K) :
    t ≼ grade (uniform u f b) ↔ t ≼ b ∧ Sat f := by
  constructor
  · intro h
    refine ⟨?_,reliable o p _ (by intro x y n; apply Classical.byContradiction;intro nh; simp [uniform,nh] at n) h⟩
    obtain ⟨x,⟨_,l,_,w⟩,_⟩ := (cert o p _).mp h
    obtain ⟨y,_,_,a,_⟩ := (w x l).1
    unfold uniform at a
    split at a
    · exact a
    · exact False.elim (p.proper (o _ _ a (le0 _)))
  · rintro ⟨le,s⟩
    obtain ⟨x,h,z⟩ := (tableau_iff u f).mp s
    refine (cert o p _).mpr ⟨x,Levels.monotone _ _ ?_ x h,z⟩
    exact (cells u f).max_greatest _ _ ((cells u f).max_lifts Coherent)
      fun a v g => by rw [uniform,if_pos g.1]; exact le

theorem uniform_eq (o : Ordered K) (top : Top K) (fl : Floor d)
    (i : I) (f : Formula I) (b : K) :
    grade (uniform (holders i) f b) = if decideDTDS i f then b else 0 := by
  have step : ∀ t : K, Prime t →
      (t ≼ grade (uniform (holders i) f b) ↔ t ≼ (if decideDTDS i f then b else 0)) := by
    intro a p
    rw [uniform_iff o p,←decideDTDS_iff i]
    split
    · rename_i e; simp [e]
    · rename_i n; simp [n,show ¬a ≼ (0:K) from fun z => p.proper (o _ _ z (le0 _))]
  exact o _ _ ((Cuts.byCuts o top fl Enum.vals Enum.all).mpr fun a p => (step a p).mp)
    ((Cuts.byCuts o top fl Enum.vals Enum.all).mpr fun a p => (step a p).mpr)

theorem synthesis {k m : Nat} (o : Ordered K) (top : Top K) (fl : Floor d) (i : I)
    (a : TraceGame.Finite k m) (b : K) (nz : b ≠ 0) :
    grade (uniform (holders i) (Encoding.embed I (Blocks.encode a)) b) = 0 ↔
      TraceGame.Realizable a := by
  rw [uniform_eq o top fl,←Integration.negative i]
  split
  · rename_i h; simp [h,nz]
  · rename_i h; simp [h]

end Foundations.Grade
