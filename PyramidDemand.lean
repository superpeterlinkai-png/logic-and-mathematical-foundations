import PyramidRay
import SevenLower

/-!
# Arbitrarily large multiplicity at the power-of-two budget

With p bits, use p−1 low bits twice. There are 2^(p−1) high exits
and 2^(p−1)−1 low exits. One low successor remains for the zero code.
The final, fresh letter records which copy answered each pulse.
-/
set_option autoImplicit false
namespace Foundations.Pyramid
open Recall Recall.BForm Blocks BinaryTree
open Higher (may extraCheck chain markedCodes extra_resources extra_extent extra_quiet)
open Spectrum (R)
open ThreeProbe (Bound)
variable {H : Type} {s : Slice H} {v : Val H} {h x : H} {p r i n k t : Nat}

def lowCount (p : Nat) := 2^p-1

theorem low_lt (p : Nat) : lowCount p<2^p := by
  have h : 0<2^p := Nat.pow_pos (by decide)
  unfold lowCount
  omega

theorem slots (p : Nat) : 2^p+lowCount p+1=2^(p+1) := by
  have h : 0<2^p := Nat.pow_pos (by decide)
  rw [Nat.pow_succ,lowCount]
  omega

def demand (p n : Nat) :=
  alarm (extraCheck (p-1) (lowCount (p-1))) (p-1) p n

theorem extra_depth (u : 0<p) (r : Nat) : Encoding.depth (extraCheck p r)=r+2 := by
  have tag (j a : Nat) : Encoding.depth (LogCheck.tag j a)=0 := by
    induction a with
    | zero => rfl
    | succ a ih => cases d : j.testBit a <;> simp [LogCheck.tag,d,Encoding.depth,ih]
  have bits (a : Nat) : Encoding.depth (LogCheck.bits a)≤1 := by
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih => simp [LogCheck.bits,implies,Encoding.depth];omega
  have one : Encoding.depth (LogCheck.bits p)=1 := by
    cases p with
    | zero => omega
    | succ p =>
      have z := bits p
      simp [LogCheck.bits,implies,Encoding.depth];omega
  have ladder (a : Nat) : Encoding.depth (chain p a)=a+2 := by
    induction a with
    | zero => simp [chain,always,sometimes,truth,implies,Encoding.depth,one]
    | succ a ih =>
      simp [chain,FibArity.possible,always,sometimes,truth,implies,Encoding.depth,tag,ih]
  have high (a : Nat) : Encoding.depth (markedCodes p a)≤1 := by
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      simp [markedCodes,FibArity.possible,Encoding.depth,tag];omega
  have z := high (2^p)
  simp [extraCheck,always,sometimes,truth,implies,Encoding.depth,tag,ladder];omega

theorem demand_shape (l : 2≤p) (n : Nat) :
    (scopes (demand p n)).length=2^p+p ∧
    Encoding.depth (demand p n)=2^(p-1)+2 ∧ BitSyntax.extent (demand p n)=p+1 ∧
    ThreeSingle.negCount true (demand p n)=2^p := by
  cases p with
  | zero => omega
  | succ p =>
    have b := alarm_shape (extraCheck p (lowCount p)) p (p+1) n (Nat.lt_succ_self _)
      (extra_extent p _)
    obtain ⟨e,q,_⟩ := extra_resources p (lowCount p)
    rw [e,extra_depth (by omega : 0<p) _,q] at b
    have w := slots p
    simp only [demand,Nat.succ_sub_one]
    unfold lowCount at *
    omega

theorem persistent (e : dst s v (extraCheck p r) i h) (l : i≤t) :
    dst s v (extraCheck p r) t h :=
  (glob ..).mpr fun j u => (glob ..).mp e j (Nat.le_trans l u)

theorem test_guard (m : Memory s) (z : Branches (2^(p+1)) s) :
    Guard s v (extraCheck p (lowCount p)) p := by
  refine ⟨fun _ _ e _ u _ d => extra_quiet m (persistent e u) d,?_⟩
  intro i x e t l j y w d rel
  obtain ⟨f,u,g,avoid⟩ := Higher.extra_ports m (low_lt p) (persistent e l)
  exact one_spare m z (slots p) rel f u g
    (fun b r => avoid b x (persistent e (Nat.le.step l)) ((m.eqv _).symm r))
    (fun b r => avoid b y (persistent w d) ((m.eqv _).symm r))

theorem necessary (l : 2≤p) (m : Memory s) (z : Branches (2^p) s) (u : Bound s h n k)
    (e : dst s v (demand p n) 0 h) : n+1≤k := by
  cases p with
  | zero => omega
  | succ p => exact multiplicity m (test_guard m z) u e

theorem low_chain (x : Fork p) (a : ¬values p p t x) (q : r<2^p) :
    dst (R _) (values p) (chain p r) t x := by
  induction r generalizing t x with
  | zero =>
    intro y d
    refine ⟨?_,(glob ..).mpr fun j _ => synced _ _ _⟩
    show ¬values p p t y
    simpa only [values,same_draw x y d] using a
  | succ r ih =>
    obtain ⟨y,e,w,g⟩ := pick_low x a q
    exact (may ..).mpr ⟨y,e,w,(glob ..).mpr fun j l =>
      ih y (g j l y (((Spectrum.memory _).eqv _).refl _)) (by omega)⟩

theorem test_model (p t : Nat) :
    dst (R _) (values p) (extraCheck p (lowCount p)) t (stem p) := by
  refine (glob ..).mpr fun j _ => ⟨stem_tag _ _,low_chain _ (stem_low _ _) (low_lt p),?_⟩
  apply (Higher.codes_iff ..).mpr
  intro i h
  obtain ⟨y,e,u,w⟩ := pick_high (stem p) j h
  exact ⟨y,e,u,(LogCheck.tags ..).mp w⟩

theorem model (p n : Nat) :
    ∃ x, dst (copies (R (2^(p+1))) n) (mark (values p) (p+1) n) (demand (p+1) n) 0 x := by
  obtain ⟨x,e,c⟩ := Higher.extra_cut (test_model p n)
  have m := Spectrum.memory (2^(p+1))
  exact ⟨(x,0),alarm_model m (Nat.lt_succ_self p) (extra_extent p _) (test_model p) e c
    (fun t u => extra_quiet m (test_model p t) (past m _ _ _ _ u e))⟩

theorem demand_sat (l : 2≤p) (n : Nat) : FibExt.Sat (demand p n) := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨x,e⟩ := model p n
    exact ⟨_,_,_,x,copy_memory (Spectrum.memory _) _,e⟩

theorem exact_bound (l : 2≤p) (n k : Nat) :
    (∃ (A : Type) (s : Slice A) (x : A) (v : Val A),
      Memory s ∧ Branches (2^p) s ∧ (∀ t, Bound s x t k) ∧ dst s v (demand p n) 0 x) ↔ n+1≤k := by
  refine ⟨fun ⟨_,_,_,_,m,z,b,e⟩ => necessary l m z (b n) e,?_⟩
  intro e
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨x,d⟩ := model p n
    exact ⟨_,_,x,_,copy_memory (Spectrum.memory _) _,copy_branches (branch_limit p) n,
      copy_bound (separated p) e x,d⟩

end Foundations.Pyramid
