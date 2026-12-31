import RetainQuant
set_option autoImplicit false
namespace Foundations.Machine.Query
open Tableau Retain
variable {I A : Type}

/-- The exponent belongs to the compiled program, not to its input. -/
structure Code (I : Type) where
  prog : Retain.Test I
  power : Nat

def conj (a b : Code I) : Code I :=
  ⟨gate false a.prog b.prog,max a.power b.power + 1⟩
def flip (a : Code I) : Code I := ⟨Retain.neg a.prog,a.power+1⟩
def imp (a b : Code I) := flip (conj a (flip b))
def iffG (a b : Code I) := conj (imp a b) (imp b a)

def checkAll [DecidableEq I] (i : I) (a : Code (Option I)) : Code I :=
  ⟨Retain.all i a.prog,a.power+4⟩
def checkSome [DecidableEq I] (i : I) (a : Code (Option I)) : Code I :=
  ⟨Retain.any i a.prog,a.power+2⟩

def Proves (N : Nat) (a : Code I) (d : Data I) (P : Prop) :=
  ∃ b, Fast N a.power a.prog d b ∧ (b=true ↔ P)

variable {N : Nat} {d : Data I} {a b : Code I} {P Q : Prop}

theorem Proves.change (h : Proves N a d P) (e : P ↔ Q) : Proves N a d Q :=
  let ⟨v,c,w⟩ := h; ⟨v,c,w.trans e⟩

theorem Proves.fast [Decidable P] (h : Proves N a d P) :
    Fast N a.power a.prog d (decide P) := by
  obtain ⟨v,c,w⟩ := h
  rw [← Bool.eq_iff_iff.mpr (w.trans (decide_eq_true_iff _).symm)]
  exact c

theorem Proves.and (x : Proves N a d P) (y : Proves N b d Q) (h : 64 ≤ N) :
    Proves N (conj a b) d (P ∧ Q) := by
  obtain ⟨v,c,w⟩ := x
  obtain ⟨u,r,s⟩ := y
  exact ⟨_,Fast.conj c r h,by simp [w,s]⟩

theorem Proves.not (x : Proves N a d P) (h : 64 ≤ N) :
    Proves N (flip a) d (¬P) := by
  obtain ⟨v,c,w⟩ := x
  exact ⟨_,Fast.flip c h,by rw [Bool.not_eq_true',← Bool.not_eq_true,w]⟩

theorem Proves.implies (x : Proves N a d P) (y : Proves N b d Q) (h : 64 ≤ N) :
    Proves N (imp a b) d (P → Q) :=
  (((x.and (y.not h) h).not h)).change ⟨fun z e => Classical.byContradiction fun v => z ⟨e,v⟩,
    fun z u => u.2 (z u.1)⟩

theorem Proves.iff (x : Proves N a d P) (y : Proves N b d Q) (h : 64 ≤ N) :
    Proves N (iffG a b) d (P ↔ Q) :=
  ((x.implies y h).and (y.implies x h) h).change ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩

structure Range (N : Nat) (d : Data I) (i : I) (key : A → Word) : Prop where
  encoded : ∃ l : List A, d i = Sweep.pack key l ∧ ∀ x, x ∈ l
  fits : (d i).length ≤ N

variable {i : I} {key : A → Word}

theorem Range.up (r : Range N d i key) (w : Word) :
    Range N (add d w) (some i) key := ⟨r.encoded,r.fits⟩

variable [DecidableEq I] {t : Code (Option I)} {p : A → Prop}

theorem Range.every (r : Range N d i key)
    (u : ∀ x, Proves N t (add d (key x)) (p x)) (h : 64 ≤ N) :
    Proves N (checkAll i t) d (∀ x, p x) := by
  let _ : DecidablePred p := fun _ => Classical.propDecidable _
  obtain ⟨l,e,c⟩ := r.encoded
  refine ⟨_,all_run h i key l (fun x => (decide (p x),0)) e r.fits (fun x => (u x).fast),?_⟩
  simp only [Meter.all_iff,decide_eq_true_eq]
  exact ⟨fun z x => z x (c x),fun z x _ => z x⟩

theorem Range.some (r : Range N d i key)
    (u : ∀ x, Proves N t (add d (key x)) (p x)) (h : 64 ≤ N) :
    Proves N (checkSome i t) d (∃ x, p x) := by
  let _ : DecidablePred p := fun _ => Classical.propDecidable _
  obtain ⟨l,e,c⟩ := r.encoded
  refine ⟨_,any_run h i key l (fun x => (decide (p x),0)) e r.fits (fun x => (u x).fast),?_⟩
  simp only [Meter.some_iff,decide_eq_true_eq]
  exact ⟨fun ⟨x,_,b⟩ => ⟨x,b⟩,fun ⟨x,b⟩ => ⟨x,c x,b⟩⟩

end Foundations.Machine.Query
