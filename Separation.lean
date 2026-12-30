import FourValued

set_option autoImplicit false
namespace Foundations.Separation
open Foundations.FourValued
open Foundations.FourValued.Form
variable {A : Type}
abbrev View (A : Type) := List (A × Bool)
abbrev Task (A : Type) := Val A × Bool
abbrev Sample (A : Type) := Val A × Bool × Bool

def mirror (v : Val A) : Val A := fun a s => !v a (!s)

theorem mirror_twice (v : Val A) : mirror (mirror v) = v := by
  funext a s
  simp [mirror]

theorem dual (v : Val A) (p : Form A) :
    Holds v (neg p) ↔ ¬Holds (mirror v) p := by
  induction p with
  | lit => simp [Holds,neg,mirror]
  | bit => simp [Holds,neg]
  | disj a b ia ib => simp only [neg,Holds,ia,ib,not_or]
  | conj a b ia ib =>
    simp only [neg,Holds,ia,ib]
    constructor
    · exact fun h t => h.elim (fun f => f t.1) (fun f => f t.2)
    · intro h
      by_cases ha : Holds (mirror v) a
      · exact .inr (fun hb => h ⟨ha,hb⟩)
      · exact .inl ha

def See (L : View A) : Form A → Prop
  | lit a s => (a,s) ∈ L
  | bit _ => True
  | conj a b | disj a b => See L a ∧ See L b

def LEv (L : View A) (u v : Val A) : Prop :=
  ∀ x ∈ L, u x.1 x.2 = true → v x.1 x.2 = true

theorem mono {L : View A} {u v : Val A} (le : LEv L u v)
    (p : Form A) (h : See L p) : Holds u p → Holds v p := by
  induction p with
  | lit a s => exact le (a,s) h
  | bit => exact id
  | conj _ _ ia ib => exact fun e => ⟨ia h.1 e.1, ib h.2 e.2⟩
  | disj _ _ ia ib => exact Or.imp (ia h.1) (ib h.2)

def cube (u : Val A) : View A → Form A
  | [] => bit true
  | x::xs => conj (if u x.1 x.2 then lit x.1 x.2 else bit true) (cube u xs)

theorem cube_spec (u v : Val A) (L : View A) :
    Holds v (cube u L) ↔ LEv L u v := by
  induction L with
  | nil => simp [cube,Holds,LEv]
  | cons x xs ih =>
    cases h : u x.1 x.2 <;> simp [cube,Holds,h,ih,LEv]

theorem cube_uses (u : Val A) (L : View A) :
    ∀ K, (∀ x ∈ L, x ∈ K) → See K (cube u L) := by
  induction L with
  | nil => exact fun _ _ => trivial
  | cons x xs ih =>
    intro K sub
    refine And.intro ?_ (ih K fun y h => sub y (List.mem_cons_of_mem x h))
    cases e : u x.1 x.2
    · simp [e,See]
    · simp only [e,if_true,See]
      exact sub x (List.mem_cons_self ..)

def lower (L : View A) : List (Task A) → Form A
  | [] => bit false
  | r::rs => disj (if r.2 then cube r.1 L else bit false) (lower L rs)

theorem lower_uses (L : View A) (rs : List (Task A)) : See L (lower L rs) := by
  induction rs with
  | nil => exact trivial
  | cons r rs ih =>
    cases h : r.2 <;> simp [lower,See,h,ih,cube_uses r.1 L L (fun _ m => m)]

theorem lower_spec (L : View A) (rs : List (Task A)) (v : Val A) :
    Holds v (lower L rs) ↔ ∃ r ∈ rs, r.2 = true ∧ LEv L r.1 v := by
  induction rs with
  | nil => simp [lower,Holds]
  | cons r rs ih => cases h : r.2 <;> simp [lower,h,Holds,cube_spec,ih]

def Fits (rs : List (Task A)) (p : Form A) :=
  ∀ r ∈ rs, Holds r.1 p ↔ r.2 = true

def Separates (L : View A) (rs : List (Task A)) :=
  ∀ u ∈ rs, ∀ w ∈ rs, u.2 = true → w.2 = false →
    ∃ x ∈ L, u.1 x.1 x.2 = true ∧ w.1 x.1 x.2 = false

theorem necessary {L : View A} {rs : List (Task A)} {p : Form A}
    (s : See L p) (h : Fits rs p) : Separates L rs := by
  intro u hu w hw a b
  apply Classical.byContradiction
  intro no
  have le : LEv L u.1 w.1 := by
    intro x hx ok
    cases e : w.1 x.1 x.2
    · exact False.elim (no ⟨x,hx,ok,e⟩)
    · rfl
  have bad := (h w hw).mp (mono le p s ((h u hu).mpr a))
  simp [b] at bad

theorem sufficient {L : View A} {rs : List (Task A)} (sep : Separates L rs) :
    Fits rs (lower L rs) := by
  intro w hw
  rw [lower_spec]
  constructor
  · rintro ⟨u,hu,a,le⟩
    cases e : w.2
    · obtain ⟨x,m,t,f⟩ := sep u hu w hw a e
      have := le x m t
      simp [f] at this
    · rfl
  · exact fun h => ⟨w,hw,h,fun _ _ e => e⟩

theorem least {L : View A} {rs : List (Task A)} {p : Form A}
    (s : See L p) (h : Fits rs p) : Entails (lower L rs) p := by
  intro v hv
  obtain ⟨r,hr,a,le⟩ := (lower_spec L rs v).mp hv
  exact mono le p s ((h r hr).mpr a)

def double : List (Sample A) → List (Task A)
  | [] => []
  | r::rs => (r.1,r.2.1)::(mirror r.1,!r.2.2)::double rs

def Exact (rs : List (Sample A)) (p : Form A) :=
  ∀ r ∈ rs, (Holds r.1 p ↔ r.2.1 = true) ∧ (Holds r.1 (neg p) ↔ r.2.2 = true)

theorem doubling (rs : List (Sample A)) (p : Form A) :
    Exact rs p ↔ Fits (double rs) p := by
  induction rs with
  | nil => simp [Exact,double,Fits]
  | cons r rs ih =>
    have d : (Holds r.1 (neg p) ↔ r.2.2 = true) ↔
        (Holds (mirror r.1) p ↔ (!r.2.2) = true) := by
      cases r.2.2 <;> simp [dual]
    simp only [double,Exact,Fits,List.forall_mem_cons] at ih ⊢
    rw [ih,d,and_assoc]

theorem exact_language (L : View A) (rs : List (Sample A)) :
    (∃ p, See L p ∧ Exact rs p) ↔ Separates L (double rs) := by
  constructor
  · rintro ⟨p,s,h⟩
    exact necessary s ((doubling rs p).mp h)
  · exact fun h => ⟨_,lower_uses L _,(doubling rs _).mpr (sufficient h)⟩

theorem exact_least {L : View A} {rs : List (Sample A)} {p : Form A}
    (s : See L p) (h : Exact rs p) : Entails (lower L (double rs)) p :=
  least s ((doubling rs p).mp h)

-- Distinguish what every extension is forced to do at an unlabelled point.
def Excludes (L : View A) (rs : List (Task A)) (v : Val A) : Prop :=
  ∃ w ∈ rs, w.2 = false ∧ LEv L v w.1

theorem must_true {L : View A} {rs : List (Task A)} (sep : Separates L rs)
    (v : Val A) :
    (∀ p, See L p → Fits rs p → Holds v p) ↔ Holds v (lower L rs) :=
  ⟨fun h => h _ (lower_uses L _) (sufficient sep), fun t _ s h => least s h _ t⟩

theorem must_false {L : View A} {rs : List (Task A)} (sep : Separates L rs)
    (v : Val A) :
    (∀ p, See L p → Fits rs p → ¬Holds v p) ↔ Excludes L rs v := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    let p := disj (lower L rs) (cube v L)
    have vis : See L p := ⟨lower_uses _ _,cube_uses v L L fun _ e => e⟩
    have ok : Fits rs p := by
      intro w hw
      constructor
      · intro t
        rcases t with a|b
        · exact (sufficient sep w hw).mp a
        · cases e : w.2
          · exact False.elim (no ⟨w,hw,e,(cube_spec ..).mp b⟩)
          · rfl
      · exact fun t => Or.inl ((sufficient sep w hw).mpr t)
    exact h p vis ok (Or.inr ((cube_spec ..).mpr fun _ _ t => t))
  · rintro ⟨w,hw,a,le⟩ p s h t
    have z := (h _ hw).mp (mono le p s t)
    simp [a] at z

theorem ambiguous {L : View A} {rs : List (Task A)} (sep : Separates L rs)
    (v : Val A) (lo : ¬Holds v (lower L rs)) (hi : ¬Excludes L rs v) :
    ∃ p q, See L p ∧ See L q ∧ Fits rs p ∧ Fits rs q ∧ ¬Holds v p ∧ Holds v q := by
  apply Classical.byContradiction
  intro no
  apply hi
  apply (must_false sep v).mp
  exact fun q s h t => no ⟨_,q,lower_uses _ _,s,sufficient sep,h,lo,t⟩
end Foundations.Separation
