/- Non-vacuous consequence under incomplete semantic specifications.
   A state is a JOINT reading.  The lower and upper predicates range over
   states, not over truth values of an isolated sentence. -/
set_option autoImplicit false
namespace Foundations.Reading
variable {W I C : Type}

def Includes (S T : W → Prop) : Prop := ∀ x, S x → T x
def Between (L H T : W → Prop) : Prop := Includes L T ∧ Includes T H
def Live (T A : W → Prop) : Prop := ∃ x, T x ∧ A x
def Follows (T A B : W → Prop) : Prop := ∀ x, T x → A x → B x
def Supports (T A B : W → Prop) : Prop := Live T A ∧ Follows T A B
def Exception (T A B : W → Prop) : Prop := ∃ x, T x ∧ A x ∧ ¬ B x
def Every (L H : W → Prop) (P : (W → Prop) → Prop) : Prop :=
  ∀ T, Between L H T → P T
def SomeTable (L H : W → Prop) (P : (W → Prop) → Prop) : Prop :=
  ∃ T, Between L H T ∧ P T

variable {L H T A B R : W → Prop}

theorem feasible : SomeTable L H (fun _ => True) ↔ Includes L H := by
  constructor
  · rintro ⟨_,⟨l,h⟩,_⟩ x hx
    exact h x (l x hx)
  · exact fun h => ⟨L,⟨fun _ x => x,h⟩,trivial⟩

-- Existence cannot be inferred by checking implication on an empty domain.
theorem every_support (ok : Includes L H) :
    Every L H (fun S => Supports S A B) ↔ Live L A ∧ Follows H A B := by
  constructor
  · exact fun h => ⟨(h L ⟨fun _ x => x,ok⟩).1,(h H ⟨ok,fun _ x => x⟩).2⟩
  · rintro ⟨⟨x,l,a⟩,f⟩ _ ⟨lo,hi⟩
    exact ⟨⟨x,lo x l,a⟩,fun y s => f y (hi y s)⟩

-- A completion that supports the inference needs only one optional row.
theorem some_support (ok : Includes L H) :
    SomeTable L H (fun S => Supports S A B) ↔
      Follows L A B ∧ (∃ w, H w ∧ A w ∧ B w) := by
  constructor
  · rintro ⟨_,⟨l,h⟩,⟨w,s,a⟩,f⟩
    exact ⟨fun x e => f x (l x e),w,h w s,a,f w s a⟩
  · rintro ⟨f,w,hw,a,b⟩
    refine ⟨fun x => L x ∨ x = w, ⟨fun _ l => Or.inl l,?_⟩,⟨w,Or.inr rfl,a⟩,?_⟩
    · rintro x (l|rfl)
      · exact ok x l
      · exact hw
    · rintro x (l|rfl) ax
      · exact f x l ax
      · exact b

-- R is the condition remaining after a premise is withdrawn.
def Changes (S A R B : W → Prop) : Prop := Supports S A B ∧ Exception S R B

theorem every_change (ok : Includes L H) :
    Every L H (fun S => Changes S A R B) ↔
      (Live L A ∧ Follows H A B) ∧ Exception L R B := by
  constructor
  · intro h
    exact ⟨(every_support ok).mp (fun s e => (h s e).1),
      (h L ⟨fun _ x => x,ok⟩).2⟩
  · rintro ⟨k,w,l,a,b⟩ s e
    exact ⟨(every_support ok).mpr k s e,w,e.1 w l,a,b⟩

-- Joint possibility of support and a defeating row in the SAME completion.
theorem some_change (ok : Includes L H) :
    SomeTable L H (fun S => Changes S A R B) ↔
      (Follows L A B ∧ (∃ w, H w ∧ A w ∧ B w)) ∧
        ∃ v, H v ∧ R v ∧ ¬ B v ∧ ¬ A v := by
  constructor
  · rintro ⟨s,t,sup,v,hv,r,b⟩
    exact ⟨(some_support ok).mp ⟨s,t,sup⟩,v,t.2 v hv,r,b,fun a => b (sup.2 v hv a)⟩
  · rintro ⟨p,v,hv,r,b,a⟩
    obtain ⟨s,t,⟨x,u,k⟩,f⟩ := (some_support ok).mpr p
    refine ⟨fun y => s y ∨ y = v, ⟨fun y h => Or.inl (t.1 y h),?_⟩,
      ⟨⟨x,Or.inl u,k⟩,?_⟩,v,Or.inr rfl,r,b⟩
    · rintro y (h|rfl)
      · exact t.2 y h
      · exact hv
    · rintro y (h|rfl) ay
      · exact f y h ay
      · exact (a ay).elim

-- Use when the source explicitly calls for an impossible antecedent.
theorem impossible (ok : Includes L H) :
    Every L H (fun S => ¬ Live S A) ↔ ¬ Live H A := by
  exact ⟨fun h => h H ⟨ok,fun _ x => x⟩,fun h _ e ⟨x,s,a⟩ => h ⟨x,e.2 x s,a⟩⟩

-- Contexts must share one choice ONLY where the correspondence is fixed.
def Uniform (pass : C → I → Prop) : Prop := ∃ c, ∀ i, pass c i
def CoversFailures (pass : C → I → Prop) (tests : I → Prop) : Prop :=
  ∀ c, ∃ i, tests i ∧ ¬ pass c i

theorem blocks {pass : C → I → Prop} {tests : I → Prop}
    (hit : CoversFailures pass tests) : ¬ Uniform pass := by
  rintro ⟨c,p⟩
  obtain ⟨i,_,bad⟩ := hit c
  exact bad (p i)

theorem pointwise_only :
    (∀ i : Bool, ∃ c : Bool, c = i) ∧ ¬ Uniform (fun c i : Bool => c = i) := by
  refine ⟨fun i => ⟨i,rfl⟩,?_⟩
  rintro ⟨c,h⟩
  exact Bool.noConfusion ((h false).symm.trans (h true))

-- Necessity of hypotheses is judged in the declared model class.
theorem strict_effect (effect : Changes T A R B) (weakening : Includes A R) :
    Live T R ∧ ¬ Follows T R B ∧ (∃ x, T x ∧ R x ∧ ¬ A x) := by
  obtain ⟨⟨⟨x,hx,a⟩,f⟩,y,hy,r,b⟩ := effect
  exact ⟨⟨x,hx,weakening x a⟩,fun g => b (g y hy r),
     y,hy,r,fun h => b (f y hy h)⟩
end Foundations.Reading
