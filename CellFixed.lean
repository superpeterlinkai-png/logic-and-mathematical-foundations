import ExpSpace

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation Front
open Poly (Can Num)
open SourceCols (matchesHead)

/-- Require exactly m+1 agents in the original input. -/
def fixed (m : Nat) (K : Language) : Language :=
  fun x => matchesHead (unary (m+1) []) x && K x

theorem header_test (m k : Nat) (x : Word) :
    matchesHead (unary m []) (unary k x)=true ↔ m=k := by
  induction m generalizing k <;> cases k <;> simp [unary,matchesHead, *]

theorem fixed_packet (m : Nat) (K : Language) (f : BForm) :
    fixed m K (packet (embed (Fin (m+1)) f))=K (packet (embed (Fin (m+1)) f)) := by
  rw [fixed,packet,(header_test ..).mpr rfl,Bool.true_and]

theorem fixed_iff (m : Nat) (x : Word) :
    fixed m language x=true ↔ ∃ f : BForm, (scopes f).length≤2 ∧
      x=packet (embed (Fin (m+1)) f) ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [fixed,Bool.and_eq_true,language_iff]
  constructor
  · rintro ⟨h,k,f,l,rfl,s⟩
    have t := Nat.succ.inj ((header_test ..).mp h)
    subst k
    exact ⟨f,l,rfl,s⟩
  · rintro ⟨f,l,rfl,s⟩
    exact ⟨(header_test ..).mpr rfl,m,f,l,rfl,s⟩

theorem fixed_bit {L : Language} (m : Nat) (h : Bit List.length (fun x : Word => x) L) :
    Bit List.length (fun x : Word => x) (fixed m L) :=
  (Fragment.starts_bit (K.source (.id List.length)) (unary (m+1) [])).and h

theorem prepend (m : Nat) (f : BForm) :
    bars m ++ packet (embed (Fin 1) f)=packet (embed (Fin (m+1)) f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bars,List.cons_append,ih]
    change true::unary (m+1) (write (embed (Fin (m+1)) f) []) =
      true::unary (m+1) (write (embed (Fin (m+2)) f) [])
    rw [payload f (m+1) (m+2)]

/-- A fixed number of header ones is printed in addition to the original
    one-agent packet. The same printer covers every input, including epsilon. -/
theorem fixed_exact_lower (m : Nat) (L : Language) (h : Single.StandardSpace L) :
    ∃ (F : Word → BForm) (encode : Word → Word) (q : Nat → Nat),
      Single.AtOrigin encode ∧ IsPoly q ∧
      ∀ x, TwoColumn.SafetyShape (F x) ∧ extent (F x)=1 ∧
        (scopes (F x)).length=2 ∧ depth (F x)=2 ∧
        encode x=packet (embed (Fin (m+1)) (F x)) ∧ (encode x).length≤q x.length ∧
        Single.language (encode x)=L x := by
  obtain ⟨Q,Γ,i,j,u,v,T,p,hp,e⟩ := (Single.standardSpace_iff L).mp h
  let D x := TwoColumn.fromProgram T x
  let r (x : Word) := radius p x.length
  let F x := (D x).formula (r x)
  let code x := bars m ++ (D x).packet (r x)
  have n := Num.poly (radius_poly hp) (Num.length Can.source)
  have out : Single.AtOrigin code := Single.print_origin ((Can.lit _ (bars m)).cat
    (TwoColumn.Print.packet T n (fun _ => by dsimp only [r,radius];omega) Can.source))
  refine ⟨F,code,_,out,.add (.const m) (TwoColumn.polynomial (Alternation.Cell Q Γ) hp),fun x => ?_⟩
  have z := TwoColumn.reduce e x (r x) rfl
  have d : code x=packet (embed (Fin (m+1)) (F x)) := prepend m _
  refine ⟨TwoColumn.Tape.safety _ _,z.single,z.two.1,z.two.2,d,?_,?_⟩
  · dsimp only [code]
    rw [List.length_append,bars_len]
    exact Nat.add_le_add (Nat.le_refl _) z.size
  · rw [d,Bool.eq_iff_iff,on_packet,Interpreted.sat_iff (0 : Fin (m+1))]
    exact z.decision (0 : Fin (m+1))

theorem fixed_lower {K : Language} (m : Nat)
    (agree : ∀ f : BForm, TwoColumn.SafetyShape f → extent f=1 →
      (scopes f).length=2 → depth f=2 →
      K (packet (embed (Fin (m+1)) f))=Single.language (packet (embed (Fin (m+1)) f)))
    (L : Language) (h : Single.StandardSpace L) : DTDS.Reduces L (fixed m K) := by
  obtain ⟨F,code,_,p,_,r⟩ := fixed_exact_lower m L h
  refine ⟨code,p,fun x => ?_⟩
  obtain ⟨s,e,l,d,enc,_,a⟩ := r x
  rw [← a,enc,fixed_packet,agree _ s e l d]

theorem fixed_complete_of (m : Nat) (h : OnFragment) : Complete (fixed m language) := by
  refine ⟨(fixed_bit m (algorithm_of h)).tape.standard,fixed_lower m ?_⟩
  intro f _ _ l _
  have fmt : Packet (packet (embed (Fin (m+1)) f)) := ⟨m,_,Nat.le_of_eq l,rfl⟩
  rw [language,decide_eq_true fmt,Bool.true_and]

theorem fixed_complete (m : Nat) : Complete (fixed m language) :=
  fixed_complete_of m onFragment

end Foundations.Machine.Bounded.History

namespace Foundations.Machine.Bounded.Signed
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation Polarity
open History (fixed fixed_packet header_test fixed_bit fixed_lower)

theorem fixed_iff (m : Nat) (x : Word) :
    fixed m language x=true ↔ ∃ f : BForm, (∃ b, inside b true f) ∧
      x=packet (embed (Fin (m+1)) f) ∧ Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [fixed,Bool.and_eq_true,language_iff]
  constructor
  · rintro ⟨h,k,f,l,rfl,s⟩
    have t := Nat.succ.inj ((header_test ..).mp h)
    subst k
    exact ⟨f,l,rfl,s⟩
  · rintro ⟨f,l,rfl,s⟩
    exact ⟨(header_test ..).mpr rfl,m,f,l,rfl,s⟩

theorem fixed_complete (m : Nat) : Complete (fixed m language) := by
  refine ⟨(fixed_bit m algorithm).tape.standard,fixed_lower m ?_⟩
  intro f _ _ l _
  have fmt : History.Pure (packet (embed (Fin (m+1)) f)) := ⟨m,_,rfl⟩
  have sign := (filter_iff (History.shrink_packet f m)).mpr
    (unique_sign (Nat.le_of_eq l) true)
  rw [language,decide_eq_true fmt,sign,Bool.true_and,Bool.true_and]

end Foundations.Machine.Bounded.Signed


namespace Foundations.Machine.Bounded.History
open Tableau Agency BitSyntax Encoding Recall BinaryTree Alternation
open SourceCols (matchesHead)

/-- The original one-agent filters must see the converted header. -/
def adapt (m : Nat) (L : Language) := fixed m (fun x => L (shrink x))

def Describes (L : Language) (P : BForm → Prop) :=
  ∀ x, L x=true ↔ ∃ f, P f ∧ x=packet (embed (Fin 1) f) ∧ Interpreted.Sat (embed (Fin 1) f)

theorem adapt_iff (m : Nat) {L : Language} {P : BForm → Prop} (s : Describes L P) (x : Word) :
    adapt m L x=true ↔ ∃ f, P f ∧ x=packet (embed (Fin (m+1)) f) ∧
      Interpreted.Sat (embed (Fin (m+1)) f) := by
  rw [adapt,fixed,Bool.and_eq_true,s]
  constructor
  · rintro ⟨p,f,a,e,b⟩
    obtain ⟨k,rfl⟩ := (shrink_iff f x).mp e
    have t := Nat.succ.inj ((header_test ..).mp p)
    subst k
    exact ⟨f,a,rfl,(change_agents (0 : Fin 1) (0 : Fin (m+1)) f).mp b⟩
  · rintro ⟨f,a,rfl,b⟩
    exact ⟨(header_test ..).mpr rfl,f,a,shrink_packet f m,
      (change_agents (0 : Fin 1) (0 : Fin (m+1)) f).mpr b⟩

theorem adapt_bit (m : Nat) {L : Language} (u : Bit List.length (fun x : Word => x) L) :
    Bit List.length (fun x : Word => x) (adapt m L) := by
  apply fixed_bit
  have v := shrinkK (K.source (a:=fun x : Word => x) (.id List.length))
  apply v.thenK
  obtain ⟨p,q,h,w⟩ := K.fixed u
  exact ⟨p,_,⟨q,h,fun x => Nat.pow_le_pow_right (by decide) (h.mono (shrink_length x))⟩,
    fun x => w (shrink x)⟩

theorem adapt_complete (m : Nat) {L : Language} {P : BForm → Prop} (s : Describes L P)
    (u : Bit List.length (fun x : Word => x) L)
    (keep : ∀ f, TwoColumn.SafetyShape f → P f) : Complete (adapt m L) := by
  refine ⟨(adapt_bit m u).tape.standard,fun K h => ?_⟩
  obtain ⟨F,g,_,p,_,w⟩ := fixed_exact_lower m K h
  refine ⟨g,p,fun x => Bool.eq_iff_iff.mpr ?_⟩
  obtain ⟨shape,_,_,_,enc,_,a⟩ := w x
  rw [← a,adapt_iff m s]
  constructor
  · rintro ⟨f,_,e,t⟩
    rw [e,on_packet]
    exact t
  · intro b
    rw [enc,on_packet] at b
    exact ⟨_,keep _ shape,enc,b⟩

theorem single_describes : Describes Bounded.language
    (fun f => extent f=1 ∧ (scopes f).length≤2) := by
  intro x
  rw [Bounded.language_iff]
  simp only [and_assoc]

theorem exact_describes : Describes exactlyTwo
    (fun f => extent f=1 ∧ (scopes f).length=2) := by
  intro x
  rw [exactlyTwo_iff]
  simp only [and_assoc]

theorem refined_bit {p : BForm → Bool} (u : Refine.UniformCheck p) :
    Bit List.length (fun x : Word => x) (Refine.selected p) := by
  refine ((Refine.syntax_check u).and (Bounded.algorithm_of onFragment)).eq ?_
  intro x
  dsimp only [Bounded.language,Refine.selected]
  cases decide (Bounded.Packet x) <;> simp

theorem fixed_variants (m : Nat) :
    Complete (adapt m safety) ∧ Complete (adapt m exactlyTwo) ∧
    Complete (adapt m Bounded.language) ∧ Complete (fixed m language) ∧
    Complete (fixed m Signed.language) := by
  refine ⟨adapt_complete m (P:=TwoColumn.SafetyShape) safety_iff (refined_bit ?_) (fun _ e => e),
    adapt_complete m exact_describes (refined_bit ?_) ?_,
    adapt_complete m single_describes (Bounded.algorithm_of onFragment) ?_,
    fixed_complete m,Signed.fixed_complete m⟩
  · intro X n a f h
    exact h.readFormula.checkShape
  · intro X n a f h
    exact h.text.scopeCount.sameBars (v:=fun _ => 2) (h.text.lit (Front.bars 2))
  · intro f h
    exact ⟨(Safety.profile h).2.2,(Safety.profile h).1⟩
  · intro f h
    exact ⟨(Safety.profile h).2.2,Nat.le_of_eq (Safety.profile h).1⟩

end Foundations.Machine.Bounded.History
