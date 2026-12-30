import UniversalityCheck
/-!
# Two notions of conservative extension for the pure history language

All premises and the query are interpreted at the same distinguished point at
time zero. Valuations may distinguish histories in the same time slice.
For disjoint vocabularies, products preserve old consequences. Expanding a
specified model requires support for the new theory on that very frame.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open FoundationsCheck (Supports)

abbrev Vocabulary := Nat → Bool
abbrev Context := BForm → Prop
abbrev Entails := FoundationsCheck.Consequence
def complement (A : Vocabulary) : Vocabulary := fun i => !(A i)
def uses (A : Vocabulary) : BForm → Bool
  | atom i => A i
  | neg a | next a | box a => uses A a
  | conj a b | untilF a b => uses A a && uses A b
def Over (A : Vocabulary) (P : Context) := ∀ a, P a → uses A a=true
def join (P Q : Context) : Context := fun a => P a ∨ Q a
def empty : Context := fun _ => False
def single (a : BForm) : Context := fun b => b=a
def listed (L : List BForm) : Context := fun a => a ∈ L

variable {H G : Type} {s : Slice H} {r : Slice G} {v w : Val H} {u : Val G}
  {h : H} {g : G} {A : Vocabulary} {P Q : Context} {a b : BForm}

def Realizes (s : Slice H) (h : H) (v : Val H) (P : Context) :=
  ∀ f, P f → dst s v f 0 h
def Consistent (P : Context) :=
  ∃ (D : Type) (r : Slice D) (g : D), Memory r ∧ Supports r g P
def Agrees (A : Vocabulary) (v w : Val H) :=
  ∀ i, A i=true → ∀ t x, v i t x ↔ w i t x

/-- The extension adds Q to P. The old model, including its frame, is fixed. -/
def ModelConservative (A : Vocabulary) (P Q : Context) :=
  ∀ {D : Type} (r : Slice D) (g : D), Memory r → ∀ v, Realizes r g v P →
    ∃ w, Agrees A v w ∧ Realizes r g w (join P Q)

/-- Equality of old consequences. There is no requirement on which old
    model witnesses the failure of an entailment. -/
def Conservative (A : Vocabulary) (P Q : Context) :=
  ∀ f, uses A f=true → (Entails (join P Q) f ↔ Entails P f)

theorem check_vocabulary (A : Vocabulary) (L : List BForm) :
    L.all (uses A)=true ↔ Over A (listed L) := List.all_eq_true

theorem single_over (A : Vocabulary) (a : BForm) :
    Over A (single a) ↔ uses A a=true :=
  ⟨fun e => e _ rfl,fun e _ p => (show _ = a from p).symm ▸ e⟩

theorem join_iff : Realizes s h v (join P Q) ↔ Realizes s h v P ∧ Realizes s h v Q :=
  ⟨fun e => ⟨fun _ b => e _ (.inl b),fun _ b => e _ (.inr b)⟩,
    fun ⟨p,q⟩ a e => e.elim (p a) (q a)⟩

theorem single_iff : Realizes s h v (single a) ↔ dst s v a 0 h :=
  ⟨fun e => e _ rfl,fun e _ p => (show _ = a from p).symm ▸ e⟩

theorem universal (P : Context) :
    Consistent P ↔ Supports FoundationsCheck.T FoundationsCheck.root P :=
  ⟨FoundationsCheck.theory_universal P,fun e =>
    ⟨_,_,_,FoundationsCheck.Tmem,e⟩⟩

theorem weaken (e : Entails P a) : Entails (join P Q) a :=
  fun r x m w d => e r x m w fun _ b => d _ (.inl b)

/-- A history map that projects each accessible slice exactly. -/
structure Projection (s : Slice H) (r : Slice G) (p : H → G) : Prop where
  forth : ∀ t x y, s t x y → r t (p x) (p y)
  back : ∀ t x z, r t (p x) z → ∃ y, s t x y ∧ p y=z

theorem transfer {p : H → G} (e : Projection s r p)
    (d : ∀ i, A i=true → ∀ t x, v i t x ↔ u i t (p x))
    (z : uses A a=true) (t : Nat) (x : H) :
    dst s v a t x ↔ dst r u a t (p x) := by
  induction a generalizing t x with
  | atom i => exact d i z _ _
  | neg _ ih => exact not_congr (ih z _ _)
  | next _ ih => exact ih z _ _
  | conj f g ih jh =>
    obtain ⟨l,k⟩ := (Bool.and_eq_true ..).mp z
    exact and_congr (ih l _ _) (jh k _ _)
  | untilF f g ih jh =>
    obtain ⟨l,k⟩ := (Bool.and_eq_true ..).mp z
    simp only [dst,ih l,jh k]
  | box f ih =>
    constructor
    · intro b y q
      obtain ⟨w,j,rfl⟩ := e.back _ _ _ q
      exact (ih z _ _).mp (b _ j)
    · exact fun b y q => (ih z _ _).mpr (b _ (e.forth _ _ _ q))

theorem same_frame (d : Agrees A v w) (z : uses A a=true) (t : Nat) (x : H) :
    dst s v a t x ↔ dst s w a t x :=
  transfer (r:=s) (p:=id) ⟨fun _ _ _ e => e,fun _ _ y e => ⟨y,e,rfl⟩⟩ d z t x

theorem model_implies (e : ModelConservative A P Q) : Conservative A P Q := by
  intro a z
  refine ⟨?_,weaken⟩
  intro y D r g m v p
  obtain ⟨w,d,l⟩ := e r g m v p
  exact (same_frame d z 0 g).mpr (y r g m w l)

def product (s : Slice H) (r : Slice G) : Slice (H × G) :=
  fun t x y => s t x.1 y.1 ∧ r t x.2 y.2

theorem product_mem (m : Memory s) (n : Memory r) : Memory (product s r) :=
  ⟨fun t => ⟨fun _ => ⟨(m.eqv t).refl _,(n.eqv t).refl _⟩,
    fun e => ⟨(m.eqv t).symm e.1,(n.eqv t).symm e.2⟩,
    fun e d => ⟨(m.eqv t).trans e.1 d.1,(n.eqv t).trans e.2 d.2⟩⟩,
    fun _ _ _ e => ⟨m.back _ _ _ e.1,n.back _ _ _ e.2⟩⟩

def merge (A : Vocabulary) (v : Val H) (u : Val G) : Val (H × G) :=
  fun i t x => if A i then v i t x.1 else u i t x.2

theorem left (n : Memory r) (z : uses A a=true) (t : Nat) (x : H × G) :
    dst (product s r) (merge A v u) a t x ↔ dst s v a t x.1 :=
  transfer (p:=Prod.fst) ⟨fun _ _ _ e => e.1,
    fun i y g e => ⟨(g,y.2),⟨e,(n.eqv i).refl _⟩,rfl⟩⟩
    (fun _ l _ _ => by simp [merge,l]) z t x

theorem right (m : Memory s) (z : uses (complement A) a=true) (t : Nat) (x : H × G) :
    dst (product s r) (merge A v u) a t x ↔ dst r u a t x.2 :=
  transfer (p:=Prod.snd) ⟨fun _ _ _ e => e.2,
    fun i y g e => ⟨(y.1,g),⟨(m.eqv i).refl _,e⟩,rfl⟩⟩
    (fun _ l _ _ => by simp [merge,(Bool.not_eq_true' _).mp l]) z t x

/-- The same product valuation preserves all old formulas simultaneously,
    even for infinite P and Q. -/
theorem amalgamate (m : Memory s) (n : Memory r)
    (p : Over A P) (q : Over (complement A) Q)
    (e : Realizes s h v P) (d : Realizes r g u Q) :
    Realizes (product s r) (h,g) (merge A v u) (join P Q) :=
  join_iff.mpr ⟨fun _ b => (left n (p _ b) _ _).mpr (e _ b),
    fun _ b => (right m (q _ b) _ _).mpr (d _ b)⟩

theorem disjoint (p : Over A P) (q : Over (complement A) Q)
    (u : Consistent Q) : Conservative A P Q := by
  obtain ⟨G,r,g,n,w,b⟩ := u
  intro a z
  refine ⟨?_,weaken⟩
  intro y D s h m v e
  exact (left (s:=s) (v:=v) (u:=w) n z 0 (h,g)).mp
    (y _ _ (product_mem m n) _ (amalgamate m n p q e b))

def absurdity (i : Nat) := conj (atom i) (neg (atom i))

theorem inconsistent (u : ¬Consistent Q) (P : Context) (a : BForm) :
    Entails (join P Q) a :=
  fun r h m v b => False.elim (u ⟨_,r,h,m,v,fun _ z => b _ (.inr z)⟩)

theorem consistent_query (i : Nat) (e : Consistent P) : ¬Entails P (absurdity i) := by
  obtain ⟨D,r,h,m,v,d⟩ := e
  intro y
  have a := y r h m v d
  exact a.2 a.1

/-- If the old language contains an atom and the base has a model, the
    only obstruction in the disjoint case is inconsistency of Q. -/
theorem disjoint_iff {i : Nat} (l : A i=true) (p : Over A P) (q : Over (complement A) Q)
    (e : Consistent P) : Conservative A P Q ↔ Consistent Q := by
  refine ⟨?_,disjoint p q⟩
  intro b
  apply Classical.byContradiction
  intro u
  exact consistent_query i e ((b (absurdity i) (by simp [absurdity,uses,l])).mp
    (inconsistent u _ _))

/-- Expanding a fixed base model requires Q on the same pointed frame.
    Under disjointness, no other compatibility condition is needed. -/
theorem frame_iff (p : Over A P) (q : Over (complement A) Q) :
    ModelConservative A P Q ↔
      ∀ {D : Type} (r : Slice D) (g : D), Memory r → Supports r g P → Supports r g Q := by
  constructor
  · rintro e D r g m ⟨v,z⟩
    obtain ⟨w,_,a⟩ := e r g m v z
    exact ⟨w,(join_iff.mp a).2⟩
  · intro e D r g m v z
    obtain ⟨u,a⟩ := e r g m ⟨v,z⟩
    let w : Val D := fun i => if A i then v i else u i
    have old : Agrees A v w := fun _ d _ _ => by simp [w,d]
    have fresh : Agrees (complement A) u w := fun _ d _ _ =>
      by simp [w,(Bool.not_eq_true' _).mp d]
    exact ⟨w,old,join_iff.mpr ⟨fun _ b => (same_frame old (p _ b) _ _).mp (z _ b),
      fun _ b => (same_frame fresh (q _ b) _ _).mp (a _ b)⟩⟩

def linear : Slice Unit := fun _ _ _ => True
theorem linear_mem : Memory linear :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩
theorem empty_over (A : Vocabulary) : Over A empty := fun _ z => False.elim z
theorem empty_support (s : Slice H) (h : H) : Supports s h empty :=
  ⟨fun _ _ _ => False,fun _ z => False.elim z⟩
theorem empty_model : Consistent empty := ⟨_,_,_,linear_mem,empty_support _ ()⟩

theorem to_linear (m : Memory s) : Projection s linear (fun _ => ()) :=
  ⟨fun _ _ _ _ => trivial,fun t x _ _ => ⟨x,(m.eqv t).refl _,rfl⟩⟩

theorem from_linear (m : Memory s) (h : H) (e : Supports linear () Q) : Supports s h Q := by
  obtain ⟨w,a⟩ := e
  let all : Vocabulary := fun _ => true
  have full (f : BForm) : uses all f=true := by induction f <;> simp [uses, *] <;> rfl
  exact ⟨fun i t _ => w i t (),fun f p =>
    (transfer (to_linear m) (u:=w) (fun _ _ _ _ => Iff.rfl) (full f) 0 h).mpr (a f p)⟩

theorem linear_iff (p : Over A P) (q : Over (complement A) Q)
    (e : Supports linear () P) : ModelConservative A P Q ↔ Supports linear () Q := by
  rw [frame_iff p q]
  exact ⟨fun b => b linear () linear_mem e,fun d _ _ _ m _ => from_linear m _ d⟩

theorem empty_iff {i : Nat} (l : A i=true) (q : Over (complement A) Q) :
    (Conservative A empty Q ↔ Consistent Q) ∧
    (ModelConservative A empty Q ↔ Supports linear () Q) :=
  ⟨disjoint_iff l (empty_over _) q empty_model,linear_iff (empty_over _) q (empty_support _ _)⟩

end Foundations.ConservativeHistory
