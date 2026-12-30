import ConservativeHistory
/-!
# A finite check for history formulas

The fast branch handles arbitrary Boolean combinations with nested boxes at
time zero and finite next-time offsets inside or outside those boxes. It
guesses the common box profile of one initial class. Every false box needs a
counterexample compatible with *all* true boxes. Other formulas are sent to
the existing complete tableau. The two branches have the same semantics.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm
open BinaryTree (scopes)
variable {H : Type} {s : Slice H} {v : Val H} {h : H} {a f : BForm} {t : Nat}

namespace Window

abbrev Key := Nat × Nat
abbrev Row := Key → Bool
abbrev Profile := BForm → Bool

def within : Nat → BForm → Bool
  | _,atom _ => true
  | t,neg g => within t g
  | t,next g => within (t+1) g
  | t,conj b c => within t b && within t c
  | t,box g => decide (t=0) && within t g
  | _,untilF _ _ => false

def keys : Nat → BForm → List Key
  | t,atom i => [(i,t)]
  | t,neg g | t,box g => keys t g
  | t,next g => keys (t+1) g
  | t,conj b c => keys t b ++ keys t c
  | _,untilF _ _ => []

def read (b : Profile) (x : Row) : Nat → BForm → Bool
  | t,atom i => x (i,t)
  | t,neg g => !(read b x t g)
  | t,next g => read b x (t+1) g
  | t,conj g k => read b x t g && read b x t k
  | _,box g => b g
  | _,untilF _ _ => false

def unique {D : Type} [DecidableEq D] : List D → List D
  | [] => []
  | i::l => if i ∈ l then unique l else i :: unique l

theorem mem_unique {D : Type} [DecidableEq D] (x : D) (l : List D) :
    x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [unique]
    split
    · rename_i e
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun p => p.elim (fun d => d.symm ▸ e) id⟩
    · rw [List.mem_cons,ih,List.mem_cons]

def branches (f : BForm) (b : Profile) : List Row :=
  (Tableau.Enum.assignments (unique (keys 0 f))).filter fun x =>
    (scopes f).all fun g => !b g || read b x 0 g

def accept (f : BForm) (b : Profile) :=
  let L := branches f b
  (L.any fun x => read b x 0 f) &&
    (scopes f).all fun g => b g || (L.any fun x => !read b x 0 g)

def check (f : BForm) : Bool :=
  (Tableau.Enum.assignments (unique (scopes f))).any (accept f)

variable {b : Profile} {x : Row}

theorem branches_iff : x ∈ branches f b ↔
    x ∈ Tableau.Enum.assignments (unique (keys 0 f)) ∧
    ∀ g ∈ scopes f, b g=true → read b x 0 g=true := by
  simp only [branches,List.mem_filter,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  have law (a c : Bool) : (a=false ∨ c=true) ↔ (a=true → c=true) := by
    cases a <;> simp
  simp only [law]

theorem accept_iff : accept f b=true ↔
    (∃ x ∈ branches f b, read b x 0 f=true) ∧
    ∀ g ∈ scopes f, b g=false → ∃ x ∈ branches f b, read b x 0 g=false := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,
    Bool.not_eq_true']
  have law (a : Bool) (p : Prop) : (a=true ∨ p) ↔ (a=false → p) := by
    cases a <;> simp
  simp only [law]

def frame (f : BForm) (b : Profile) : Slice {x // x ∈ branches f b} := fun _ _ _ => True
def val (f : BForm) (b : Profile) : Val {x // x ∈ branches f b} :=
  fun i t x => x.val (i,t)=true

theorem memory (f : BForm) (b : Profile) : Memory (frame f b) :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩

theorem signal (d : accept f b=true) (e : a ∈ scopes f) :
    b a=true ↔ ∀ x ∈ branches f b, read b x 0 a=true := by
  refine ⟨fun p x k => (branches_iff.mp k).2 _ e p,?_⟩
  intro p
  cases z : b a with
  | true => rfl
  | false =>
    obtain ⟨x,c,r⟩ := (accept_iff.mp d).2 _ e z
    have w := p _ c
    rw [r] at w
    contradiction

theorem realization (d : accept f b=true) (c : within t a=true)
    (e : ∀ g ∈ scopes a, g ∈ scopes f) (x : {x // x ∈ branches f b}) :
    read b x.val t a=true ↔ dst (frame f b) (val f b) a t x := by
  induction a generalizing t x with
  | atom _ => rfl
  | next _ ih => exact ih c e _
  | neg _ ih =>
    rw [read,Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (ih c e _)
  | conj g k ih jh =>
    obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp c
    rw [read,Bool.and_eq_true]
    exact and_congr (ih u (fun _ l => e _ (List.mem_append_of_mem_left _ l)) _)
      (jh v (fun _ l => e _ (List.mem_append_of_mem_right _ l)) _)
  | box g ih =>
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨rfl,w⟩ := c
    have j := ih w (fun _ l => e _ (.tail _ l))
    rw [read,signal d (e _ (.head _))]
    exact ⟨fun p y _ => (j y).mp (p _ y.property),
      fun p y l => (j ⟨y,l⟩).mpr (p _ trivial)⟩
  | untilF _ _ _ _ => cases c

theorem sound (e : within 0 f=true) (d : check f=true) : FibExt.Sat f := by
  obtain ⟨b,_,p⟩ := List.any_eq_true.mp d
  obtain ⟨x,k,j⟩ := (accept_iff.mp p).1
  exact ⟨_,_,_,⟨x,k⟩,memory f b,(realization p e (fun _ a => a) ⟨x,k⟩).mp j⟩

theorem scope_data (c : within t f=true) (e : a ∈ scopes f) :
    within 0 a=true ∧ (∀ i ∈ keys 0 a, i ∈ keys t f) ∧ (∀ g ∈ scopes a, g ∈ scopes f) := by
  induction f generalizing t with
  | atom _ => cases e
  | untilF _ _ _ _ => cases c
  | next _ ih => exact ih c e
  | neg _ ih => exact ih c e
  | box g ih =>
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨rfl,w⟩ := c
    cases e with
    | head => exact ⟨w,fun _ p => p,fun _ p => .tail _ p⟩
    | tail _ d =>
      obtain ⟨h,k,r⟩ := ih w d
      exact ⟨h,k,fun _ p => .tail _ (r _ p)⟩
  | conj g k ih jh =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp c
    have app (x y : List BForm) : a ∈ x++y ↔ a ∈ x ∨ a ∈ y := by
      induction x <;> simp [ *,or_assoc]
    rcases (app _ _).mp e with z|z
    · obtain ⟨h,p,q⟩ := ih l z
      exact ⟨h,fun _ d => List.mem_append_of_mem_left _ (p _ d),
        fun _ d => List.mem_append_of_mem_left _ (q _ d)⟩
    · obtain ⟨h,p,q⟩ := jh r z
      exact ⟨h,fun _ d => List.mem_append_of_mem_right _ (p _ d),
        fun _ d => List.mem_append_of_mem_right _ (q _ d)⟩

theorem record (c : within t a=true)
    (k : ∀ i ∈ keys t a, x i=true ↔ v i.1 i.2 h)
    (l : ∀ g ∈ scopes a, b g=true ↔ dst s v (box g) 0 h) :
    read b x t a=true ↔ dst s v a t h := by
  induction a generalizing t with
  | atom i => exact k (i,t) (.head _)
  | next _ ih => exact ih c k l
  | neg _ ih =>
    rw [read,Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (ih c k l)
  | conj g j ih jh =>
    obtain ⟨u,d⟩ := (Bool.and_eq_true ..).mp c
    rw [read,Bool.and_eq_true]
    exact and_congr (ih u (fun _ w => k _ (List.mem_append_of_mem_left _ w))
      (fun _ w => l _ (List.mem_append_of_mem_left _ w)))
      (jh d (fun _ w => k _ (List.mem_append_of_mem_right _ w))
      (fun _ w => l _ (List.mem_append_of_mem_right _ w)))
  | box g _ =>
    have p : t=0 := of_decide_eq_true ((Bool.and_eq_true ..).mp c).1
    subst t
    exact l _ (.head _)
  | untilF _ _ _ _ => cases c

theorem realize_row (m : Memory s) (c : within 0 f=true)
    (l : ∀ g ∈ scopes f, b g=true ↔ dst s v (box g) 0 h) (y : H) (e : s 0 h y) :
    ∃ x ∈ branches f b, (read b x 0 f=true ↔ dst s v f 0 y) ∧
      ∀ a ∈ scopes f, read b x 0 a=true ↔ dst s v a 0 y := by
  letI : ∀ i : Key, Decidable (v i.1 i.2 y) := fun _ => Classical.propDecidable _
  obtain ⟨x,w,k⟩ := Tableau.Enum.assignments_agree
    (fun i : Key => decide (v i.1 i.2 y)) (unique (keys 0 f))
  have key (i : Key) (p : i ∈ keys 0 f) : x i=true ↔ v i.1 i.2 y := by
    rw [k i ((mem_unique ..).mpr p),decide_eq_true_eq]
  have z (g : BForm) (p : g ∈ scopes f) := (l g p).trans (FoundationsCheck.equal m e g v)
  have d (a : BForm) (p : a ∈ scopes f) : read b x 0 a=true ↔ dst s v a 0 y := by
    obtain ⟨u,j,q⟩ := scope_data c p
    exact record u (fun _ i => key _ (j _ i)) (fun _ i => z _ (q _ i))
  exact ⟨x,branches_iff.mpr ⟨w,fun _ u j => (d _ u).mpr ((l _ u).mp j y e)⟩,
    record c key z,d⟩

theorem complete (c : within 0 f=true) (e : FibExt.Sat f) : check f=true := by
  obtain ⟨D,r,v,h,m,u⟩ := e
  letI : ∀ g, Decidable (dst r v (box g) 0 h) := fun _ => Classical.propDecidable _
  obtain ⟨b,w,k⟩ := Tableau.Enum.assignments_agree
    (fun g => decide (dst r v (box g) 0 h)) (unique (scopes f))
  have l (g : BForm) (p : g ∈ scopes f) : b g=true ↔ dst r v (box g) 0 h := by
    rw [k g ((mem_unique ..).mpr p),decide_eq_true_eq]
  obtain ⟨x,z,d,_⟩ := realize_row m c l h ((m.eqv _).refl _)
  refine List.any_eq_true.mpr ⟨b,w,accept_iff.mpr ⟨⟨x,z,d.mpr u⟩,?_⟩⟩
  intro a p fz
  apply Classical.byContradiction
  intro bad
  have y : b a=true := (l a p).mpr fun y j => by
    obtain ⟨q,t,_,v⟩ := realize_row m c l y j
    exact (v a p).mp (Bool.not_eq_false _ |>.mp (fun no => bad ⟨q,t,no⟩))
  rw [fz] at y
  contradiction

theorem check_iff (c : within 0 f=true) : check f=true ↔ FibExt.Sat f :=
  ⟨sound c,complete c⟩
end Window

def sat (f : BForm) : Bool :=
  if Window.within 0 f then Window.check f
  else Tableau.decideDTDS (0 : Fin 1) (Encoding.embed (Fin 1) f)

theorem sat_iff (f : BForm) : sat f=true ↔ FibExt.Sat f := by
  rw [sat]
  split
  · exact Window.check_iff (by assumption)
  · rw [Tableau.decideDTDS_iff,Tableau.initial_iff (0 : Fin 1)]
    constructor
    · rintro ⟨D,M,x,p⟩
      exact ⟨_,_,_,_,forget (0 : Fin 1) M.frame,(Encoding.embed_iff ..).mp p⟩
    · rintro ⟨D,r,w,x,m,p⟩
      let M : Tableau.Model (Fin 1) D := ⟨r,extend (Fin 1) m,w⟩
      exact ⟨D,M,x,(Encoding.embed_iff ..).mpr p⟩

/-- Project to one history. Nested X and U keep their original order. -/
def unbox : BForm → BForm
  | atom i => atom i
  | neg g => neg (unbox g)
  | conj g k => conj (unbox g) (unbox k)
  | box g => unbox g
  | next g => next (unbox g)
  | untilF g k => untilF (unbox g) (unbox k)

theorem unbox_iff (s : Slice H) (v : Val H) (h : H) (f : BForm) (t : Nat) :
    dst s v (unbox f) t h ↔ dst linear (fun i j _ => v i j h) f t () := by
  induction f generalizing t with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih t)
  | conj _ _ ih jh => exact and_congr (ih t) (jh t)
  | next _ ih => exact ih _
  | untilF _ _ ih jh => simp only [unbox,dst,ih,jh]
  | box _ ih => exact ⟨fun p _ _ => (ih t).mp p,fun p => (ih t).mpr (p () trivial)⟩

theorem sat_single (f : BForm) : sat f=true ↔ Consistent (single f) := by
  rw [sat_iff]
  exact ⟨fun ⟨D,r,v,h,m,e⟩ => ⟨D,r,h,m,v,single_iff.mpr e⟩,
    fun ⟨D,r,h,m,v,e⟩ => ⟨D,r,v,h,m,single_iff.mp e⟩⟩

theorem sat_linear (f : BForm) :
    sat (unbox f)=true ↔ FoundationsCheck.Supports linear () (single f) := by
  rw [sat_iff]
  exact ⟨fun ⟨_,r,v,h,_,p⟩ => ⟨_,single_iff.mpr ((unbox_iff r v h f 0).mp p)⟩,
    fun ⟨w,e⟩ => ⟨_,linear,w,(),linear_mem,(unbox_iff linear w () f 0).mpr
      (single_iff.mp e)⟩⟩

def classify (f : BForm) : Bool × Bool := (sat f,sat (unbox f))

theorem classify_iff {A : Vocabulary} {i : Nat} (l : A i=true)
    (q : uses (complement A) f=true) :
    ((classify f).1=true ↔ Conservative A empty (single f)) ∧
    ((classify f).2=true ↔ ModelConservative A empty (single f)) := by
  obtain ⟨e,d⟩ := empty_iff l ((single_over _ _).mpr q)
  exact ⟨(sat_single f).trans e.symm,(sat_linear f).trans d.symm⟩

def split := conj (atom 1) (neg (box (atom 1)))
def old : Vocabulary := fun i => decide (i≠1)

theorem separation :
    Conservative old empty (single split) ∧ ¬ModelConservative old empty (single split) := by
  obtain ⟨p,q⟩ := classify_iff (A:=old) (f:=split) (i:=0) rfl rfl
  exact ⟨p.mp (by decide),fun z => (by decide : (classify split).2 ≠ true) (q.mpr z)⟩

end Foundations.ConservativeHistory
