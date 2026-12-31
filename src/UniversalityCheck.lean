import ArityFamily
/-!
# Universality and the size of shared tests
Lean 4.8 with the pure history semantics from Recall.
Only the pure history language, with unrestricted history-dependent atoms.
All satisfactions are at time zero on the designated history.

* not_testable and joint_compression: no fixed finite positive test suite.
* theory_universal and characterization: a fixed eventually blank tree
  and a history map exact on every accessible time slice.
* fixed_pair: two separate two-box tests can lose joint satisfaction.
* separation and finite_parts: every finite theory transfers to Drift,
  but the explicit countable Gamma does not.
* basis_iff, basis_budget, no_unary: a sharp two-box threshold for a shared basis.
* indistinguishable, no_batch: all finite joint queries agree on T and D.
* semantic_test: recognition of preservation and reflection of consequence.

Build ArityFamily and dependencies first; use their directory on LEAN_PATH.
Run lean -DwarningAsError=true on this file with Lean 4.8.0.
-/
set_option autoImplicit false
namespace Foundations.FoundationsCheck
open Recall Recall.BForm BinaryTree
variable {H : Type} {s r : Slice H} {v : Val H} {a : BForm} {h x y : H} {t i : Nat}
def same (s : Slice H) (l : List (BForm × Val H)) : Slice H :=
  fun t x y => ∀ i, i≤t → ∀ p ∈ l, dst s p.2 (box p.1) i x ↔ dst s p.2 (box p.1) i y

theorem memory (s : Slice H) (l : List (BForm × Val H)) : Memory (same s l) :=
  ⟨fun _ => ⟨fun _ _ _ _ _ => Iff.rfl,fun e j b p k => (e j b p k).symm,
    fun e d j b p k => (e j b p k).trans (d j b p k)⟩,
    fun _ _ _ e j b => e j (Nat.le_succ_of_le b)⟩

theorem earlier (m : Memory s) (e : s t x y) (u : i≤t) : s i x y := by
  induction u with
  | refl => exact e
  | step _ b => exact b (m.back _ _ _ e)

theorem equal (m : Memory s) (e : s t x y) (f : BForm) (v : Val H) :
    dst s v (box f) t x ↔ dst s v (box f) t y :=
  ⟨fun b z d => b z ((m.eqv t).trans e d),fun b z d => b z ((m.eqv t).trans ((m.eqv t).symm e) d)⟩

variable {l : List (BForm × Val H)}
theorem coarse (m : Memory s) (e : s t x y) : same s l t x y :=
  fun _ b _ _ => equal m (earlier m e b) _ _

theorem unchanged (m : Memory s) (u : ∀ f ∈ scopes a, (f,v) ∈ l) (t : Nat) (h : H) :
    dst (same s l) v a t h ↔ dst s v a t h := by
  induction a generalizing t h with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih u t h)
  | next _ ih => exact ih u _ _
  | conj f g ih jh =>
    exact and_congr
      (ih (fun _ w => u _ (List.mem_append_of_mem_left _ w)) t h)
      (jh (fun _ w => u _ (List.mem_append_of_mem_right _ w)) t h)
  | untilF f g ih jh =>
    have u1 := ih (fun _ w => u _ (List.mem_append_of_mem_left _ w))
    have u2 := jh (fun _ w => u _ (List.mem_append_of_mem_right _ w))
    simp only [dst,u1,u2]
  | box f ih =>
    have a := ih (fun _ b => u _ (.tail _ b)) t
    constructor
    · exact fun d w p => (a w).mp (d w (coarse m p))
    · intro d w p
      exact (a w).mpr (((p t (Nat.le_refl t) (f,v) (u _ (.head _))).mp d) w ((m.eqv t).refl _))

theorem greatest (m : Memory r) (e : ∀ p ∈ l, ∀ t h,
    dst r p.2 (box p.1) t h ↔ dst s p.2 (box p.1) t h) (z : r t x y) : same s l t x y :=
  fun j b p g => (e p g j x).symm.trans ((equal m (earlier m z b) p.1 p.2).trans (e p g j y))

theorem finite (s : Slice H) (l : List (BForm × Val H)) :
    ∃ c : H → Fin (2^l.length), ∀ x y, same s l 0 x y → c x=c y → same s l 1 x y := by
  induction l with
  | nil =>
    exact ⟨fun _ => ⟨0,by simp⟩,fun _ _ _ _ _ _ _ b => by cases b⟩
  | cons p l ih =>
    obtain ⟨c,u⟩ := ih
    let b := fun x => dst s p.2 (box p.1) 1 x
    letI : ∀ x, Decidable (b x) := fun x => Classical.propDecidable (b x)
    let w : H → Fin (2^(p::l).length) := fun x =>
      ⟨2*(c x).val+(if b x then 1 else 0),by
        have e := (c x).isLt
        rw [List.length_cons,Nat.pow_succ]
        split <;> omega⟩
    refine ⟨w,fun x y z a => ?_⟩
    have q : 2*(c x).val+(if b x then 1 else 0)=2*(c y).val+(if b y then 1 else 0) :=
      congrArg Fin.val a
    have j : c x=c y := by apply Fin.ext; split at q <;> split at q <;> omega
    intro i e f d
    cases d with
    | tail _ v => exact u x y (fun t l a h => z t l a (.tail _ h)) j i e f v
    | head =>
      by_cases d : i=0
      · subst i; exact z 0 (Nat.le_refl _) p (.head _)
      have r : i=1 := by omega
      subst i
      change b x ↔ b y
      by_cases a : b x <;> by_cases t : b y <;> simp [a,t] at q ⊢ <;> omega

def Pass (s : Slice H) (h : H) (P : List BForm) := ∀ f ∈ P, ∃ v, dst s v f 0 h

theorem collect {P : List BForm} (u : Pass s h P) :
    ∃ l : List (BForm × Val H), ∀ f ∈ P, ∃ v, dst s v f 0 h ∧
      ∀ g ∈ scopes f, (g,v) ∈ l := by
  induction P with
  | nil => exact ⟨[], fun _ b => by cases b⟩
  | cons f l ih =>
    obtain ⟨v,e⟩ := u f (.head _)
    obtain ⟨q,d⟩ := ih fun g b => u g (.tail _ b)
    refine ⟨((scopes f).map (fun t => (t,v)))++q,fun a t => ?_⟩
    cases t with
    | head => exact ⟨v,e,fun g b => List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨g,b,rfl⟩)⟩
    | tail _ b =>
      obtain ⟨w,r,k⟩ := d a b
      exact ⟨w,r,fun g p => List.mem_append_of_mem_right _ (k g p)⟩

theorem blind {P : List BForm} (m : Memory s) (u : Pass s h P) :
    ∃ (r : Slice H) (k : Nat), Memory r ∧ Pass r h P ∧ ¬∃ v, dst r v (ArityFamily.test k) 0 h := by
  obtain ⟨l,g⟩ := collect u
  obtain ⟨c,w⟩ := finite s l
  let k := 2^l.length
  have b := memory s l
  refine ⟨same s l,k,b,fun f e => ?_,fun z => ?_⟩
  · obtain ⟨v,a,t⟩ := g f e
    exact ⟨v,(unchanged m t _ _).mpr a⟩
  obtain ⟨v,_,d,q⟩ := (ArityFamily.correspondence b h k).mp z
  let p := fun i : Fin (k+1) => c (v i.val)
  have j : ∀ i j, p i=p j → i=j := by
    intro i j r
    have a := Nat.le_of_lt_succ i.isLt
    have a' := Nat.le_of_lt_succ j.isLt
    apply Fin.ext
    apply q _ _ a a'
    exact w _ _ ((b.eqv _).trans ((b.eqv _).symm (d _ a)) (d _ a')) r
  exact Nat.not_succ_le_self k (LinearSplit.limit_of_injection p j)

def fork : Slice Nat := fun i x y => i=0 ∨ x=y
theorem fork_mem : Memory fork := by
  constructor
  · intro i
    exact ⟨fun _ => .inr rfl,fun z => z.imp id Eq.symm,fun z w => by
      rcases z with a|a
      · exact .inl a
      · exact w.imp id (Eq.trans a)⟩
  · intro i x y z
    exact .inr (z.resolve_left (Nat.succ_ne_zero _))

theorem arb (k : Nat) : FibExt.Sat (ArityFamily.test k) := by
  obtain ⟨v,e⟩ := (ArityFamily.correspondence fork_mem k k).mpr
    ⟨id,rfl,fun _ _ => .inl rfl,fun _ _ _ _ e => e.resolve_left (Nat.succ_ne_zero 0)⟩
  exact ⟨Nat,fork,v,k,fork_mem,e⟩

def AllForms (s : Slice H) (h : H) := ∀ a, FibExt.Sat a → ∃ v, dst s v a 0 h

theorem no_finite (P : List BForm) (m : Memory s) (u : Pass s h P) :
    ∃ r : Slice H, Memory r ∧ Pass r h P ∧ ¬ AllForms r h := by
  obtain ⟨r,k,b,e,q⟩ := blind m u
  exact ⟨r,b,e,fun z => q (z _ (arb k))⟩

abbrev Codes := Nat → Option BForm
def Modest (x : Codes) := ∃ n, ∀ j, n≤j → x j=none
abbrev Tree := { x // Modest x }
def root : Tree := ⟨fun _ => none,0,fun _ _ => rfl⟩
def T : Slice Tree := fun n x y => ∀ j, j<n → x.val j=y.val j
theorem Tmem : Memory T :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun p _ b => (p _ b).symm,fun p q _ b => (p _ b).trans (q _ b)⟩,
    fun _ _ _ a j b => a j (Nat.lt_succ_of_lt b)⟩

def reroute (x : Tree) (t : Nat) (f : BForm) : Tree :=
  ⟨fun j => if j<t then x.val j else if j=t then some f else none,
    t+1,fun j l => by simp [show ¬j<t by omega,show j≠t by omega]⟩

section
variable (m : Memory s) (v : Val H) (h : H)
def Good (s : Slice H) (v : Val H) (t : Nat) (g : H) (o : Option BForm) (w : H) :=
  s t g w ∧ (o=none → w=g) ∧
    ∀ f, o=some f → dst s v f t w → dst s v (box f) t g

theorem pick (m : Memory s) (t : Nat) (g : H) (o : Option BForm) :
    ∃ w, Good s v t g o w := by
  cases o with
  | none => exact ⟨g,(m.eqv _).refl _,fun _ => rfl,fun _ b => by cases b⟩
  | some a =>
    by_cases d : ∃ w, s t g w ∧ ¬dst s v a t w
    · obtain ⟨w,b,c⟩ := d
      refine ⟨w,b,(fun u => by cases u),fun f j p => ?_⟩
      cases j
      exact False.elim (c p)
    · refine ⟨g,(m.eqv _).refl _,(fun u => by cases u),fun f j _ => ?_⟩
      cases j
      exact fun w b => Classical.byContradiction (fun p => d ⟨w,b,p⟩)
noncomputable def response (t : Nat) (g : H) (o : Option BForm) : H := (pick v m t g o).choose
noncomputable def run (x : Tree) : Nat → H
  | 0 => h
  | i+1 => response m v i (run x i) (x.val i)

theorem advance (x : Tree) (i : Nat) :
    Good s v i (run m v h x i) (x.val i) (run m v h x (i+1)) := by
  rw [run]
  exact (pick v m i (run m v h x i) (x.val i)).choose_spec

theorem stable (x : Tree) {n : Nat} (p : ∀ j, n≤j → x.val j=none) {j : Nat} (d : n≤j) :
    run m v h x j=run m v h x n := by
  induction d with
  | refl => rfl
  | @step t l u => exact ((advance m v h x t).2.1 (p t l)).trans u

noncomputable def endpt (x : Tree) := run m v h x x.property.choose

theorem stop (x : Tree) {n : Nat} (p : ∀ j, n≤j → x.val j=none) :
    endpt m v h x=run m v h x n := by
  rcases Nat.le_total x.property.choose n with l|l
  · exact (stable m v h x x.property.choose_spec l).symm
  exact stable m v h x p l

theorem samePrefix {x y : Tree} {n : Nat} (d : T n x y) :
    run m v h x n=run m v h y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (Tmem.back _ _ _ d),d n (Nat.lt_succ_self _)]

theorem linked (x : Tree) (t : Nat) : s t (run m v h x t) (endpt m v h x) := by
  have u : ∀ j, t≤j → s t (run m v h x t) (run m v h x j) := by
    intro j l
    induction l with
    | refl => exact (m.eqv _).refl _
    | @step n k a => exact (m.eqv _).trans a (earlier m (advance m v h x n).1 k)
  obtain ⟨n,p⟩ := x.property
  rw [stop m v h x (n:=t+n) (fun j l => p j (by omega))]
  exact u _ (by omega)
end

section
variable (m : Memory s) (v : Val H) (h : H)
noncomputable def pull : Val Tree := fun i t x => v i t (endpt m v h x)

theorem lift (a : BForm) (x : Tree) (n : Nat) :
    dst T (pull m v h) a n x ↔ dst s v a n (endpt m v h x) := by
  induction a generalizing x n with
  | atom _ => rfl
  | next _ ih => exact ih _ _
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | untilF _ _ ih jh => simp only [dst,ih,jh]
  | box f ih =>
    have e := linked m v h x n
    constructor
    · intro a
      let y := reroute x n f
      have j : T n x y := fun i b => (if_pos b).symm
      have z := (ih y n).mp (a y j)
      have t : y.val n=some f := by simp [y,reroute]
      have w : ∀ i, n+1≤i → y.val i=none := by
        intro i l
        simp [y,reroute,show ¬i<n by omega,show i≠n by omega]
      rw [stop m v h y w] at z
      have d := (advance m v h y n).2.2 f t z
      rw [←samePrefix m v h j] at d
      exact (equal m e f v).mp d
    · intro a y j
      have z := linked m v h y n
      rw [← samePrefix m v h j] at z
      exact (ih y n).mpr (a _ ((m.eqv n).trans ((m.eqv n).symm e) z))

theorem root_ok : endpt m v h root=h :=
  (stop m v h root (n:=0) (fun _ _ => rfl)).trans rfl
end

def Supports (s : Slice H) (h : H) (P : BForm → Prop) :=
  ∃ v, ∀ a, P a → dst s v a 0 h

theorem theories {P : BForm → Prop} (m : Memory s) (u : Supports s h P) :
    Supports T root P := by
  obtain ⟨v,w⟩ := u
  refine ⟨pull m v h,fun a b => (lift m v h a _ _).mpr ?_⟩
  rw [root_ok]
  exact w a b

theorem universal : AllForms T root := by
  rintro a ⟨A,r,q,x,b,e⟩
  exact ⟨pull b q x,(lift b q x a _ _).mpr (by rw [root_ok];exact e)⟩

theorem not_testable (P : List BForm) :
    ¬ (∀ {A : Type} (r : Slice A) (x : A), Memory r → (AllForms r x ↔ Pass r x P)) := by
  intro a
  obtain ⟨r,m,e,z⟩ := no_finite P Tmem ((a T root Tmem).mp universal)
  exact z ((a r root m).mpr e)

def TheoryUniversal (s : Slice H) (h : H) :=
  ∀ (P : BForm → Prop), (∃ (D : Type) (q : Slice D) (g : D), Memory q ∧ Supports q g P) →
    Supports s h P

theorem theory_universal : TheoryUniversal T root := by
  rintro P ⟨D,q,g,m,u⟩
  exact theories m u

theorem singletons (b : TheoryUniversal s h) : AllForms s h := by
  rintro a ⟨D,q,w,g,m,e⟩
  obtain ⟨v,u⟩ := b (fun f => f=a) ⟨D,q,g,m,w,fun f p => by rw [p];exact e⟩
  exact ⟨v,u a rfl⟩

def Shares (s : Slice H) (h : H) (P : List BForm) :=
  Supports s h (fun f => f ∈ P)

theorem stack_mem {A : Type} {x : A} {w : List A} {d : List (List A)} (t : w ∈ d) (b : x ∈ w) :
    x ∈ d.join := by
  induction t with
  | head => exact List.mem_append_of_mem_left _ b
  | tail _ _ j => exact List.mem_append_of_mem_right _ j

theorem joint_compression {P : List BForm} (m : Memory s) (u : Shares s h P) :
    ∃ r : Slice H, Memory r ∧ Shares r h P ∧ ¬AllForms r h := by
  obtain ⟨v,e⟩ := u
  let obs := fun f : BForm => (scopes f).map (fun g => (g,v))
  let l := (P.map obs).join
  have sub : ∀ f ∈ P, ∀ a ∈ scopes f, (a,v) ∈ l := by
    intro f b a p
    exact stack_mem (w:=obs f) (List.mem_map.mpr ⟨f,b,rfl⟩) (List.mem_map.mpr ⟨a,p,rfl⟩)
  obtain ⟨c,w⟩ := finite s l
  let k := 2^l.length
  have b := memory s l
  refine ⟨same s l,b,⟨v,fun f p => (unchanged m (sub f p) _ _).mpr (e _ p)⟩,fun z => ?_⟩
  obtain ⟨y,_,d,q⟩ := (ArityFamily.correspondence b h k).mp (z _ (arb k))
  let p := fun i : Fin (k+1) => c (y i.val)
  have j : ∀ i j, p i=p j → i=j := by
    intro i j r
    have a := Nat.le_of_lt_succ i.isLt
    have a' := Nat.le_of_lt_succ j.isLt
    apply Fin.ext
    apply q _ _ a a'
    exact w _ _ ((b.eqv _).trans ((b.eqv _).symm (d _ a)) (d _ a')) r
  exact Nat.not_succ_le_self k (LinearSplit.limit_of_injection p j)


open Blocks Encoding
def A : BForm :=
  let p := atom 0
  box (conj (sometimes (always p)) (always (neg (box (next p)))))
def B : BForm :=
  let p := atom 0
  box (always (implies p (box p)))

theorem sizes : (scopes A).length=2 ∧ (scopes B).length=2 ∧
    BitSyntax.extent A=1 ∧ BitSyntax.extent B=1 := ⟨rfl,rfl,rfl,rfl⟩

theorem split :
    (dst s v A 0 h ∧ dst s v B 0 h) ↔ dst s v FibCompletion.formula 0 h := by
  constructor
  · rintro ⟨a,b⟩ g e
    exact ⟨(a g e).1,(glob ..).mpr fun t l =>
      ⟨(glob ..).mp (a g e).2 t l,(glob ..).mp (b g e) t l⟩⟩
  · intro u
    exact ⟨fun g e => ⟨(u g e).1,(glob ..).mpr fun t l =>
      ((glob ..).mp (u g e).2 t l).1⟩,fun g e =>
      (glob ..).mpr fun t l => ((glob ..).mp (u g e).2 t l).2⟩

theorem fixed_pair (h : Path) :
    (∃ w, dst through w A 0 h) ∧ (∃ w, dst through w B 0 h) ∧
    (¬ ∃ w, dst through w A 0 h ∧ dst through w B 0 h) ∧
    (∃ (D : Type) (q : Slice D) (g : D) (w : Val D), Memory q ∧ FibExt.Distinct q ∧
      dst q w A 0 g ∧ dst q w B 0 g) := by
  have t := split.mpr FibCompletion.model
  have m : Memory FibCompletion.r := Sample.memory prefix_mem Subtype.val
  exact ⟨FibExt.binary h A (Nat.le_of_eq sizes.1) ⟨_,_,_,_,m,t.1⟩,
         FibExt.binary h B (Nat.le_of_eq sizes.2.1) ⟨_,_,_,_,m,t.2⟩,
         fun ⟨_,z⟩ => FibCompletion.impossible prefix_mem (FibCompletion.binary_full h) (split.mp z),
         ⟨_,_,_,_,m,FibCompletion.distinct,t⟩⟩


/- Histories escape every finite set of labels. -/
abbrev Drift := {x : Nat → Nat // ∀ k, ∃ n, ∀ j, n≤j → k≤x j ∨ x j=0}
def D : Slice Drift := fun n x y => ∀ j, j<n → x.val j=y.val j
def base : Drift := ⟨fun _ => 0,fun _ => ⟨0,fun _ _ => .inr rfl⟩⟩
theorem Dmem : Memory D :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun p _ b => (p _ b).symm,fun p q _ b => (p _ b).trans (q _ b)⟩,
    fun _ _ _ a j b => a j (Nat.lt_succ_of_lt b)⟩


def readCode (l : List BForm) (x : Drift) : Tree :=
  ⟨fun t => (none :: l.map some).getD (x.val t) none, by
    obtain ⟨n,d⟩ := x.property (l.length+1)
    refine ⟨n,fun j u => ?_⟩
    rcases d j u with w|w
    · have p : (none :: l.map some).get? (x.val j)=none :=
        List.get?_eq_none.mpr (by simpa using w)
      simp [List.getD,p]
    · simp [w,List.getD]⟩

def jump (x : Drift) (n k : Nat) : Drift :=
  ⟨fun j => if j<n then x.val j else if j=n then k else 0,
    fun _ => ⟨n+1,fun j b => .inr (by simp [show ¬j<n by omega,show j≠n by omega])⟩⟩

theorem readJump (l : List BForm) (x : Drift) (n : Nat) (f : BForm) (e : f ∈ l) :
    ∃ y, D n x y ∧ readCode l y=reroute (readCode l x) n f := by
  obtain ⟨i,p⟩ := List.mem_iff_get.mp e
  refine ⟨jump x n (i.val+1),fun j b => (if_pos b).symm,Subtype.eq (funext fun j => ?_)⟩
  by_cases b : j<n
  · simp [readCode,jump,reroute,b]
  by_cases z : j=n
  · subst j
    have a : (l.map some).get? i.val=some (some f) := by
      rw [List.get?_map,List.get?_eq_some.mpr ⟨i.isLt,p⟩]
      rfl
    simp [readCode,jump,reroute,List.getD,a]
  simp [readCode,jump,reroute,b,z,List.getD]

section
variable (m : Memory s) (v : Val H) (h : H) (l : List BForm)
noncomputable def push : Val Drift := fun i t x => pull m v h i t (readCode l x)

theorem transfer (a : BForm) (u : ∀ f ∈ scopes a, f ∈ l) (x : Drift) (n : Nat) :
    dst D (push m v h l) a n x ↔ dst s v a n (endpt m v h (readCode l x)) := by
  induction a generalizing x n with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih u _ _)
  | next _ ih => exact ih u _ _
  | conj f g ih jh =>
    exact and_congr
      (ih (fun _ w => u _ (List.mem_append_of_mem_left _ w)) _ _)
      (jh (fun _ w => u _ (List.mem_append_of_mem_right _ w)) _ _)
  | untilF f g ih jh =>
    have u1 := ih (fun _ w => u _ (List.mem_append_of_mem_left _ w))
    have u2 := jh (fun _ w => u _ (List.mem_append_of_mem_right _ w))
    simp only [dst,u1,u2]
  | box f ih =>
    have e := linked m v h (readCode l x) n
    have a := ih (fun _ w => u _ (.tail _ w))
    constructor
    · intro d
      obtain ⟨y,j,r⟩ := readJump l x n f (u f (.head _))
      have z := (a y n).mp (d y j)
      rw [r] at z
      let w := reroute (readCode l x) n f
      have k : T n (readCode l x) w := fun i b => (if_pos b).symm
      have t : w.val n=some f := by simp [w,reroute]
      have b : ∀ i, n+1≤i → w.val i=none := by
        intro i p
        simp [w,reroute,show ¬i<n by omega,show i≠n by omega]
      rw [stop m v h w b] at z
      have d' := (advance m v h w n).2.2 f t z
      rw [←samePrefix m v h k] at d'
      exact (equal m e f v).mp d'
    · intro d y j
      have k : T n (readCode l x) (readCode l y) := by
        intro i b
        simp only [readCode,j i b]
      have z := linked m v h (readCode l y) n
      rw [←samePrefix m v h k] at z
      exact (a y n).mpr (d _ ((m.eqv n).trans ((m.eqv n).symm e) z))
end

theorem bounded_transfer (l : List BForm) {P : BForm → Prop}
    (b : ∀ a, P a → ∀ f ∈ scopes a, f ∈ l) (m : Memory s) (u : Supports s h P) :
    Supports D base P := by
  obtain ⟨v,d⟩ := u
  refine ⟨push m v h l,fun a p => (transfer m v h l a (b a p) _ _).mpr ?_⟩
  have e : readCode l base=root := Subtype.eq (funext fun _ => rfl)
  rw [e,root_ok];exact d a p

theorem finite_transfer {P : List BForm} (m : Memory s) (u : Shares s h P) :
    Shares D base P :=
  bounded_transfer (P.map scopes).join (fun a p _ k =>
    stack_mem (w:=scopes a) (List.mem_map.mpr ⟨a,p,rfl⟩) k) m u

theorem all_drift : AllForms D base := by
  rintro a ⟨H,s,v,h,m,u⟩
  obtain ⟨w,b⟩ := finite_transfer (P:=[a]) (h:=h) m ⟨v,fun f p => by
    change f ∈ [a] at p
    cases p with
    | head => exact u
    | tail _ g => cases g⟩
  exact ⟨w,b a (List.Mem.head _)⟩

/- A countable background enforcing infinitely many marked children at
   every node, but only finitely many marks along any admissible path. -/
def zeros : Nat → BForm
  | 0 => neg (neg (atom 0))
  | i+1 => conj (zeros i) (neg (atom (i+1)))
def label (i : Nat) := conj (zeros i) (atom (i+1))
def stopMark := box (sometimes (always (neg (atom 0))))
def repeatMark (i : Nat) := box (always (neg (box (neg (next (box (label i)))))))
def Gamma (f : BForm) := f=stopMark ∨ ∃ i, f=repeatMark i

theorem zeros_iff (n : Nat) : dst s v (zeros n) t h ↔
    v 0 t h ∧ ∀ j, j<n → ¬v (j+1) t h := by
  induction n with
  | zero => simp [zeros,dst,Nat.not_lt_zero]
  | succ n ih =>
    rw [zeros]
    change (dst s v (zeros n) t h ∧ ¬v (n+1) t h) ↔ _
    rw [ih]
    exact ⟨fun ⟨⟨p,q⟩,r⟩ => ⟨p,fun j e => by
      by_cases d : j=n
      · rw [d];exact r
      exact q _ (by omega)⟩,fun ⟨p,q⟩ =>
      ⟨⟨p,fun j e => q j (by omega)⟩,q n (by omega)⟩⟩

theorem label_unique {j : Nat} (p : dst s v (label i) t h)
    (q : dst s v (label j) t h) : i=j := by
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact False.elim (((zeros_iff _).mp q.1).2 i e p.2)
  · exact e
  · exact False.elim (((zeros_iff _).mp p.1).2 j e q.2)

def paint : Val Tree
  | _,0,_ => False
  | 0,t+1,x => x.val t≠none
  | i+1,t+1,x => x.val t=some (atom i)

theorem paint_gamma (a : BForm) (p : Gamma a) : dst T paint a 0 root := by
  rcases p with rfl | ⟨i,rfl⟩
  · intro x _
    obtain ⟨n,b⟩ := x.property
    refine (eventually ..).mpr ⟨n+1,Nat.zero_le _,(glob ..).mpr ?_⟩
    rintro (_|j) d
    · exact False.elim (Nat.not_succ_le_zero _ d)
    exact fun r => r (b j (by omega))
  · intro x _
    refine (glob ..).mpr ?_
    intro n _ z
    let y := reroute x n (atom i)
    apply z y (fun _ k => (if_pos k).symm)
    intro w e
    have d : w.val n=some (atom i) :=
      (e n (Nat.lt_succ_self n)).symm.trans (by simp [y,reroute])
    refine ⟨(zeros_iff _).mpr ⟨?_,?_⟩,d⟩
    · change w.val n≠none
      simp [d]
    · intro j l
      change w.val n≠some (atom j)
      simp [d,show i≠j by omega]

theorem gamma_model : Supports T root Gamma := ⟨paint,paint_gamma⟩

theorem marked {w : Val Drift} (e : ∀ a, Gamma a → dst D w a 0 base)
    (x : Drift) (n i : Nat) :
    ∃ y, D n x y ∧ ∀ z, D (n+1) y z → dst D w (label i) (n+1) z := by
  have a := (glob ..).mp (e _ (.inr ⟨i,rfl⟩) x (fun _ b => by omega)) n (Nat.zero_le _)
  exact Classical.byContradiction fun b => a fun y u g => b ⟨y,u,g⟩

theorem high {w : Val Drift} (e : ∀ a, Gamma a → dst D w a 0 base)
    (x : Drift) (n : Nat) :
    ∃ y, D n x y ∧ n≤y.val n ∧ ∀ z, D (n+1) y z → w 0 (n+1) z := by
  let f := fun i => (marked e x n i).choose
  have b (i : Nat) : D n x (f i) ∧ ∀ z, D (n+1) (f i) z → dst D w (label i) (n+1) z :=
    (marked e x n i).choose_spec
  have g : ∃ i, n≤(f i).val n := by
    apply Classical.byContradiction
    intro d
    let c : Fin (n+1) → Fin n := fun i => ⟨(f i.val).val n,Nat.lt_of_not_ge (fun l => d ⟨i.val,l⟩)⟩
    apply Nat.not_succ_le_self n
    apply LinearSplit.limit_of_injection c
    intro i j u
    apply Fin.ext
    apply label_unique ((b i.val).2 _ ((Dmem.eqv _).refl _))
    apply (b j.val).2
    intro k l
    by_cases a : k=n
    · subst k;exact congrArg Fin.val u.symm
    exact ((b j.val).1 k (by omega)).symm.trans ((b i.val).1 k (by omega))
  obtain ⟨i,p⟩ := g
  exact ⟨f i,(b i).1,p,fun z l => ((zeros_iff _).mp ((b i).2 z l).1).1⟩

theorem omitted : ¬ Supports D base Gamma := by
  rintro ⟨w,e⟩
  let f : Nat → Drift := Nat.rec base (fun n x => (high e x n).choose)
  have a (n : Nat) : D n (f n) (f (n+1)) ∧ n≤(f (n+1)).val n ∧
      ∀ z, D (n+1) (f (n+1)) z → w 0 (n+1) z := (high e (f n) n).choose_spec
  let g : Drift := ⟨fun n => (f (n+1)).val n,
    fun k => ⟨k,fun j b => .inl (Nat.le_trans b (a j).2.1)⟩⟩
  have z (t : Nat) : D t g (f t) := by
    intro i l
    induction l with
    | refl => rfl
    | step p ih => exact ih.trans ((a _).1 i p)
  obtain ⟨n,_,u⟩ := (eventually ..).mp (e _ (.inl rfl) g (fun _ l => by omega))
  exact (glob ..).mp u (n+1) (Nat.le_succ _) ((a n).2.2 g ((Dmem.eqv _).symm (z _)))

theorem separation : AllForms D base ∧ ¬ TheoryUniversal D base :=
  ⟨all_drift,fun e => omitted (e Gamma ⟨_,_,_,Tmem,gamma_model⟩)⟩

theorem finite_parts :
    (∀ P : List BForm, (∀ a ∈ P, Gamma a) → Shares D base P) ∧ ¬ Supports D base Gamma := by
  obtain ⟨w,e⟩ := gamma_model
  exact ⟨fun P p => finite_transfer (h:=root) Tmem ⟨w,fun a b => e a (p a b)⟩,omitted⟩

/- A countable test for preservation of whole theories.
   Two extra clauses give a chosen blank continuation at each node. -/
def quiet := next (always (neg (atom 0)))
def reset := box (always (neg (box (neg quiet))))
def Delta (f : BForm) := Gamma f ∨ f=quiet ∨ f=reset
theorem paint_delta (a : BForm) (p : Delta a) : dst T paint a 0 root := by
  have g : ∀ a, Gamma a → dst T paint a 0 root := paint_gamma
  rcases p with d | rfl | rfl
  · exact g a d
  · refine (glob ..).mpr ?_
    rintro (_|t) b
    · exact False.elim (Nat.not_succ_le_zero _ b)
    exact fun e => e rfl
  · intro x _
    refine (glob ..).mpr ?_
    intro n _ z
    let y : Tree := ⟨fun j => if j<n then x.val j else none,
                      n,fun _ b => if_neg (Nat.not_lt_of_le b)⟩
    apply z y (fun _ b => (if_pos b).symm)
    refine (glob ..).mpr ?_
    rintro (_|t) b
    · exact False.elim (Nat.not_succ_le_zero _ b)
    exact fun e => e (if_neg (by omega))

theorem delta_model : Supports T root Delta := ⟨paint,paint_delta⟩

open Repair (pair)
def num : BForm → Nat
  | atom i => pair 0 i
  | neg f => pair 1 (num f)
  | next f => pair 2 (num f)
  | box f => pair 3 (num f)
  | conj f g => pair 4 (pair (num f) (num g))
  | untilF f g => pair 5 (pair (num f) (num g))

theorem pair_iff {a b c d : Nat} : pair a b=pair c d ↔ a=c ∧ b=d :=
  ⟨Repair.pair_injective,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem num_inj (f g : BForm) : num f=num g → f=g := by
  induction f generalizing g <;> cases g <;> simp [num,pair_iff] <;> solve
    | exact fun a => by solve | apply_assumption; assumption
    | intro a b; constructor <;> apply_assumption <;> assumption

def Shows (s : Slice H) (v : Val H) (t : Nat) (x : H) (f : BForm) :=
  ∀ y, s (t+1) x y → dst s v (label (num f)) (t+1) y

open Classical in
noncomputable def mark (s : Slice H) (v : Val H) (t : Nat) (x : H) : Option BForm :=
  if u : ∃ f, Shows s v t x f then some u.choose else none

theorem code_mark (m : Memory s) {f : BForm} (p : Shows s v t x f) :
    mark s v t x=some f := by
  have d : ∃ f, Shows s v t x f := ⟨f,p⟩
  rw [mark,dif_pos d]
  exact congrArg some (num_inj _ _ (label_unique (d.choose_spec x ((m.eqv _).refl _))
    (p x ((m.eqv _).refl _))))

theorem code_blank (m : Memory s) (p : ¬ v 0 (t+1) x) : mark s v t x=none := by
  have d : ¬∃ f, Shows s v t x f := by
    rintro ⟨f,u⟩
    exact p ((zeros_iff _).mp (u x ((m.eqv _).refl _)).1).1
  rw [mark,dif_neg d]

theorem code_same (m : Memory s) (d : s (t+1) x y) : mark s v t x=mark s v t y := by
  by_cases b : ∃ f, Shows s v t x f
  · obtain ⟨f,w⟩ := b
    exact (code_mark m w).trans (code_mark m (f:=f)
      (fun z a => w z ((m.eqv _).trans d a))).symm
  have q : ¬ ∃ f, Shows s v t y f := by
    rintro ⟨f,w⟩
    exact b ⟨f,fun z a => w z ((m.eqv _).trans ((m.eqv _).symm d) a)⟩
  rw [mark,dif_neg b,mark,dif_neg q]

structure Cover (s : Slice H) (h : H) (p : H → Tree) : Prop where
  main : p h=root
  forth : ∀ x, s 0 h x → ∀ t y, s t x y → T t (p x) (p y)
  back : ∀ x, s 0 h x → ∀ t y, T t (p x) y → ∃ z, s t x z ∧ p z=y

section
open Classical

theorem blanks (m : Memory s) (e : ∀ a, Delta a → dst s v a 0 h) (u : s 0 h x) (t : Nat) :
    ∃ y, s t x y ∧ ∀ j, t≤j → mark s v j y=none := by
  have d := (glob ..).mp (e _ (.inr (.inr rfl)) x u) t (Nat.zero_le _)
  apply Classical.byContradiction
  intro b
  exact d fun y w g => b ⟨y,w,fun j l =>
    code_blank m ((glob ..).mp g (j+1) (Nat.succ_le_succ l))⟩

theorem branch (m : Memory s) (e : ∀ a, Delta a → dst s v a 0 h) (u : s 0 h x) (t : Nat) (o : Option BForm) :
    ∃ y, s t x y ∧ mark s v t y=o := by
  cases o with
  | none =>
    obtain ⟨y,b,w⟩ := blanks m e u t
    exact ⟨y,b,w t (Nat.le_refl _)⟩
  | some f =>
    have d := (glob ..).mp (e _ (.inl (.inr ⟨num f,rfl⟩)) x u) t (Nat.zero_le _)
    exact Classical.byContradiction fun b => d fun y w g =>
      b ⟨y,w,code_mark m (f:=f) g⟩

theorem record_end (m : Memory s) (e : ∀ a, Delta a → dst s v a 0 h) (u : s 0 h x) : Modest (fun n => mark s v n x) := by
  obtain ⟨n,_,a⟩ := (eventually ..).mp (e _ (.inl (.inl rfl)) x u)
  exact ⟨n,fun j b => code_blank m ((glob ..).mp a (j+1) (by omega))⟩

theorem extendCodes (m : Memory s) (e : ∀ a, Delta a → dst s v a 0 h) (u : s 0 h x) (y : Tree) (n : Nat)
    (z : ∀ j, j<n → mark s v j x=y.val j) (k : Nat) (b : n≤k) :
    ∃ w, s n x w ∧ ∀ j, j<k → mark s v j w=y.val j := by
  induction b with
  | refl => exact ⟨x,(m.eqv _).refl _,z⟩
  | @step k a ih =>
    obtain ⟨w,d,p⟩ := ih
    obtain ⟨q,r,g⟩ := branch m e (FibSplit.root m u d) k (y.val k)
    refine ⟨q,(m.eqv _).trans d (earlier m r a),fun j l => ?_⟩
    by_cases h : j=k
    · subst j;exact g
    exact (code_same (v:=v) (t:=j) m (earlier m r (by omega))).symm.trans (p j (by omega))

theorem project (m : Memory s) (e : ∀ a, Delta a → dst s v a 0 h) : ∃ p, Cover s h p := by
  let p : H → Tree := fun x =>
    if u : s 0 h x then ⟨fun n => mark s v n x,record_end m e u⟩ else root
  have d (x : H) (u : s 0 h x) (n : Nat) : (p x).val n=mark s v n x := by
    simp only [p,dif_pos u]
  refine ⟨p,Subtype.eq (funext fun n => ?_),?_,?_⟩
  · rw [d h ((m.eqv _).refl _)]
    exact code_blank m ((glob ..).mp (e quiet (.inr (.inl rfl))) (n+1) (by omega))
  · intro x u t y q j l
    rw [d x u,d y (FibSplit.root m u q)]
    exact code_same m (earlier m q l)
  · intro x u t y q
    obtain ⟨n,a⟩ := y.property
    have z : ∀ j, j<t → mark s v j x=y.val j := fun j l => (d x u j).symm.trans (q j l)
    obtain ⟨w,k,b⟩ := extendCodes m e u y t z (t+n) (by omega)
    obtain ⟨g,i,r⟩ := blanks m e (FibSplit.root m u k) (t+n)
    have j : s t x g := (m.eqv _).trans k (earlier m i (by omega))
    refine ⟨g,j,Subtype.eq (funext fun l => ?_)⟩
    rw [d g (FibSplit.root m u j)]
    by_cases h : l<t+n
    · exact (code_same m (earlier m i h)).symm.trans (b _ h)
    exact (r _ (by omega)).trans (a _ (by omega)).symm
end

theorem cover_lift {p : H → Tree} (m : Memory s) (c : Cover s h p)
    (w : Val Tree) (a : BForm) (t : Nat) (x : H) (u : s 0 h x) :
    dst s (fun i t z => w i t (p z)) a t x ↔ dst T w a t (p x) := by
  induction a generalizing t x with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih _ _ u)
  | next _ ih => exact ih _ _ u
  | conj f g ih jh => exact and_congr (ih _ _ u) (jh _ _ u)
  | untilF f g ih jh =>
    have a := fun j => ih j x u
    have b := fun j => jh j x u
    simp only [dst,a,b]
  | box f ih =>
    constructor
    · intro b y a
      obtain ⟨z,d,rfl⟩ := c.back x u t y a
      exact (ih _ _ (FibSplit.root m u d)).mp (b _ d)
    · intro b y a
      exact (ih _ _ (FibSplit.root m u a)).mpr (b _ (c.forth x u t y a))

theorem covered {p : H → Tree} (m : Memory s) (c : Cover s h p) : TheoryUniversal s h := by
  intro P u
  obtain ⟨w,a⟩ := theory_universal P u
  refine ⟨fun i t z => w i t (p z),fun f b => (cover_lift m c w f 0 h ((m.eqv _).refl _)).mpr ?_⟩
  rw [c.main]
  exact a f b

theorem characterization (m : Memory s) (h : H) :
    (TheoryUniversal s h ↔ Supports s h Delta) ∧
    (TheoryUniversal s h ↔ ∃ p, Cover s h p) := by
  have a : TheoryUniversal s h → Supports s h Delta :=
    fun b => b Delta ⟨_,_,_,Tmem,delta_model⟩
  have b : Supports s h Delta → ∃ p, Cover s h p := fun ⟨_,e⟩ => project m e
  have c : (∃ p, Cover s h p) → TheoryUniversal s h := fun ⟨_,d⟩ => covered m d
  exact ⟨⟨a,fun u => c (b u)⟩,⟨fun u => b (a u),c⟩⟩


/- Each individual test can be limited to two occurrences of box. -/
def uniform (i : Nat) := box (always (implies (atom i) (box (atom i))))
def findLabel (i : Nat) := box (always (neg (box (neg (next (label i))))))
def Basis (f : BForm) := f=quiet ∨ f=reset ∨ f=stopMark ∨
  (∃ i, f=uniform i) ∨ (∃ i, f=findLabel i)

theorem basis_budget (f : BForm) (p : Basis f) : (scopes f).length≤2 := by
  rcases p with rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · exact Nat.zero_le _
  · exact Nat.le_refl 2
  · exact Nat.le_succ 1
  · exact Nat.le_refl 2
  · have b : scopes (zeros i)=[] := by
      induction i with
      | zero => rfl
      | succ i ih => simp [zeros,scopes,ih]
    simp [findLabel,always,sometimes,truth,implies,label,scopes,b]

theorem basis_model : Supports T root Basis := by
  refine ⟨paint,fun a p => ?_⟩
  rcases p with rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · exact paint_delta _ (.inr (.inl rfl))
  · exact paint_delta _ (.inr (.inr rfl))
  · exact paint_gamma _ (.inl rfl)
  · intro x _
    refine (glob ..).mpr ?_
    intro t _
    refine (imp ..).mpr ?_
    intro d y b
    change paint i t y
    change paint i t x at d
    cases t with
    | zero => cases i <;> exact d
    | succ t =>
      have g := b t (Nat.lt_succ_self t)
      cases i <;> simp only [paint,g] at d ⊢ <;> exact d
  · intro x u
    refine (glob ..).mpr ?_
    intro t l d
    have z := (glob ..).mp (paint_gamma (repeatMark i) (.inr ⟨i,rfl⟩) x u) t l
    exact z fun y b p => d y b (p y ((Tmem.eqv _).refl _))

theorem basis_delta (m : Memory s) (u : Supports s h Basis) : Supports s h Delta := by
  obtain ⟨w,e⟩ := u
  refine ⟨w,fun a b => ?_⟩
  rcases b with (rfl|⟨i,rfl⟩)|rfl|rfl
  · exact e _ (.inr (.inr (.inl rfl)))
  · intro x d
    refine (glob ..).mpr ?_
    intro n l p
    have b := (glob ..).mp (e (findLabel i) (.inr (.inr (.inr (.inr ⟨i,rfl⟩)))) x d) n l
    apply b
    intro y j g
    apply p y j
    intro z r
    have k := FibSplit.root m d j
    have copy (f : H) (a : s 0 h f) (f' : H) (a' : s (n+1) f f') (i : Nat) :
        w i (n+1) f → w i (n+1) f' := by
      have z := e (uniform i) (.inr (.inr (.inr (.inl ⟨i,rfl⟩)))) f a
      exact fun q => (imp ..).mp ((glob ..).mp z _ (Nat.zero_le _)) q f' a'
    have c := copy y k z r
    have g' := (zeros_iff _).mp g.1
    exact ⟨(zeros_iff _).mpr ⟨c 0 g'.1,fun j l f => g'.2 j l
      (copy z (FibSplit.root m k r) y ((m.eqv _).symm r) _ f)⟩,c _ g.2⟩
  · exact e _ (.inl rfl)
  · exact e _ (.inr (.inl rfl))

theorem basis_iff (m : Memory s) (h : H) :
    TheoryUniversal s h ↔ Supports s h Basis :=
  ⟨fun d => d Basis ⟨_,_,_,Tmem,basis_model⟩,
   fun u => (characterization m h).1.mpr (basis_delta m u)⟩

/- One box sees only the designated classes. Keep all of these and
   separate the other histories immediately upon departure. -/
def trim : Slice Tree :=
  fun t x y => (T t root x ∧ T t root y) ∨ x=y

theorem trim_mem : Memory trim := by
  constructor
  · intro t
    constructor
    · exact fun _ => .inr rfl
    · exact fun p => p.imp And.symm Eq.symm
    · intro x y z p q
      rcases p with ⟨r,_⟩|rfl
      · rcases q with ⟨_,b⟩|rfl
        · exact .inl ⟨r,b⟩
        · exact .inl ⟨r,by assumption⟩
      · exact q
  · intro t x y e
    exact e.imp (fun p => ⟨Tmem.back _ _ _ p.1,Tmem.back _ _ _ p.2⟩) id

theorem trim_main (t : Nat) (x : Tree) : trim t root x ↔ T t root x := by
  constructor
  · rintro (⟨_,b⟩|rfl)
    · exact b
    · exact (Tmem.eqv _).refl _
  · exact fun b => .inl ⟨(Tmem.eqv _).refl _,b⟩

theorem one (w : Val Tree) (a : BForm) (t : Nat) (x : Tree)
    (b : (scopes a).length≤1) (p : x=root ∨ (scopes a).length=0) :
    dst trim w a t x ↔ dst T w a t x := by
  induction a generalizing t x with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih _ _ b p)
  | next _ ih => exact ih _ _ b p
  | box f ih =>
    simp only [scopes,List.length_cons] at p b
    have d : x=root := p.resolve_right id
    subst x
    exact forall_congr' fun y => imp_congr (trim_main _ _)
      (ih t y (by omega) (.inr (by omega)))
  | conj f g ih jh =>
    simp only [scopes,List.length_append] at p b
    exact and_congr (ih _ _ (by omega) (p.imp_right fun _ => by omega))
      (jh _ _ (by omega) (p.imp_right fun _ => by omega))
  | untilF f g ih jh =>
    simp only [scopes,List.length_append] at p b
    have l := fun n => ih n x (by omega) (p.imp_right fun _ => by omega)
    have r := fun n => jh n x (by omega) (p.imp_right fun _ => by omega)
    simp only [dst,l,r]

theorem missing : ¬ TheoryUniversal trim root := by
  intro u
  obtain ⟨p,c⟩ := (characterization trim_mem root).2.mp u
  let x := reroute root 0 (atom 0)
  have a : ¬T 1 root x := by
    intro e
    have j := e 0 (by decide)
    simp [root,x,reroute] at j
  have d : trim 0 root x := (trim_main ..).mpr (fun _ l => by omega)
  have b (f : BForm) : p x=reroute (p x) 1 f := by
    obtain ⟨z,r,g⟩ := c.back x d 1 (reroute (p x) 1 f) (fun _ l => (if_pos l).symm)
    exact (congrArg p (r.resolve_left (fun w => a w.1))).trans g
  have z := congrArg (fun y : Tree => y.val 1) ((b (atom 0)).symm.trans (b (atom 1)))
  simp [reroute] at z

theorem no_unary (P : BForm → Prop) (b : ∀ a, P a → (scopes a).length≤1) :
    ¬ (∀ {A : Type} (r : Slice A) (x : A), Memory r →
        (TheoryUniversal r x ↔ Supports r x P)) := by
  intro z
  obtain ⟨w,d⟩ := (z T root Tmem).mp theory_universal
  exact missing ((z trim root trim_mem).mpr
    ⟨w,fun a g => (one w a _ _ (b a g) (.inl rfl)).mpr (d a g)⟩)


/- Arbitrary finite batches, including negative outcomes, have exactly
   the same satisfiability profile on T and D. -/
theorem indistinguishable (P : List BForm) : Shares T root P ↔ Shares D base P :=
  ⟨finite_transfer Tmem, theories Dmem⟩

theorem no_batch (P : List BForm) :
    ¬ (∀ {A : Type} (r : Slice A) (x : A), Memory r →
        (TheoryUniversal r x ↔ Shares r x P)) := by
  intro z
  exact separation.2 ((z D base Dmem).mpr ((indistinguishable P).mp
    ((z T root Tmem).mp theory_universal)))

def EntailsAt (s : Slice H) (h : H) (P : BForm → Prop) (a : BForm) :=
  ∀ v, (∀ f, P f → dst s v f 0 h) → dst s v a 0 h

def Consequence (P : BForm → Prop) (a : BForm) :=
  ∀ {A : Type} (r : Slice A) (x : A), Memory r → EntailsAt r x P a

theorem consequence_iff (m : Memory s) (h : H) :
    TheoryUniversal s h ↔ ∀ P a, (EntailsAt s h P a ↔ Consequence P a) := by
  constructor
  · intro b P a
    refine ⟨?_,fun z => z s h m⟩
    intro z A r x d w e
    apply Classical.byContradiction
    intro f
    let Q := fun g => P g ∨ g=neg a
    have j : Supports r x Q := by
      refine ⟨w,fun g p => ?_⟩
      rcases p with l | rfl
      · exact e _ l
      · exact f
    obtain ⟨q,u⟩ := b Q ⟨A,r,x,d,j⟩
    exact u (neg a) (Or.inr rfl) (z q (fun _ p => u _ (Or.inl p)))
  · rintro b P ⟨A,r,x,d,w,e⟩
    apply Classical.byContradiction
    intro f
    let bot := conj (atom 0) (neg (atom 0))
    have j : EntailsAt s h P bot := fun v p => False.elim (f ⟨v,p⟩)
    have z := (b P bot).mp j r x d w e
    exact z.2 z.1

theorem semantic_test (m : Memory s) (h : H) :
    Supports s h Basis ↔ ∀ P a, (EntailsAt s h P a ↔ Consequence P a) :=
  (basis_iff m h).symm.trans (consequence_iff m h)


end Foundations.FoundationsCheck
