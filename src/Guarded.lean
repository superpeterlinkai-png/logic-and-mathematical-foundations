import Polynomial

/-! Two uniform translations for the positive atom-guarded fragment.
    Columns, free variables, and bound variables are typed.  No syntax
    constructor takes an annotation or a data element as an argument. -/
set_option autoImplicit false
namespace Foundations.Guarded
open Foundations.Polynomial Foundations.Polynomial.Rig
open Classical
noncomputable section

/-- A finite context, including the empty context. Duplicates in a supplied
    enumeration are harmless. -/
structure Scope where
  val : Type
  all : List val
  cover : ∀ x, x ∈ all

structure Domain extends Scope where
  point : val

structure Schema where
  symbols : Scope
  cols : symbols.val → Scope

variable {X Y Z W : Scope} {D : Domain} {S : Schema} {K I J : Type}
abbrev Row (D : Domain) (X : Scope) := X.val → D.val
abbrev Table (D : Domain) (X : Scope) (K : Type) := Row D X → K
abbrev DB (S : Schema) (D : Domain) (K : Type) :=
  (r : S.symbols.val) → Table D (S.cols r) K

/-- A projection keeps exactly these distinct columns, in this naming. -/
structure Emb (X Y : Scope) where
  use : X.val → Y.val
  inj : ∀ {x y}, use x = use y → x = y

def Emb.ident (X : Scope) : Emb X X := ⟨id, fun h => h⟩
def Emb.thenE (i : Emb X Y) (j : Emb Y Z) : Emb X Z :=
  ⟨fun x => j.use (i.use x), fun h => i.inj (j.inj h)⟩
def cut (i : Emb X Y) (t : Row D Y) : Row D X := fun x => t (i.use x)

-- All assignments, independently of the vocabulary and annotations.
def expand (xs : List I) (f : I → List J) : List J :=
  xs.foldr (fun x ys => f x ++ ys) []

theorem expand_mem (f : I → List J) (xs : List I) {x : I} {y : J}
    (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ expand xs f := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil x hx)
  | cons i xs ih =>
    change y ∈ f i ++ expand xs f
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_append_of_mem_left _ hy
    · exact List.mem_append_of_mem_right _ (ih h)

def assign (D : Domain) (X : Scope) : List X.val → List (Row D X)
  | [] => [fun _ => D.point]
  | i :: is => expand (assign D X is) (fun t =>
      D.all.map (fun d j => if j = i then d else t j))

theorem assign_agrees (t : Row D X) (xs : List X.val) :
    ∃ u ∈ assign D X xs, ∀ i ∈ xs, u i = t i := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self ..,fun i h => False.elim (List.not_mem_nil i h)⟩
  | cons i xs ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨fun j => if j = i then t i else u j, ?_, ?_⟩
    · exact expand_mem _ _ hu (List.mem_map.mpr ⟨t i, D.cover _, rfl⟩)
    · intro j h
      by_cases c : j=i
      · subst j; exact if_pos rfl
      · exact (if_neg c).trans (e j ((List.mem_cons.mp h).resolve_left c))

def distinct : List I → List I
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct (x : I) (xs : List I) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons i xs ih =>
    rw [distinct]
    by_cases c : i ∈ xs
    · rw [if_pos c,ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ c) id⟩
    · rw [if_neg c,List.mem_cons,List.mem_cons,ih]

def rows (D : Domain) (X : Scope) := distinct (assign D X X.all)

theorem assign_all (t : Row D X) : t ∈ assign D X X.all := by
  obtain ⟨u, hu, e⟩ := assign_agrees t X.all
  exact (show u = t from funext (fun i => e i (X.cover i))) ▸ hu

theorem rows_all (t : Row D X) : t ∈ rows D X := (mem_distinct _ _).mpr (assign_all t)

variable [Add K] [Mul K] [OfNat K 0] [OfNat K 1] [Rig K]
local instance : Std.Associative (α:=K) (· + ·) := ⟨asAdd⟩
local instance : Std.Commutative (α:=K) (· + ·) := ⟨plus⟩

theorem total_single (x : I) (f : I → K) (xs : List I) :
    total (fun i => if i=x then f i else 0) (distinct xs) =
      if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => exact (if_neg (List.not_mem_nil x)).symm
  | cons i xs ih =>
    rw [distinct]
    by_cases c : i ∈ xs
    · rw [if_pos c,ih]
      by_cases e : x=i
      · subst x; rw [if_pos c,if_pos (List.mem_cons_self ..)]
      · simp only [List.mem_cons,e,false_or]
    · rw [if_neg c,total,ih]
      by_cases e : i=x
      · subst i; rw [if_pos rfl,if_neg c,az,if_pos (List.mem_cons_self ..)]
      · rw [if_neg e,za]
        simp only [List.mem_cons, Ne.symm e, false_or]

theorem row_single (x : Row D X) (f : Table D X K) :
    total (fun u => if u=x then f u else 0) (rows D X) = f x :=
  (total_single x f _).trans (if_pos (assign_all x))

theorem total_add (f g : I → K) (xs : List I) :
    total (fun i => f i + g i) xs = total f xs + total g xs := by
  induction xs with
  | nil => exact (az 0).symm
  | cons x xs ih => simp only [total,ih]; ac_rfl

theorem total_swap (f : I → J → K) (xs : List I) (ys : List J) :
    total (fun i => total (f i) ys) xs =
    total (fun j => total (fun i => f i j) xs) ys := by
  induction xs with
  | nil =>
    exact (total_zero _ _ (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [total,ih,total_add]

theorem total_if (P : Prop) [Decidable P] (f : I → K) (xs : List I) :
    (if P then total f xs else 0) =
      total (fun i => if P then f i else 0) xs := by
  by_cases c : P
  · simp only [if_pos c]
  · rw [if_neg c]
    exact (total_zero _ _ (fun _ _ => if_neg c)).symm

/-- Sum all extensions of the output assignment, including zero rows. -/
def proj (i : Emb X Y) (f : Table D Y K) (x : Row D X) : K :=
  total (fun y => if cut i y=x then f y else 0) (rows D Y)

theorem proj_id (f : Table D X K) : proj (.ident X) f = f :=
  funext (fun x => row_single x f)

theorem proj_add (i : Emb X Y) (f g : Table D Y K) :
    proj i (fun y => f y + g y) = fun x => proj i f x + proj i g x := by
  funext x
  unfold proj
  rw [←total_add]
  apply congrArg (fun u => total u (rows D Y))
  funext y
  by_cases c : cut i y=x
  · simp only [if_pos c]
  · simp only [if_neg c,az]

theorem proj_pull (i : Emb X Y) (f : Table D Y K) (g : Table D X K) :
    proj i (fun y => f y * g (cut i y)) = fun x => proj i f x * g x := by
  funext x
  unfold proj
  rw [times, ←total_mul]
  apply congrArg (fun u => total u (rows D Y))
  funext y
  by_cases c : cut i y=x
  · subst x; rw [if_pos rfl,if_pos rfl,times]
  · rw [if_neg c,if_neg c,mz]

theorem proj_comp (i : Emb X Y) (j : Emb Y Z) (f : Table D Z K) :
    proj i (proj j f) = proj (i.thenE j) f := by
  funext x
  unfold proj
  simp only [total_if]
  rw [total_swap]
  apply congrArg (fun u => total u (rows D Z))
  funext z
  let g := fun y => if cut i y=x then f z else 0
  change _ = g (cut j z)
  rw [←row_single (cut j z) g]
  apply congrArg (fun u => total u (rows D Y))
  funext y
  by_cases e : cut j z = y
  · subst y; rw [if_pos rfl,if_pos rfl]
  · rw [if_neg e,if_neg (Ne.symm e)]
    exact ite_self _

/-- All variables of X occur in this atom. pick names a representative
    column for each variable, even when the atom repeats that variable. -/
structure Atom (S : Schema) (X : Scope) where
  rel : S.symbols.val
  arg : (S.cols rel).val → X.val
  pick : Emb X (S.cols rel)
  sectionEq : ∀ x, arg (pick.use x) = x

def Atom.base (r : S.symbols.val) : Atom S (S.cols r) :=
  ⟨r,id,.ident _,fun _ => rfl⟩

def Atom.eval (d : DB S D K) (a : Atom S X) : Table D X K :=
  fun x => d a.rel (fun j => x (a.arg j))

/-- The context of a test may include unused variables. In a guarded binder,
    Z is the shared scope, X the ambient scope, Y all guard variables.
    Variables of Y outside the image of Z are locally bound. -/
inductive Test (S : Schema) : Scope → Type 1 where
  | truth {X} : Test S X
  | eq {X : Scope} (i j : X.val) : Test S X
  | atom {X Y} : Emb Y X → Atom S Y → Test S X
  | conj {X} : Test S X → Test S X → Test S X
  | disj {X} : Test S X → Test S X → Test S X
  | guard {X Y Z} : Emb Z X → Emb Z Y → Atom S Y → Test S Y → Test S X

/-- A nonempty disjunction of branches, each guarded on the whole output. -/
inductive Query (S : Schema) : Scope → Type 1 where
  | branch {X Y} : Emb X Y → Atom S Y → Test S Y → Query S X
  | alt {X} : Query S X → Query S X → Query S X

inductive Alg (S : Schema) : Scope → Type 1 where
  | base (r : S.symbols.val) : Alg S (S.cols r)
  | union {X} : Alg S X → Alg S X → Alg S X
  | select {X : Scope} (i j : X.val) : Alg S X → Alg S X
  | project {X Y} : Emb X Y → Alg S Y → Alg S X
  | semi {X Y Z} : Emb Z X → Emb Z Y → Alg S X → Alg S Y → Alg S X

/-- The alternative operator can depend on the entire input, not just its
    matching fibre. -/
structure Operator (K : Type) where
  run : ∀ {D : Domain} {X Y Z : Scope}, Emb Z X → Emb Z Y →
    Table D X K → Table D Y K → Table D X K

def standard : Operator K where
  run i j f g x := f x * proj j g (cut i x)

def Test.eval (d : DB S D K) : {X : Scope} → Test S X → Table D X K
  | _, .truth => fun _ => 1
  | _, .eq i j => fun x => if x i = x j then 1 else 0
  | _, .atom e a => fun x => a.eval d (cut e x)
  | _, .conj p q => fun x => p.eval d x * q.eval d x
  | _, .disj p q => fun x => p.eval d x + q.eval d x
  | _, .guard i j a p => fun x =>
      proj j (fun y => a.eval d y * p.eval d y) (cut i x)

def Query.eval (d : DB S D K) : {X : Scope} → Query S X → Table D X K
  | _, .branch e a p => proj e (fun y => a.eval d y * p.eval d y)
  | _, .alt p q => fun x => p.eval d x + q.eval d x

def Alg.eval (op : Operator K) (d : DB S D K) : {X : Scope} → Alg S X → Table D X K
  | _, .base r => d r
  | _, .union l r => fun x => l.eval op d x + r.eval op d x
  | _, .select i j l => fun x => if x i = x j then l.eval op d x else 0
  | _, .project i l => proj i (l.eval op d)
  | _, .semi i j l r => op.run i j (l.eval op d) (r.eval op d)

-- Algebra to logic. Only the external references of a binder are renamed.
def Test.weaken : {X : Scope} → Test S X → Emb X Y → Test S Y
  | _, .truth, _ => .truth
  | _, .eq i j, e => .eq (e.use i) (e.use j)
  | _, .atom i a, e => .atom (i.thenE e) a
  | _, .conj p q, e => .conj (p.weaken e) (q.weaken e)
  | _, .disj p q, e => .disj (p.weaken e) (q.weaken e)
  | _, .guard i j a p, e => .guard (i.thenE e) j a p

theorem Test.weaken_eval (d : DB S D K) (p : Test S X) (e : Emb X Y) (y : Row D Y) :
    (p.weaken e).eval d y = p.eval d (cut e y) := by
  induction p with
  | truth | eq | atom | guard => rfl
  | conj p q hp hq => simp only [weaken,eval,hp,hq]
  | disj p q hp hq => simp only [weaken,eval,hp,hq]

def Query.restrict : {X : Scope} → Query S X → Test S X → Query S X
  | _, .branch e a p, q => .branch e a (.conj p (q.weaken e))
  | _, .alt p q, t => .alt (p.restrict t) (q.restrict t)

theorem Query.restrict_eval (d : DB S D K) (q : Query S X) (p : Test S X) :
    (q.restrict p).eval d = fun x => q.eval d x * p.eval d x := by
  induction q with
  | branch e a t =>
    simp only [restrict,eval,Test.eval,Test.weaken_eval,←asMul]
    exact proj_pull _ _ (p.eval d)
  | alt l r hl hr =>
    simp only [restrict,eval,hl,hr,rd]

def Query.project : {Y : Scope} → Query S Y → Emb X Y → Query S X
  | _, .branch j a p, i => .branch (i.thenE j) a p
  | _, .alt p q, i => .alt (p.project i) (q.project i)

theorem Query.project_eval (d : DB S D K) (q : Query S Y) (i : Emb X Y) :
    (q.project i).eval d = proj i (q.eval d) := by
  induction q with
  | branch j a p => simp only [project,eval,proj_comp]
  | alt l r hl hr => simp only [project,eval,hl,hr,proj_add]

def Query.asTest : {Y : Scope} → Query S Y → Emb Y X → Test S X
  | _, .branch j a p, i => .guard i j a p
  | _, .alt p q, i => .disj (p.asTest i) (q.asTest i)

theorem Query.asTest_eval (d : DB S D K) (q : Query S Y) (i : Emb Y X) (x : Row D X) :
    (q.asTest i).eval d x = q.eval d (cut i x) := by
  induction q with
  | branch => simp only [asTest,Test.eval,eval]
  | alt l r hl hr => simp only [asTest,Test.eval,eval,hl,hr]

def Alg.toQuery : {X : Scope} → Alg S X → Query S X
  | _, .base r => .branch (.ident _) (.base r) .truth
  | _, .union l r => .alt l.toQuery r.toQuery
  | _, .select i j l => l.toQuery.restrict (.eq i j)
  | _, .project i l => l.toQuery.project i
  | _, .semi i j l r => l.toQuery.restrict ((r.toQuery.project j).asTest i)

theorem Alg.toQuery_eval (d : DB S D K) (b : Alg S X) :
    b.toQuery.eval d = b.eval standard d := by
  induction b with
  | base r =>
    simp only [toQuery,Query.eval,Test.eval,mo,proj_id]
    rfl
  | union l r hl hr => simp only [toQuery,Query.eval,eval,hl,hr]
  | select i j l hl =>
    simp only [toQuery,Query.restrict_eval,Test.eval,hl,eval]
    funext x
    by_cases h : x i=x j
    · rw [if_pos h,if_pos h,mo]
    · rw [if_neg h,if_neg h,mz]
  | project i l hl => rw [toQuery,Query.project_eval,eval,hl]
  | semi i j l r hl hr =>
    simp only [toQuery,Query.restrict_eval,Query.asTest_eval,Query.project_eval,eval,hl,hr]
    rfl

-- Logic to algebra. Repetition is expanded into ordinary column selections.
def Alg.checkCols (l : Alg S X) (f : X.val → X.val) : List X.val → Alg S X
  | [] => l
  | i :: is => .select i (f i) (checkCols l f is)

theorem Alg.checkCols_eval (d : DB S D K) (op : Operator K) (l : Alg S X)
    (f : X.val → X.val) (cols : List X.val) (x : Row D X) :
    (l.checkCols f cols).eval op d x =
      if ∀ i ∈ cols, x i = x (f i) then l.eval op d x else 0 := by
  induction cols with
  | nil =>
    rw [checkCols,if_pos (show ∀ i ∈ ([] : List X.val), x i=x (f i) from
      fun i h => False.elim (List.not_mem_nil i h))]
  | cons i cols ih =>
    simp only [checkCols,eval,ih,List.mem_cons]
    by_cases e : x i=x (f i)
    · rw [if_pos e]
      have iff : (∀ j, j=i ∨ j ∈ cols → x j = x (f j)) ↔
          ∀ j ∈ cols, x j = x (f j) := by
        constructor
        · exact fun h j hj => h j (.inr hj)
        · intro h j hj
          rcases hj with rfl | hj
          · exact e
          · exact h j hj
      simp only [iff]
    · rw [if_neg e,if_neg (fun h => e (h i (.inl rfl)))]

def Atom.toAlg (a : Atom S X) : Alg S X :=
  .project a.pick ((Alg.base a.rel).checkCols
    (fun i => a.pick.use (a.arg i)) (S.cols a.rel).all)

theorem Atom.unique_extension (a : Atom S X) (x : Row D X) (y : Row D (S.cols a.rel)) :
    (cut a.pick y = x ∧
      ∀ j ∈ (S.cols a.rel).all, y j = y (a.pick.use (a.arg j))) ↔
      y = (fun i => x (a.arg i)) := by
  constructor
  · rintro ⟨rfl,h⟩
    exact funext (fun j => h j ((S.cols a.rel).cover j))
  · rintro rfl
    exact ⟨funext (fun i => congrArg x (a.sectionEq i)),
      fun i _ => congrArg x (a.sectionEq (a.arg i)).symm⟩

theorem Atom.toAlg_eval (d : DB S D K) (op : Operator K) (a : Atom S X) :
    a.toAlg.eval op d = a.eval d := by
  funext x
  simp only [toAlg,Alg.eval,proj,Alg.checkCols_eval,eval]
  rw [←row_single (fun i => x (a.arg i)) (d a.rel)]
  apply congrArg (fun u => total u (rows D (S.cols a.rel)))
  funext y
  by_cases e : y = (fun i => x (a.arg i))
  · obtain ⟨h,g⟩ := (a.unique_extension x y).mpr e
    rw [if_pos e,if_pos h,if_pos g]
  · rw [if_neg e]
    by_cases h : cut a.pick y=x
    · rw [if_pos h,if_neg (fun g => e ((a.unique_extension x y).mp ⟨h,g⟩))]
    · rw [if_neg h]

/-- Interpret a test on an already available table. Conjunction threads the
    first result into the second test, so H is used as a factor only once. -/
def Test.onTable : {X : Scope} → Test S X → Alg S X → Alg S X
  | _, .truth, h => h
  | _, .eq i j, h => .select i j h
  | _, .atom e a, h => .semi e (.ident _) h a.toAlg
  | _, .conj p q, h => q.onTable (p.onTable h)
  | _, .disj p q, h => .union (p.onTable h) (q.onTable h)
  | _, .guard i j a p, h => .semi i j h (p.onTable a.toAlg)

theorem Test.onTable_eval (d : DB S D K) (p : Test S X) (h : Alg S X) :
    (p.onTable h).eval standard d = fun x => h.eval standard d x * p.eval d x := by
  induction p with
  | truth => simp only [onTable,eval,mo]
  | eq i j =>
    simp only [onTable,Alg.eval,eval]
    funext x
    by_cases e : x i=x j
    · rw [if_pos e,if_pos e,mo]
    · rw [if_neg e,if_neg e,mz]
  | atom i a =>
    rw [onTable,Alg.eval,Atom.toAlg_eval,eval]
    change (fun x => h.eval standard d x * proj (.ident _) (a.eval d) (cut i x)) = _
    rw [proj_id]
  | conj p q hp hq => simp only [onTable,eval,hq,hp,asMul]
  | disj p q hp hq => simp only [onTable,Alg.eval,eval,hp,hq,dist]
  | guard i j a p hp =>
    rw [onTable,Alg.eval,eval,hp,Atom.toAlg_eval]
    rfl

def Query.toAlg : {X : Scope} → Query S X → Alg S X
  | _, .branch e a p => .project e (p.onTable a.toAlg)
  | _, .alt p q => .union p.toAlg q.toAlg

theorem Query.toAlg_eval (d : DB S D K) (q : Query S X) :
    q.toAlg.eval standard d = q.eval d := by
  induction q with
  | branch => rw [toAlg,Alg.eval,Test.onTable_eval,Atom.toAlg_eval,eval]
  | alt p q hp hq => simp only [toAlg,Alg.eval,eval,hp,hq]

theorem Alg.round_trip (d : DB S D K) (b : Alg S X) :
    b.toQuery.toAlg.eval standard d = b.eval standard d := by
  rw [Query.toAlg_eval,toQuery_eval]

theorem Query.round_trip (d : DB S D K) (q : Query S X) :
    q.toAlg.toQuery.eval d = q.eval d := by
  rw [Alg.toQuery_eval,toAlg_eval]

/-- Finite polynomials with one possible indeterminate per input cell.
    Constants can be arbitrary elements of K. The represented function is
    defined on every database at once, including all its zero coordinates. -/
inductive MPoly (S : Schema) (D : Domain) : (DB S D K → K) → Prop where
  | coeff (c : K) : MPoly S D (fun _ => c)
  | cell (r : S.symbols.val) (t : Row D (S.cols r)) : MPoly S D (fun d => d r t)
  | add {p q} : MPoly S D p → MPoly S D q → MPoly S D (fun d => p d + q d)
  | mul {p q} : MPoly S D p → MPoly S D q → MPoly S D (fun d => p d * q d)

theorem MPoly.specialize {p : DB S D K → K} (hp : MPoly S D p)
    (d : K → K → DB S D K) (h : ∀ r t, Poly (fun a b => d a b r t)) :
    Poly (fun a b => p (d a b)) := by
  induction hp with
  | coeff c => exact .coeff c
  | cell r t => exact h r t
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

theorem MPoly.mono {p : DB S D K → K} (hp : MPoly S D p)
    {d d' : DB S D K} (h : ∀ r t, Below (d r t) (d' r t)) :
    Below (p d) (p d') := by
  induction hp with
  | coeff c => exact ⟨0,az _⟩
  | cell r t => exact h r t
  | @add f g _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    refine ⟨x+y,?_⟩
    change f d+g d+(x+y)=f d'+g d'
    rw [←hx,←hy]; ac_rfl
  | @mul f g _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    refine ⟨f d*y+x*g d',?_⟩
    change f d*g d+(f d*y+x*g d')=f d'*g d'
    rw [←asAdd,←dist,hy,←rd,hx]

theorem MPoly.sum (f : DB S D K → I → K) (h : ∀ i, MPoly S D (fun d => f d i))
    (xs : List I) : MPoly S D (fun d => total (f d) xs) := by
  induction xs with
  | nil => exact .coeff 0
  | cons i xs ih => exact .add (h i) ih

theorem MPoly.project (i : Emb X Y) (f : DB S D K → Table D Y K)
    (h : ∀ y, MPoly S D (fun d => f d y)) (x : Row D X) :
    MPoly S D (fun d => proj i (f d) x) := by
  apply MPoly.sum
  intro y
  by_cases e : cut i y=x
  · simp only [if_pos e]; exact h y
  · simp only [if_neg e]; exact .coeff 0

theorem Atom.polynomial (a : Atom S X) (x : Row D X) :
    MPoly S D (fun d : DB S D K => a.eval d x) :=
  .cell a.rel (fun j => x (a.arg j))

theorem Test.polynomial (p : Test S X) (x : Row D X) :
    MPoly S D (fun d : DB S D K => p.eval d x) := by
  induction p with
  | truth => exact .coeff 1
  | eq i j => exact .coeff (if x i=x j then 1 else 0)
  | atom i a => exact a.polynomial (cut i x)
  | conj _ _ hp hq => exact .mul (hp x) (hq x)
  | disj _ _ hp hq => exact .add (hp x) (hq x)
  | guard i j a p hp =>
    simp only [eval]
    exact MPoly.project j _ (fun y => .mul (a.polynomial y) (hp y)) (cut i x)

theorem Query.polynomial (q : Query S X) (x : Row D X) :
    MPoly S D (fun d : DB S D K => q.eval d x) := by
  induction q with
  | branch e a p =>
    simp only [eval]
    exact MPoly.project e _ (fun y => .mul (a.polynomial y) (p.polynomial y)) x
  | alt _ _ hp hq =>
    simp only [eval]
    exact .add hp hq

theorem Alg.polynomial (b : Alg S X) (x : Row D X) :
    MPoly S D (fun d : DB S D K => b.eval standard d x) := by
  simp only [←b.toQuery_eval (K:=K)]
  exact b.toQuery.polynomial x

-- A vocabulary with exactly two independent relation symbols.
def two : Scope where
  val := Bool
  all := [true,false]
  cover := by
    intro x; cases x
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..

def one : Scope := ⟨Unit,[()],fun _ => List.mem_cons_self ..⟩
def pointDomain : Domain := ⟨one,()⟩
def pt (X : Scope) : Row pointDomain X := fun _ => ()

def pair (X Y : Scope) : Schema where
  symbols := two
  cols := fun b => match (b : Bool) with | true => X | false => Y

def inputs (l : Table D X K) (r : Table D Y K) : DB (pair X Y) D K :=
  fun b => match (b : Bool) with
    | true => l
    | false => r

def basic (i : Emb Z X) (j : Emb Z Y) : Alg (pair X Y) X :=
  .semi i j (Alg.base (S:=pair X Y) true) (Alg.base (S:=pair X Y) false)

def PolynomialOp (op : Operator K) : Prop :=
  ∀ {D : Domain} {X Y Z : Scope} (i : Emb Z X) (j : Emb Z Y) (x : Row D X),
    MPoly (pair X Y) D (fun d => op.run i j (d true) (d false) x)

def QueryDefinable (op : Operator K) : Prop :=
  ∀ {S : Schema} {X : Scope} (b : Alg S X), ∃ q : Query S X,
    ∀ {D : Domain} (d : DB S D K), q.eval d = b.eval op d

def Equiexpressive (op : Operator K) : Prop :=
  QueryDefinable op ∧ ∀ {S : Schema} {X : Scope} (q : Query S X), ∃ b : Alg S X,
    ∀ {D : Domain} (d : DB S D K), b.eval op d = q.eval d

theorem standard_equiexpressive : Equiexpressive (standard (K:=K)) :=
  ⟨fun b => ⟨b.toQuery, fun d => b.toQuery_eval d⟩,
   fun q => ⟨q.toAlg, fun d => q.toAlg_eval d⟩⟩

variable {op : Operator K}

theorem QueryDefinable.polynomial (h : QueryDefinable op) : PolynomialOp op := by
  intro D X Y Z i j x
  obtain ⟨q,hq⟩ := h (basic i j)
  have hp := q.polynomial (K:=K) x
  simp only [hq,basic,Alg.eval] at hp
  exact hp

theorem PolynomialOp.mono (h : PolynomialOp op) (i : Emb Z X) (j : Emb Z Y)
    {l l' : Table D X K} {r r' : Table D Y K}
    (hl : ∀ x, Below (l x) (l' x)) (hr : ∀ y, Below (r y) (r' y)) (x : Row D X) :
    Below (op.run i j l r x) (op.run i j l' r' x) := by
  apply (h i j x).mono (d:=inputs l r) (d':=inputs l' r')
  intro b t
  cases b
  · exact hr t
  · exact hl t

/-- A tuple on the union of the attribute sets is a compatible pair. A
    consistency witness is a joint annotation supported on such pairs,
    with the two input tables as its marginals. -/
def Consistent (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) : Prop :=
  ∃ w : Row D X → Row D Y → K,
    (∀ x y, cut i x ≠ cut j y → w x y=0) ∧
    (∀ x, total (w x) (rows D Y) = l x) ∧
    (∀ y, total (fun x => w x y) (rows D X) = r y)

theorem Consistent.inner {i : Emb Z X} {j : Emb Z Y}
    {l : Table D X K} {r : Table D Y K} (h : Consistent i j l r) :
    proj i l = proj j r := by
  obtain ⟨w,hw,hl,hr⟩ := h
  funext z
  unfold proj
  simp only [←hl,←hr,total_if]
  rw [total_swap]
  apply congrArg (fun u => total u (rows D Y))
  funext y
  apply congrArg (fun u => total u (rows D X))
  funext x
  by_cases e : cut i x=cut j y
  · rw [e]
  · rw [hw x y e,ite_self,ite_self]

/-- The preorder in these clauses is the additive canonical preorder,
    before imposing any cancellation or idempotence assumption. -/
structure Laws (op : Operator K) : Prop where
  p1 : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K),
    Consistent i j l r → op.run i j l r = l
  p2 : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) x,
    Below (op.run i j l r x) (l x)
  p3 : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) z,
    Below (proj i (op.run i j l r) z) (proj j r z)
  p4 : ∀ {D X Y Z} (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K),
    (∀ z, Below (proj j r z) (proj i l z)) → proj i (op.run i j l r) = proj j r

def LatticeRig (K : Type) [Add K] [Mul K] [OfNat K 1] : Prop :=
  (∀ x : K, x+1=1) ∧ (∀ x : K, x*x=x)

def Positive (K : Type) [Add K] [OfNat K 0] : Prop := ∀ x y : K, x+y=0 → x=0

-- A single test shape suffices. The right atom cannot carry two free
-- output variables, even if both are assigned the same data element.
def first : Emb one two := ⟨fun _ => true, fun _ => rfl⟩

theorem no_two_into_one (e : Emb two one) : False := by
  have ne : (true : Bool) ≠ false := by decide
  exact ne (e.inj (x:=true) (y:=false) rfl)

def scalar (op : Operator K) (a b : K) :=
  op.run first (.ident one) (fun _ => a) (fun _ => b) (pt two)

theorem proj_pt (i : Emb X Y) (f : Table pointDomain Y K) (z : Row pointDomain X) :
    proj i f z = f (pt Y) := by
  change total _ _ = _
  rw [←row_single (pt Y) f]
  apply congrArg (fun u => total u (rows pointDomain Y))
  funext y
  rw [if_pos (show cut i y=z from funext (fun _ => rfl)),
      if_pos (show y=pt Y from funext (fun _ => rfl))]

theorem PolynomialOp.scalar_poly (h : PolynomialOp op) : Poly (scalar op) := by
  apply (h first (.ident one) (pt two)).specialize
    (fun a b => inputs (X:=two) (Y:=one) (fun _ => a) (fun _ => b))
  intro r t
  cases r
  · exact .right
  · exact .left

theorem Laws.scalar_below (h : Laws op) (a b : K) : Below (scalar op a b) a :=
  h.p2 first (.ident one) (fun _ => a) (fun _ => b) (pt two)

theorem Laws.scalar_fixed (h : Laws op) (a b : K) (hab : Below b a) :
    scalar op a b=b := by
  have e := h.p4 (D:=pointDomain) first (.ident one) (fun _ => a) (fun _ => b)
    (by intro z; rw [proj_pt,proj_pt]; exact hab)
  have v := congrFun e (pt one)
  rw [proj_pt,proj_pt] at v
  exact v

theorem Query.zero_left (q : Query (pair two one) two)
    (l : Table D two K) (r : Table D one K) (z : ∀ x, l x=0) (x : Row D two) :
    q.eval (inputs l r) x = 0 := by
  induction q with
  | alt q t hq ht => simp only [eval,hq,ht,az]
  | branch e a p =>
    rw [eval]
    apply total_zero
    intro y _
    by_cases c : cut e y=x
    · rw [if_pos c]
      have ha : a.eval (inputs l r) y = 0 := by
        rcases a with ⟨b,f,k,_⟩
        cases b
        · exact False.elim (no_two_into_one (e.thenE k))
        · exact z _
      simp only [ha,zm]
    · exact if_neg c

theorem QueryDefinable.scalar_zero (h : QueryDefinable op) (b : K) :
    scalar op 0 b=0 := by
  obtain ⟨q,hq⟩ := h (basic first (.ident one))
  have e := q.zero_left (fun _ => 0) (fun _ => b) (fun _ => rfl) (pt two)
  rw [hq] at e
  exact e

theorem QueryDefinable.lattice (h : QueryDefinable op) (law : Laws op) : LatticeRig K :=
  rigidity (PolynomialOp.scalar_poly h.polynomial) ⟨h.scalar_zero,law.scalar_fixed⟩

theorem PolynomialOp.lattice (h : PolynomialOp op) (law : Laws op) (pos : Positive K) :
    LatticeRig K := by
  refine rigidity h.scalar_poly ⟨?_,law.scalar_fixed⟩
  intro b
  obtain ⟨v,hv⟩ := law.scalar_below 0 b
  exact pos _ _ hv

-- Link projections of typed tuples to the row-uniqueness theorem.
def filtered (p : I → Prop) (xs : List I) := xs.filter (fun i => decide (p i))

theorem mem_filtered (p : I → Prop) (xs : List I) (i : I) :
    i ∈ filtered p xs ↔ i ∈ xs ∧ p i := by
  rw [filtered,List.mem_filter]
  exact ⟨fun h => ⟨h.1,of_decide_eq_true h.2⟩,fun h => ⟨h.1,decide_eq_true h.2⟩⟩

theorem total_filtered (p : I → Prop) (xs : List I) (f : I → K) :
    total f (filtered p xs) = total (fun i => if p i then f i else 0) xs := by
  unfold filtered
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases c : p i
    · rw [List.filter_cons_of_pos (p:=fun u => decide (p u)) (a:=i) _ (decide_eq_true c),total,ih,total,if_pos c]
    · rw [List.filter_cons_of_neg (p:=fun u => decide (p u)) (a:=i) _ (fun h => c (of_decide_eq_true h)),ih,total,if_neg c,za]

def fibre (i : Emb Z X) (z : Row D Z) :=
  filtered (fun x => cut i x=z) (rows D X)

def others (i : Emb Z X) (x : Row D X) :=
  filtered (fun u => cut i u=cut i x ∧ u≠x) (rows D X)

theorem mem_fibre (i : Emb Z X) (z : Row D Z) (x : Row D X) :
    x ∈ fibre i z ↔ cut i x=z := by
  rw [fibre,mem_filtered]
  exact ⟨And.right,fun h => ⟨rows_all x,h⟩⟩

theorem others_fresh (i : Emb Z X) (x : Row D X) : x ∉ others i x := by
  rw [others,mem_filtered]
  exact fun h => h.2.2 rfl

theorem proj_fibre (i : Emb Z X) (f : Table D X K) (z : Row D Z) :
    proj i f z = total f (fibre i z) := (total_filtered _ _ _).symm

theorem proj_head (i : Emb Z X) (f : Table D X K) (x : Row D X) :
    proj i f (cut i x) = total f (x :: others i x) := by
  rw [total,others,total_filtered,←row_single x f,←total_add]
  apply congrArg (fun u => total u (rows D X))
  funext y
  by_cases e : y=x
  · subst y
    rw [if_pos rfl,if_pos rfl,if_neg (fun h => h.2 rfl),az]
  · rw [if_neg e,za]
    simp only [e,ne_eq,not_false_eq_true,and_true]

theorem row_below (i : Emb Z X) (f : Table D X K) (x : Row D X) :
    Below (f x) (proj i f (cut i x)) := by
  rw [proj_head,total]
  exact ⟨_,rfl⟩

theorem proj_supported (i : Emb Z X) (f : Table D X K) (x : Row D X)
    (h : ∀ y, y≠x → f y=0) : proj i f (cut i x) = f x := by
  rw [proj_head,total,total_zero f (others i x),az]
  intro y hy
  exact h y (fun e => others_fresh i x (e ▸ hy))

theorem proj_off (i : Emb Z X) (f : Table D X K) (z t : Row D Z)
    (h : ∀ y, y ∉ fibre i z → f y=0) (e : t≠z) : proj i f t = 0 := by
  rw [proj_fibre]
  apply total_zero
  intro y hy
  exact h y (fun h' => e (((mem_fibre i t y).mp hy).symm.trans ((mem_fibre i z y).mp h')))

theorem LatticeRig.sub (lat : LatticeRig K) {x y : K} : Below x y ↔ Sub x y := by
  constructor
  · rintro ⟨c,rfl⟩
    have s := productLeft lat.1 x x
    rw [lat.2] at s
    unfold Foundations.Polynomial.Sub at *
    rw [←asAdd,s]
  · exact fun h => ⟨y,h⟩

theorem LatticeRig.mul_of_below (lat : LatticeRig K) {x y : K} (h : Below x y) :
    x*y=x := by
  rw [times]
  exact (converse lat.1 lat.2).2.2 y x h

theorem LatticeRig.positive (lat : LatticeRig K) : Positive K := by
  intro x y h
  have s : Sub x 0 := lat.sub.mp ⟨y,h⟩
  unfold Foundations.Polynomial.Sub at s
  rwa [az] at s

theorem PolynomialOp.unique (h : PolynomialOp op) (law : Laws op) (lat : LatticeRig K)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) (x : Row D X) :
    op.run i j l r x = standard.run i j l r x := by
  change _ = l x * proj j r (cut i x)
  rw [proj_fibre]
  apply unique_row lat.1 lat.2 (op.run i j) x (others i x) _ (others_fresh i x)
  · intro f g f' g' hf hg
    exact lat.sub.mp (h.mono i j (fun u => lat.sub.mpr (hf u))
      (fun v => lat.sub.mpr (hg v)) x)
  · exact fun f g y => lat.sub.mp (law.p2 i j f g y)
  · intro f g
    rw [←proj_head,←proj_fibre]
    exact lat.sub.mp (law.p3 i j f g _)
  · intro f g hf hg hx
    rw [←proj_head,←proj_fibre]
    apply congrFun
    apply law.p4
    intro t
    by_cases e : t=cut i x
    · rw [e,proj_supported i f x hf,proj_fibre]
      exact lat.sub.mpr hx
    · rw [proj_off j g _ t hg e]
      exact ⟨_,za _⟩

theorem PolynomialOp.standard_eq (h : PolynomialOp op) (law : Laws op) (lat : LatticeRig K) :
    op = standard := by
  have e : @Operator.run K op = @Operator.run K standard := by
    funext D X Y Z i j l r x
    exact h.unique law lat i j l r x
  cases op
  exact congrArg Operator.mk e

theorem standard_proj (i : Emb Z X) (j : Emb Z Y)
    (l : Table D X K) (r : Table D Y K) :
    proj i (standard.run i j l r) = fun z => proj i l z * proj j r z :=
  proj_pull i l (proj j r)

theorem LatticeRig.retain (lat : LatticeRig K)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K)
    (h : proj i l = proj j r) : standard.run i j l r = l := by
  funext x
  change l x * proj j r (cut i x) = l x
  rw [←h]
  exact lat.mul_of_below (row_below i l x)

theorem LatticeRig.laws (lat : LatticeRig K) : Laws (standard (K:=K)) where
  p1 i j l r c := lat.retain i j l r c.inner
  p2 i j l r x := lat.sub.mpr (productLeft lat.1 _ _)
  p3 i j l r z := by
    rw [standard_proj]
    simp only [times (proj i l z)]
    exact lat.sub.mpr (productLeft lat.1 _ _)
  p4 i j l r h := by
    rw [standard_proj]
    exact funext (fun z => (converse lat.1 lat.2).2.2 _ _ (h z))

/-- In the lattice case equality of marginals on the common columns
    suffices. The witness multiplies compatible rows. -/
theorem LatticeRig.consistent_iff (lat : LatticeRig K)
    (i : Emb Z X) (j : Emb Z Y) (l : Table D X K) (r : Table D Y K) :
    Consistent i j l r ↔ proj i l = proj j r := by
  refine ⟨Consistent.inner,fun h => ?_⟩
  let w := fun x y => if cut i x=cut j y then l x * r y else 0
  refine ⟨w,fun _ _ ne => if_neg ne,?_,?_⟩
  · intro x
    rw [←congrFun (lat.retain i j l r h) x]
    change _ = l x * total (fun y => if cut j y=cut i x then r y else 0) (rows D Y)
    rw [←total_mul]
    apply congrArg (fun u => total u (rows D Y))
    funext y
    dsimp only [w]
    by_cases e : cut i x=cut j y
    · rw [if_pos e,if_pos e.symm]
    · rw [if_neg e,if_neg (Ne.symm e),mz]
  · intro y
    rw [←congrFun (lat.retain j i r l h.symm) y]
    change _ = r y * total (fun x => if cut i x=cut j y then l x else 0) (rows D X)
    rw [←total_mul]
    apply congrArg (fun u => total u (rows D X))
    funext x
    dsimp only [w]
    by_cases e : cut i x=cut j y
    · rw [if_pos e,if_pos e,times]
    · rw [if_neg e,if_neg e,mz]

theorem definable_iff :
    Laws op ∧ QueryDefinable op ↔ LatticeRig K ∧ op = standard := by
  constructor
  · rintro ⟨law,h⟩
    have lat := QueryDefinable.lattice h law
    exact ⟨lat, PolynomialOp.standard_eq h.polynomial law lat⟩
  · rintro ⟨lat,rfl⟩
    exact ⟨lat.laws,standard_equiexpressive.1⟩

theorem equiexpressive_iff :
    Laws op ∧ Equiexpressive op ↔ LatticeRig K ∧ op = standard := by
  constructor
  · exact fun h => definable_iff.mp ⟨h.1,h.2.1⟩
  · rintro ⟨lat,rfl⟩
    exact ⟨lat.laws,standard_equiexpressive⟩

theorem polynomial_iff (pos : Positive K) :
    Laws op ∧ PolynomialOp op ↔ LatticeRig K ∧ op = standard := by
  constructor
  · rintro ⟨law,h⟩
    have lat := h.lattice law pos
    exact ⟨lat,h.standard_eq law lat⟩
  · rintro ⟨lat,rfl⟩
    exact ⟨lat.laws,QueryDefinable.polynomial standard_equiexpressive.1⟩

theorem polynomial_iff_equiexpressive (pos : Positive K) (law : Laws op) :
    PolynomialOp op ↔ Equiexpressive op := by
  exact ⟨fun h => (equiexpressive_iff.mpr ((polynomial_iff pos).mp ⟨law,h⟩)).2,
         fun h => QueryDefinable.polynomial h.1⟩

theorem exists_equiexpressive_iff :
    (∃ op : Operator K, Laws op ∧ Equiexpressive op) ↔ LatticeRig K := by
  exact ⟨fun ⟨_,h⟩ => (equiexpressive_iff.mp h).1,
         fun lat => ⟨standard,lat.laws,standard_equiexpressive⟩⟩

-- Represent every ordinary atomic variable list, including empty lists,
-- repetitions, and atoms mentioning only part of their ambient scope.
def Scope.image (X Y : Scope) (f : X.val → Y.val) : Scope where
  val := { y : Y.val // ∃ x, f x=y }
  all := X.all.map (fun x => ⟨f x,x,rfl⟩)
  cover := by
    rintro ⟨y,x,rfl⟩
    exact List.mem_map.mpr ⟨x,X.cover x,rfl⟩

def imageInc (f : X.val → Y.val) : Emb (X.image Y f) Y :=
  ⟨fun y => y.val,fun h => Subtype.eq h⟩

def imagePick (f : X.val → Y.val) : Emb (X.image Y f) X where
  use := fun y => choose y.property
  inj := by
    intro u v e
    exact Subtype.eq ((choose_spec u.property).symm.trans
      ((congrArg f e).trans (choose_spec v.property)))

def Test.ofAtom (r : S.symbols.val) (f : (S.cols r).val → X.val) : Test S X :=
  .atom (imageInc f)
    ⟨r,fun t => ⟨f t,t,rfl⟩,imagePick f,fun y => Subtype.eq (choose_spec y.property)⟩

theorem Test.ofAtom_eval (d : DB S D K) (r : S.symbols.val)
    (f : (S.cols r).val → X.val) (x : Row D X) :
    (Test.ofAtom (S:=S) r f).eval d x = d r (fun t => x (f t)) := rfl

/-- A nonzero answer comes from a nonzero base tuple carrying every output
    coordinate. This direction needs no assumption on zero divisors. -/
theorem Query.supported (q : Query S X) (d : DB S D K) (x : Row D X)
    (h : q.eval d x ≠ 0) :
    ∃ (r : S.symbols.val) (k : Emb X (S.cols r)) (y : Row D (S.cols r)),
      cut k y=x ∧ d r y ≠ 0 := by
  induction q with
  | alt p q hp hq =>
    by_cases e : p.eval d x=0
    · apply hq
      intro f
      exact h (by simp only [eval,e,f,az])
    · exact hp e
  | branch e a p =>
    apply Classical.byContradiction
    intro bad
    apply h
    rw [eval]
    apply total_zero
    intro y _
    by_cases c : cut e y=x
    · have hv : a.eval d y=0 := by
        apply Classical.byContradiction
        intro ne
        refine bad ⟨a.rel,e.thenE a.pick,fun t => y (a.arg t),?_,ne⟩
        exact (show _ = cut e y from funext (fun t =>
          congrArg y (a.sectionEq (e.use t)))).trans c
      simp only [if_pos c,hv,zm]
    · exact if_neg c


/-- An explicit order-theoretic check of the two equational assumptions.
    The canonical preorder serves as the order of the lattice. -/
structure BoundedDistributive (K : Type) [Add K] [Mul K] [OfNat K 0] [OfNat K 1] : Prop where
  refl : ∀ x : K, Below x x
  trans : ∀ {x y z : K}, Below x y → Below y z → Below x z
  anti : ∀ {x y : K}, Below x y → Below y x → x=y
  bot : ∀ x : K, Below 0 x
  top : ∀ x : K, Below x 1
  leftJoin : ∀ x y : K, Below x (x+y)
  rightJoin : ∀ x y : K, Below y (x+y)
  least : ∀ {x y z : K}, Below x z → Below y z → Below (x+y) z
  meetLeft : ∀ x y : K, Below (x*y) x
  meetRight : ∀ x y : K, Below (x*y) y
  greatest : ∀ {x y z : K}, Below z x → Below z y → Below z (x*y)
  distrib : ∀ x y z : K, x*(y+z)=x*y+x*z
  dual : ∀ x y z : K, x+y*z=(x+y)*(x+z)

theorem LatticeRig.bounded (lat : LatticeRig K) : BoundedDistributive K where
  refl x := ⟨0,az _⟩
  trans h k := lat.sub.mpr (subTrans (lat.sub.mp h) (lat.sub.mp k))
  anti h k := subAnti (lat.sub.mp h) (lat.sub.mp k)
  bot x := ⟨x,za x⟩
  top x := ⟨1,lat.1 x⟩
  leftJoin x y := ⟨y,rfl⟩
  rightJoin x y := ⟨x,plus _ _⟩
  least := by
    intro x y z h g
    apply lat.sub.mpr
    change x+y+z=z
    rw [asAdd,show y+z=z from lat.sub.mp g]
    exact lat.sub.mp h
  meetLeft x y := lat.sub.mpr (productLeft lat.1 _ _)
  meetRight x y := by rw [times]; exact lat.sub.mpr (productLeft lat.1 _ _)
  greatest h k := lat.sub.mpr (greatest lat.2 (lat.sub.mp h) (lat.sub.mp k))
  distrib := dist
  dual x y z := by
    have e : x*z+x=x := productLeft lat.1 x z
    have f : x*y+x=x := productLeft lat.1 x y
    rw [rd,dist,dist,lat.2,times y x]
    calc
      _ = (x*y+(x*z+x))+y*z := by rw [e,f]
      _ = _ := by ac_rfl

theorem lattice_iff_bounded : LatticeRig K ↔ BoundedDistributive K := by
  refine ⟨LatticeRig.bounded,fun h => ⟨?_,?_⟩⟩
  · exact fun x => h.anti (h.top _) (h.rightJoin x 1)
  · exact fun x => h.anti (h.meetLeft _ _) (h.greatest (h.refl _) (h.refl _))

theorem standard_laws_iff :
    Laws (standard (K:=K)) ↔ BoundedDistributive K := by
  rw [←lattice_iff_bounded]
  exact ⟨fun h => (equiexpressive_iff.mp ⟨h,standard_equiexpressive⟩).1,
    fun lat => lat.laws⟩

end
end Foundations.Guarded
