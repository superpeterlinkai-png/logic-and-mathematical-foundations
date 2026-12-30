import Encoding
import Strategy
import Determinacy
set_option autoImplicit false

namespace Foundations.Flatten
open Recall Recall.BForm Encoding Blocks
variable {H I : Type} {r : Slice H} {v w : Val H} {t : Nat} {h : H}

deriving instance DecidableEq for BForm

/-- Preorder, retaining repetitions. Equal subformulas receive the same name. -/
def subs : BForm → List BForm
  | .atom p => [.atom p]
  | .neg a => .neg a :: subs a
  | .next a => .next a :: subs a
  | .box a => .box a :: subs a
  | .conj a b => .conj a b :: (subs a ++ subs b)
  | .untilF a b => .untilF a b :: (subs a ++ subs b)

theorem root (a : BForm) : a ∈ subs a := by cases a <;> exact .head _

theorem count (a : BForm) : (subs a).length = nodes a := by
  induction a <;> simp [subs,nodes, *]

theorem below {a f : BForm} (ha : a ∈ subs f) : ∀ b ∈ subs a, b ∈ subs f := by
  have split {xs ys : List BForm} (e : a ∈ xs ++ ys) : a ∈ xs ∨ a ∈ ys := by
    induction xs with
    | nil => exact .inr e
    | cons x xs ih =>
      cases e with
      | head => exact .inl (.head _)
      | tail _ p => exact (ih p).elim (fun u => .inl (.tail _ u)) Or.inr
  induction f with
  | atom p =>
    cases ha with
    | head => exact fun _ m => m
    | tail _ e => cases e
  | neg x ih | next x ih | box x ih =>
    cases ha with
    | head => exact fun _ m => m
    | tail _ m => exact fun b hb => .tail _ (ih m b hb)
  | conj x y l u | untilF x y l u =>
    cases ha with
    | head => exact fun _ m => m
    | tail _ m =>
      cases split m with
      | inl e => exact fun b hb => .tail _ (List.mem_append_of_mem_left _ (l e b hb))
      | inr e => exact fun b hb => .tail _ (List.mem_append_of_mem_right _ (u e b hb))

def number (a : BForm) : List BForm → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else number a xs + 1

def entry : List BForm → Nat → BForm
  | [], _ => atom 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => entry xs i

theorem recover {a : BForm} {xs : List BForm} (m : a ∈ xs) :
    entry xs (number a xs) = a ∧ number a xs < xs.length := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [number,List.length_cons]
    by_cases e : a=x
    · subst x
      rw [if_pos rfl]
      exact ⟨rfl,Nat.succ_pos _⟩
    · rw [if_neg e,entry]
      obtain ⟨p,q⟩ := ih ((List.mem_cons.mp m).resolve_left e)
      exact ⟨p,Nat.succ_lt_succ q⟩

def label (f a : BForm) := number a (subs f)
def tag (f a : BForm) := atom (label f a)

theorem label_lt {a f : BForm} (m : a ∈ subs f) : label f a < nodes f := by
  rw [← count]
  exact (recover m).2

/-- A single connective, with its operands replaced by names. -/
def rhs (f : BForm) : BForm → BForm
  | .atom p => tag f (.atom p)
  | .neg a => neg (tag f a)
  | .next a => next (tag f a)
  | .box a => box (tag f a)
  | .conj a b => conj (tag f a) (tag f b)
  | .untilF a b => untilF (tag f a) (tag f b)

def law (f a : BForm) :=
  conj (implies (tag f a) (rhs f a)) (implies (rhs f a) (tag f a))

def pack (f : BForm) : List BForm → BForm
  | [] => truth
  | a :: xs => conj (law f a) (pack f xs)

def flatten (f : BForm) := conj (tag f f) (box (always (pack f (subs f))))

/-- Every box within the matrix has an unnegated atom as its entire operand. -/
def AtomicScopes : BForm → Prop
  | .atom _ => True
  | .box a => ∃ p, a = atom p
  | .neg a | .next a => AtomicScopes a
  | .conj a b | .untilF a b => AtomicScopes a ∧ AtomicScopes b

theorem law_shape (f a : BForm) :
    AtomicScopes (law f a) ∧ depth (law f a) ≤ 1 ∧ nodes (law f a) ≤ 15 := by
  cases a <;> simp [law,implies,rhs,tag,AtomicScopes,depth,nodes]

theorem packed (f : BForm) (xs : List BForm) :
    AtomicScopes (pack f xs) ∧ depth (pack f xs) ≤ 1 ∧
      nodes (pack f xs) ≤ 16*xs.length+5 := by
  induction xs with
  | nil => simp [pack,truth,implies,AtomicScopes,depth,nodes]
  | cons a xs ih =>
    obtain ⟨ha,da,na⟩ := law_shape f a
    obtain ⟨hx,dx,nx⟩ := ih
    change (AtomicScopes (law f a) ∧ AtomicScopes (pack f xs)) ∧
      max (depth (law f a)) (depth (pack f xs)) ≤ 1 ∧
      nodes (law f a) + nodes (pack f xs) + 1 ≤ 16 * (xs.length+1) + 5
    exact ⟨⟨ha,hx⟩,by omega,by omega⟩

theorem shape (f : BForm) :
    ∃ p a, flatten f = conj (atom p) (box a) ∧ AtomicScopes a := by
  refine ⟨label f f,always (pack f (subs f)),rfl,?_⟩
  exact ⟨(packed f (subs f)).1,by simp [truth,implies,AtomicScopes]⟩

/-- The matrix is a Boolean combination of p, Xp, box p and U(p,q). -/
def Matrix : BForm → Prop
  | .atom _ => True
  | .neg a => Matrix a
  | .conj a b => Matrix a ∧ Matrix b
  | .box a | .next a => ∃ p, a = atom p
  | .untilF a b => (∃ p, a = atom p) ∧ ∃ q, b = atom q

theorem pack_matrix (f : BForm) (xs : List BForm) : Matrix (pack f xs) := by
  induction xs with
  | nil => simp [pack,truth,implies,Matrix]
  | cons a xs ih =>
    have loc : Matrix (law f a) := by
      cases a <;> simp [law,implies,rhs,tag,Matrix]
    exact ⟨loc,ih⟩

theorem normal (f : BForm) :
    ∃ p a, flatten f = conj (atom p) (box (always a)) ∧ Matrix a :=
  ⟨label f f,pack f (subs f),rfl,pack_matrix f _⟩

theorem depth_bound (f : BForm) : depth (flatten f) ≤ 2 := by
  have h := (packed f (subs f)).2.1
  simp only [flatten,tag,always,sometimes,truth,implies,depth]
  omega

/-- Count X and U as well as historical necessity.
    With boxes switched off this is temporal depth alone. -/
def nesting (boxes : Bool) : BForm → Nat
  | .atom _ => 0
  | .neg a => nesting boxes a
  | .box a => nesting boxes a + (if boxes then 1 else 0)
  | .next a => nesting boxes a + 1
  | .conj a b => max (nesting boxes a) (nesting boxes b)
  | .untilF a b => max (nesting boxes a) (nesting boxes b) + 1

theorem pack_nesting (boxes : Bool) (f : BForm) (xs : List BForm) :
    nesting boxes (pack f xs) ≤ 1 := by
  induction xs with
  | nil => simp [pack,truth,implies,nesting]
  | cons a xs ih =>
    have e : nesting boxes (law f a) ≤ 1 := by
      cases a <;> cases boxes <;> simp [law,implies,tag,rhs,nesting]
    change max (nesting boxes (law f a)) (nesting boxes (pack f xs)) ≤ 1
    omega

theorem nesting_bound (f : BForm) :
    nesting false (flatten f) ≤ 2 ∧ nesting true (flatten f) ≤ 3 := by
  have a := pack_nesting false f (subs f)
  have b := pack_nesting true f (subs f)
  simp only [flatten,tag,always,sometimes,truth,implies,nesting,Bool.false_eq_true,
    if_false,if_true]
  omega

theorem linear (f : BForm) : nodes (flatten f) ≤ 16 * nodes f + 16 := by
  have b := (packed f (subs f)).2.2
  rw [count] at b
  simp only [flatten,tag,always,sometimes,truth,implies,nodes]
  omega

def Below (n : Nat) : BForm → Prop
  | .atom p => p < n
  | .box a | .neg a | .next a => Below n a
  | .conj a b | .untilF a b => Below n a ∧ Below n b

theorem rhs_below {a f : BForm} (m : a ∈ subs f) : Below (nodes f) (rhs f a) := by
  cases a with
  | atom p => exact label_lt m
  | neg x | box x | next x => exact label_lt (below m x (.tail _ (root x)))
  | conj x y | untilF x y =>
    exact ⟨label_lt (below m x (.tail _ (List.mem_append_of_mem_left _ (root x)))),
      label_lt (below m y (.tail _ (List.mem_append_of_mem_right _ (root y))))⟩

theorem truth_below (f : BForm) : Below (nodes f) truth := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (label_lt (root f))
  exact ⟨pos,pos⟩

theorem pack_below (f : BForm) (xs : List BForm) (sub : ∀ a ∈ xs, a ∈ subs f) :
    Below (nodes f) (pack f xs) := by
  induction xs with
  | nil => exact truth_below f
  | cons a xs ih =>
    have e := sub a (.head _)
    have p := label_lt e
    have q := rhs_below e
    exact ⟨⟨⟨p,q⟩,⟨q,p⟩⟩,ih (fun x m => sub x (.tail _ m))⟩

theorem alphabet (f : BForm) : Below (nodes f) (flatten f) :=
  ⟨label_lt (root f),pack_below f _ (fun _ m => m),truth_below f⟩

theorem target_nodes (I : Type) (a : BForm) :
    (Tableau.parts (embed I a)).length = nodes a := by
  induction a <;> simp [Tableau.parts,embed,nodes, *] <;> omega

theorem target_bound (I : Type) (f : BForm) :
    (Tableau.parts (embed I (flatten f))).length ≤ 16 * nodes f + 16 := by
  rw [target_nodes]
  exact linear f

theorem pack_iff (r : Slice H) (w : Val H) (f : BForm) (xs : List BForm) (s : Nat) (g : H) :
    dst r w (pack f xs) s g ↔
      ∀ a ∈ xs, (w (label f a) s g ↔ dst r w (rhs f a) s g) := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ e
      cases e
    · exact fun _ => Blocks.top r w s g
  | cons a xs ih =>
    rw [pack,atConj,ih,law,atConj,imp,imp]
    simp only [tag,atAtom,List.mem_cons,or_imp,forall_and,forall_eq,iff_def,and_assoc]

def Laws (r : Slice H) (w : Val H) (f : BForm) (t : Nat) (h : H) :=
  ∀ g, r t h g → ∀ s, t ≤ s → ∀ a ∈ subs f,
    (w (label f a) s g ↔ dst r w (rhs f a) s g)

theorem flat_iff (r : Slice H) (w : Val H) (f : BForm) (t : Nat) (h : H) :
    dst r w (flatten f) t h ↔ w (label f f) t h ∧ Laws r w f t h := by
  change (_ ∧ ∀ g, r t h g → dst r w (always (pack f (subs f))) t g) ↔ _
  simp only [glob,pack_iff,Laws,tag,atAtom]

def record (r : Slice H) (v : Val H) (f : BForm) : Val H :=
  fun i => dst r v (entry (subs f) i)

theorem recorded {a f : BForm} (m : a ∈ subs f) :
    record r v f (label f a) = dst r v a := by
  unfold record label
  rw [(recover m).1]

theorem rebuild {a f : BForm} (r : Slice H) (v : Val H) (m : a ∈ subs f) :
    dst r (record r v f) (rhs f a) = dst r v a := by
  have vsub := below m
  cases a with
  | atom p => exact recorded m
  | neg x | next x | box x =>
    have xmem := vsub x (.tail _ (root x))
    simp only [rhs,tag,dst,recorded xmem]
  | conj x y | untilF x y =>
    have xmem := vsub x (.tail _ (List.mem_append_of_mem_left _ (root x)))
    have ymem := vsub y (.tail _ (List.mem_append_of_mem_right _ (root y)))
    simp only [rhs,tag,dst,recorded xmem,recorded ymem]

theorem forward {f : BForm} (p : dst r v f t h) :
    dst r (record r v f) (flatten f) t h := by
  rw [flat_iff,recorded (root f)]
  refine ⟨p,fun _ _ _ _ a m => ?_⟩
  rw [recorded m,rebuild r v m]

def project (w : Val H) (f : BForm) : Val H := fun p => w (label f (atom p))

/-- Refinement keeps every later alternative inside the original class. -/
theorem readback {f : BForm} (mem : Memory r) (ok : Laws r w f t h) (a : BForm)
    (m : a ∈ subs f) (s : Nat) (le : t ≤ s) (g : H) (rel : r t h g) :
    w (label f a) s g ↔ dst r (project w f) a s g := by
  induction a generalizing s g with
  | atom p => exact Iff.rfl
  | neg a ih =>
    exact (ok g rel s le _ m).trans (not_congr (ih (below m _ (.tail _ (root a))) s le g rel))
  | next a ih =>
    exact (ok g rel s le _ m).trans (ih (below m _ (.tail _ (root a))) (s+1) (Nat.le.step le) g rel)
  | box a ih =>
    apply (ok g rel s le _ m).trans
    change (∀ z, r s g z → w (label f a) s z) ↔
      ∀ z, r s g z → dst r (project w f) a s z
    have e (z : H) (u : r s g z) :=
      ih (below m _ (.tail _ (root a))) s le z ((mem.eqv t).trans rel (past mem t s g z le u))
    exact ⟨fun b z u => (e z u).mp (b z u),fun b z u => (e z u).mpr (b z u)⟩
  | conj a b ih jh =>
    have l := below m a (.tail _ (List.mem_append_of_mem_left _ (root a)))
    have u := below m b (.tail _ (List.mem_append_of_mem_right _ (root b)))
    exact (ok g rel s le _ m).trans (and_congr (ih l s le g rel) (jh u s le g rel))
  | untilF a b ih jh =>
    have l := below m a (.tail _ (List.mem_append_of_mem_left _ (root a)))
    have u := below m b (.tail _ (List.mem_append_of_mem_right _ (root b)))
    apply (ok g rel s le _ m).trans
    simp only [rhs,tag,dst]
    constructor
    · rintro ⟨n,lo,hit,pre⟩
      exact ⟨n,lo,(ih l n (Nat.le_trans le lo) g rel).mp hit,fun j x y =>
        (jh u j (Nat.le_trans le x) g rel).mp (pre j x y)⟩
    · rintro ⟨n,lo,hit,pre⟩
      exact ⟨n,lo,(ih l n (Nat.le_trans le lo) g rel).mpr hit,fun j x y =>
        (jh u j (Nat.le_trans le x) g rel).mpr (pre j x y)⟩

theorem backward {f : BForm} (mem : Memory r) (p : dst r w (flatten f) t h) :
    dst r (project w f) f t h := by
  obtain ⟨bit,ok⟩ := (flat_iff ..).mp p
  exact (readback mem ok f (root f) t (Nat.le_refl _) h ((mem.eqv t).refl _)).mp bit

theorem at_point (mem : Memory r) (f : BForm) (t : Nat) (h : H) :
    (∃ w, dst r w (flatten f) t h) ↔ ∃ v, dst r v f t h :=
  ⟨fun ⟨_,p⟩ => ⟨_,backward mem p⟩,fun ⟨_,p⟩ => ⟨_,forward p⟩⟩

theorem sat_iff (i : I) (f : BForm) :
    Tableau.Sat (embed I (flatten f)) ↔ Tableau.Sat (embed I f) := by
  constructor
  · rintro ⟨S,M,g,s,p⟩
    let M' : Tableau.Model I S := ⟨M.slice,M.frame,project M.atom f⟩
    exact ⟨S,M',g,s,(embed_iff ..).mpr (backward (forget i M.frame) ((embed_iff ..).mp p))⟩
  · rintro ⟨S,M,g,s,p⟩
    let M' : Tableau.Model I S := ⟨M.slice,M.frame,record M.slice M.atom f⟩
    exact ⟨S,M',g,s,(embed_iff ..).mpr (forward ((embed_iff ..).mp p))⟩

theorem knowledge_iff (i : I) (f : KForm) :
    Tableau.Sat (embed I (flatten (tr f))) ↔
      ∃ (S : Type) (s : Slice S) (u : Val S) (g : S) (n : Nat),
        ByState s ∧ src s u f n g := by
  rw [sat_iff i]
  constructor
  · rintro ⟨S,M,g,n,p⟩
    refine ⟨S,M.slice,M.atom,g,n,states.mpr (forget i M.frame),?_⟩
    rw [←preserve]
    exact (embed_iff ..).mp p
  · rintro ⟨S,s,u,g,n,q,p⟩
    rw [←preserve] at p
    exact ⟨S,⟨s,extend I (states.mp q),u⟩,g,n,(embed_iff ..).mpr p⟩

def knowledgeNodes : KForm → Nat
  | .atom _ => 1
  | .neg b | .know b | .next b => knowledgeNodes b + 1
  | .conj b c | .untilF b c => knowledgeNodes b + knowledgeNodes c + 1

theorem tr_nodes (a : KForm) : nodes (tr a) = knowledgeNodes a := by
  induction a <;> simp [tr,nodes,knowledgeNodes, *] <;> omega

theorem knowledge_bound (I : Type) (a : KForm) :
    (Tableau.parts (embed I (flatten (tr a)))).length ≤ 16 * knowledgeNodes a + 16 := by
  rw [←tr_nodes]
  exact target_bound I _

theorem game_iff [DecidableEq I] [Tableau.Enum I] (i : I) {k m : Nat}
    (f : TraceGame.Finite k m) :
    Tableau.Sat (embed I (flatten (encode f))) ↔ ¬TraceGame.Realizable f := by
  rw [sat_iff i,sat_tree i,TraceGame.tree_iff,TraceGame.determined]
  exact Classical.not_not.symm

theorem game_bound (I : Type) {k m : Nat} (f : TraceGame.Finite k m) :
    (Tableau.parts (embed I (flatten (encode f)))).length ≤
      16 * (size f * (k+25) + k * (k+3) + m * 20 + 4*k + 120) + 16 := by
  exact Nat.le_trans (target_bound I (encode f))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (quadratic f)) _)

theorem decide_iff [DecidableEq I] [Tableau.Enum I] (i : I) (f : BForm) :
    Tableau.decideDTDS i (embed I (flatten f)) = true ↔
    Tableau.decideDTDS i (embed I f) = true := by
  rw [Tableau.decideDTDS_iff,Tableau.decideDTDS_iff,sat_iff i]

namespace Boundary

/-- At time zero the two histories are separate. Later they merge. -/
def merge : Slice Bool := fun s x y => s = 0 → x = y
def test := next (neg (box truth))
def bits : Val Bool := fun p s x =>
  x = false ∧ (p = 0 ∨ (p = 1 ∧ s ≠ 0) ∨ (p = 2 ∧ s = 0) ∨ p = 3 ∨ p = 6)

theorem merge_equivalences (s : Nat) : Equivalence (merge s) :=
  ⟨fun _ _ => rfl,fun p e => (p e).symm,fun p q e => (p e).trans (q e)⟩

theorem not_memory : ¬Memory merge := by
  intro m
  have bad := m.back 0 false true (fun e => False.elim (Nat.succ_ne_zero 0 e)) rfl
  cases bad

theorem box_bit (s : Nat) :
    (∀ z, merge s false z → bits 3 s z) ↔ s = 0 := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro p
    have e := (u true (fun q => False.elim (p q))).1
    cases e
  · intro e z u
    exact ⟨(u e).symm,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

theorem fake_laws : Laws merge bits test 0 false := by
  intro g hg s _ a m
  have e := hg rfl
  subst g
  simp [test,truth,implies,subs] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change bits 0 s false ↔ bits 1 (s+1) false
    simp [bits]
  · change bits 1 s false ↔ ¬ bits 2 s false
    simp [bits]
  · change bits 2 s false ↔ ∀ z, merge s false z → bits 3 s z
    rw [box_bit]
    simp [bits]
  · change bits 3 s false ↔ ¬ bits 4 s false
    simp [bits]
  · change bits 4 s false ↔ bits 5 s false ∧ bits 6 s false
    simp [bits]
  · exact Iff.rfl
  · change bits 6 s false ↔ ¬ bits 5 s false
    simp [bits]
  · exact Iff.rfl

theorem counterexample :
    dst merge bits (flatten test) 0 false ∧ ¬ ∃ v, dst merge v test 0 false := by
  constructor
  · apply (flat_iff ..).mpr
    exact ⟨⟨rfl,.inl rfl⟩,fake_laws⟩
  · rintro ⟨v,p⟩
    exact p (fun z _ => Blocks.top merge v 1 z)

/-- The class checked by the outer box is fixed at (h,t).
    At (g,s) does the new box still stay inside that class? -/
def inside (r : Slice H) (t : Nat) (h : H) (s : Nat) (g : H) :=
  ∀ z, r s g z → r t h z

/-- No truth constraints are imposed outside the root class.
    Inside it the seven names follow the subformulas of X (not (box true)). -/
def witness (r : Slice H) (t : Nat) (h : H) : Val H := fun p s g =>
  r t h g ∧ ((p = 0 ∧ ¬inside r t h (s+1) g) ∨ (p = 1 ∧ ¬inside r t h s g) ∨
    (p = 2 ∧ inside r t h s g) ∨ p = 3 ∨ p = 6)

theorem witness_laws (r : Slice H) (t : Nat) (h : H) :
    Laws r (witness r t h) test t h := by
  intro g hg s _ a m
  simp [test,truth,implies,subs] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change witness r t h 0 s g ↔ witness r t h 1 (s+1) g
    simp [witness,hg]
  · change witness r t h 1 s g ↔ ¬witness r t h 2 s g
    simp [witness,hg]
  · change witness r t h 2 s g ↔ ∀ z, r s g z → witness r t h 3 s z
    simp [witness,hg,inside]
  · change witness r t h 3 s g ↔ ¬witness r t h 4 s g
    simp [witness,hg]
  · change witness r t h 4 s g ↔ witness r t h 5 s g ∧ witness r t h 6 s g
    simp [witness,hg]
  · exact Iff.rfl
  · change witness r t h 6 s g ↔ ¬witness r t h 5 s g
    simp [witness,hg]
  · exact Iff.rfl

theorem impossible (r : Slice H) (t : Nat) (h : H) : ¬∃ v, dst r v test t h := by
  rintro ⟨u,p⟩
  exact p (fun z _ => Blocks.top r u (t+1) z)

/-- The flattened test detects exactly the new alternatives of this history.
    This local result uses reflexivity only at the point under consideration. -/
theorem test_iff (refl : r t h h) :
    (∃ w, dst r w (flatten test) t h) ↔ ∃ z, r (t+1) h z ∧ ¬r t h z := by
  constructor
  · rintro ⟨w,p⟩
    obtain ⟨bit,ok⟩ := (flat_iff ..).mp p
    have now := ok h refl t (Nat.le_refl _) test (root _)
    have nxt := ok h refl (t+1) (Nat.le_succ _)
    have one : w 1 (t+1) h ↔ ¬ w 2 (t+1) h :=
      nxt (neg (box truth)) (by decide)
    have two : w 2 (t+1) h ↔ ∀ z, r (t+1) h z → w 3 (t+1) z :=
      nxt (box truth) (by decide)
    apply Classical.byContradiction
    intro no
    apply (one.mp (now.mp bit))
    apply two.mpr
    intro z hz
    have old : r t h z := Classical.byContradiction (fun a => no ⟨z,hz,a⟩)
    have there := ok z old (t+1) (Nat.le_succ _)
    have three : w 3 (t+1) z ↔ ¬w 4 (t+1) z := there truth (by decide)
    have four : w 4 (t+1) z ↔ w 5 (t+1) z ∧ w 6 (t+1) z :=
      there (conj (atom 0) (neg (atom 0))) (by decide)
    have six : w 6 (t+1) z ↔ ¬ w 5 (t+1) z := there (neg (atom 0)) (by decide)
    exact three.mpr (fun q => (six.mp (four.mp q).2) (four.mp q).1)
  · rintro ⟨z,hz,out⟩
    refine ⟨witness r t h,(flat_iff ..).mpr ⟨?_,witness_laws r t h⟩⟩
    exact ⟨refl,.inl ⟨rfl,fun e => out (e z hz)⟩⟩

theorem memory_iff_test (eqv : ∀ t, Equivalence (r t)) :
    Memory r ↔ ∀ t h, ¬∃ w, dst r w (flatten test) t h := by
  constructor
  · intro mem s g p
    exact impossible r s g ((at_point mem test s g).mp p)
  · intro no
    refine ⟨eqv,?_⟩
    intro s g z p
    apply Classical.byContradiction
    intro old
    exact no s g ((test_iff ((eqv s).refl g)).mpr ⟨z,p,old⟩)

theorem memory_iff (eqv : ∀ t, Equivalence (r t)) :
    Memory r ↔ ∀ (f : BForm) (t : Nat) (h : H),
      ((∃ w, dst r w (flatten f) t h) ↔ ∃ v, dst r v f t h) := by
  constructor
  · exact fun mem => at_point mem
  · intro all
    exact (memory_iff_test eqv).mpr (fun s g p => impossible r s g ((all test s g).mp p))

end Boundary

end Foundations.Flatten
