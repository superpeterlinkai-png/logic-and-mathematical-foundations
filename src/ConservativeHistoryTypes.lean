import ConservativeHistoryCheck
/-!
# Finite descriptions of initial classes

For tuples of old observations we record the tuple at the point and which
joint tuples occur anywhere in its initial class. Agreement of these tests
recovers matching histories in both directions, without counting copies.
-/
set_option autoImplicit false
namespace Foundations.ConservativeHistory
open Recall Recall.BForm Blocks
open FibArity (possible possible_iff)
open Window (Key Profile keys unique mem_unique read within)
variable {H G : Type} {s : Slice H} {r : Slice G} {v : Val H} {u : Val G}
  {h x : H} {g y : G} {A : Vocabulary} {i : Nat} {f a : BForm}
  {L : List BForm} {b : Profile}

def cube (i : Nat) (b : Profile) : List BForm → BForm
  | [] => implies (atom i) (atom i)
  | a::l => conj (if b a then a else neg a) (cube i b l)

theorem cube_iff (s : Slice H) (v : Val H) (h : H) (i : Nat) (b : Profile) (L : List BForm) :
    dst s v (cube i b L) 0 h ↔ ∀ a ∈ L, (b a=true ↔ dst s v a 0 h) := by
  induction L with
  | nil => simp [cube,imp]
  | cons a l ih =>
    have z : dst s v (if b a then a else neg a) 0 h ↔ (b a=true ↔ dst s v a 0 h) := by
      cases b a <;> simp [dst]
    simp only [cube,dst,z,ih]
    exact ⟨fun ⟨p,q⟩ g e => (List.mem_cons.mp e).elim (fun r => r.symm ▸ p) (q g),
      fun e => ⟨e _ (.head _),fun g p => e g (.tail _ p)⟩⟩

theorem cube_old (l : A i=true) (z : Over A (listed L)) : uses A (cube i b L)=true := by
  induction L with
  | nil => simp [cube,uses,implies,l]
  | cons a L ih =>
    have p := z a (.head _)
    have q := ih (fun g d => z g (.tail _ d))
    cases e : b a <;> simp [cube,e,uses,p,q]

def cubes (i : Nat) (L : List BForm) : List BForm :=
  (Tableau.Enum.assignments L).map fun b => cube i b L

theorem cubes_old (l : A i=true) (z : Over A (listed L)) : Over A (listed (cubes i L)) := by
  intro a e
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
  exact cube_old l z

theorem covered (s : Slice H) (v : Val H) (h : H) (i : Nat) (L : List BForm) :
    ∃ a ∈ cubes i L, dst s v a 0 h := by
  letI : ∀ g, Decidable (dst s v g 0 h) := fun _ => Classical.propDecidable _
  obtain ⟨b,e,d⟩ := Tableau.Enum.assignments_agree (fun g => decide (dst s v g 0 h)) L
  exact ⟨_,List.mem_map.mpr ⟨b,e,rfl⟩,(cube_iff ..).mpr
    fun g c => by rw [d _ c,decide_eq_true_eq]⟩

def Match (L : List BForm) (s : Slice H) (v : Val H) (h : H)
    (r : Slice G) (u : Val G) (g : G) :=
  ∀ a ∈ L, dst s v a 0 h ↔ dst r u a 0 g

theorem Match.symm (e : Match L s v h r u g) : Match L r u g s v h :=
  fun a d => (e a d).symm

theorem Match.trans {J : Type} {p : Slice J} {w : Val J} {j : J}
    (e : Match L s v h r u g) (d : Match L r u g p w j) : Match L s v h p w j :=
  fun a l => (e a l).trans (d a l)

theorem matching (e : a ∈ cubes i L) (l : dst s v a 0 h) (z : dst r u a 0 g) :
    Match L s v h r u g := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
  exact fun _ d => ((cube_iff ..).mp l _ d).symm.trans ((cube_iff ..).mp z _ d)

def observations (i : Nat) (L : List BForm) :=
  L ++ (cubes i L).map possible

def descriptions (i : Nat) (L : List BForm) := cubes i (observations i L)

theorem append_iff {D : Type} {a : D} {u w : List D} :
    a ∈ u++w ↔ a ∈ u ∨ a ∈ w := by
  induction u <;> simp [ *,or_assoc]

theorem descriptions_old (l : A i=true) (z : Over A (listed L)) :
    Over A (listed (descriptions i L)) := by
  apply cubes_old l
  intro a e
  rcases append_iff.mp e with p|p
  · exact z _ p
  · obtain ⟨g,d,rfl⟩ := List.mem_map.mp p
    exact cubes_old l z g d

/-- Matching the whole list L is essential. Realizing each item of L on
    a possibly different partner would not justify this step. -/
theorem match_class (e : Match (observations i L) s v h r u g) (d : s 0 h x) :
    ∃ y, r 0 g y ∧ Match L s v x r u y := by
  obtain ⟨c,a,k⟩ := covered s v x i L
  have z := e (possible c) (List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨c,a,rfl⟩))
  obtain ⟨y,t,j⟩ := (possible_iff ..).mp (z.mp ((possible_iff ..).mpr ⟨x,d,k⟩))
  exact ⟨y,t,matching a k j⟩

structure Paired (L : List BForm) (s : Slice H) (v : Val H) (h : H)
    (r : Slice G) (u : Val G) (g : G) : Prop where
  root : Match L s v h r u g
  forth : ∀ x, s 0 h x → ∃ y, r 0 g y ∧ Match L s v x r u y
  back : ∀ y, r 0 g y → ∃ x, s 0 h x ∧ Match L s v x r u y

theorem paired (e : a ∈ descriptions i L) (l : dst s v a 0 h) (z : dst r u a 0 g) :
    Paired L s v h r u g := by
  have p := matching (L:=observations i L) e l z
  refine ⟨fun _ d => p _ (List.mem_append_of_mem_left _ d),fun _ d => match_class p d,?_⟩
  intro y d
  obtain ⟨x,b,q⟩ := match_class p.symm d
  exact ⟨x,b,q.symm⟩

/-- The initial class is observed through atom/time pairs only. -/
def column (k : Key) := adv k.2 (atom k.1)

def columns (A : Vocabulary) (f : BForm) :=
  (unique ((keys 0 f).filter (fun j => A j.1))).map column

theorem column_iff (s : Slice H) (v : Val H) (x : H) (k : Key) :
    dst s v (column k) 0 x ↔ v k.1 k.2 x := by
  rw [column,advance,Nat.zero_add];rfl

theorem column_uses (A : Vocabulary) (j : Key) : uses A (column j)=A j.1 := by
  obtain ⟨i,t⟩ := j
  change uses A (adv t (atom i))=A i
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

theorem columns_old (A : Vocabulary) (f : BForm) : Over A (listed (columns A f)) := by
  intro a e
  obtain ⟨k,d,rfl⟩ := List.mem_map.mp e
  exact (column_uses ..).trans (List.mem_filter.mp ((mem_unique ..).mp d)).2

theorem column_mem {k : Key} (e : k ∈ keys 0 f) (z : A k.1=true) :
    column k ∈ columns A f :=
  List.mem_map.mpr ⟨k,(mem_unique ..).mpr (List.mem_filter.mpr ⟨e,z⟩),rfl⟩

theorem column_match (e : Match (columns A f) s v x r u y)
    {k : Key} (d : k ∈ keys 0 f) (z : A k.1=true) : v k.1 k.2 x ↔ u k.1 k.2 y :=
  (column_iff ..).symm.trans ((e _ (column_mem d z)).trans (column_iff ..))

end Foundations.ConservativeHistory
