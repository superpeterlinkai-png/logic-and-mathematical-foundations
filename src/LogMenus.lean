import LogDefect
set_option autoImplicit false
namespace Foundations.LogCheck
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical
variable {j n t : Nat} {P N : List BForm} {v : Val Tree}

def selectWith (N : List BForm) : Nat → Option BForm
  | 0 => none
  | k+1 => N.get? k

noncomputable def chosen (v : Val Tree) (N : List BForm) (t : Nat) (x : Tree)
    (i : Fin j) := (pick v Tmem t x (selectWith N i.val)).choose

theorem chose (v : Val Tree) (N : List BForm) (t : Nat) (x : Tree) (i : Fin j) :
    T t x (chosen v N t x i) := (pick v Tmem t x (selectWith N i.val)).choose_spec.1

theorem answer (u : N.length<j) {a : Tree} {f : BForm} (e : f ∈ N)
    (d : ¬dst T v (box f) t a) :
    ∃ i : Fin j, ¬dst T v f t (chosen v N t a i) := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp e
  refine ⟨⟨k.val+1,by omega⟩,fun z => d ?_⟩
  exact (pick v Tmem t a (N.get? k.val)).choose_spec.2.2 _ (List.get?_eq_get k.isLt) z

noncomputable def thin (v : Val Tree) (N : List BForm) (j : Nat) : Menu j where
  atSlot i k b := T 3 (chosen v N 2 (chosen v N 1 root i) k) b
  inhab _ _ := ⟨_,(Tmem.eqv _).refl _⟩
  stable _ _ _ _ e a := (Tmem.eqv _).trans a e
  initial i k _ a := (Tmem.eqv _).trans (chose v N 1 root i) (Tmem.back 1 _ _
    ((Tmem.eqv _).trans (chose v N 2 _ k) (Tmem.back 2 _ _ a)))

theorem thin_two {i k : Fin j} {x : Tree} (d : (thin v N j).atSlot i k x) :
    T 2 (chosen v N 1 root i) x :=
  (Tmem.eqv _).trans (chose v N 2 _ k) (Tmem.back 2 _ _ d)

theorem few_negative (w : N.length<j) (P : List BForm) (v : Val Tree) :
    ∃ D : Menu j, D.Covers v P N := by
  refine ⟨thin v N j,?_,?_,?_,?_⟩
  · intro f u e
    obtain ⟨i,d⟩ := answer w u e
    let k : Fin j := ⟨0,by omega⟩
    have a : chosen v N 2 (chosen v N 1 root i) k=chosen v N 1 root i :=
      (pick v Tmem 2 _ none).choose_spec.2.1 rfl
    exact ⟨i,k,_,(Tmem.eqv _).refl _,by rw [a];exact d⟩
  · intro i k b x y p q f _
    exact (equal Tmem ((Tmem.eqv _).trans ((Tmem.eqv _).symm (thin_two p)) (thin_two q)) f v).mp
  · intro i k x p f a e
    obtain ⟨d,u⟩ := answer w a (fun b => e ((equal Tmem (thin_two p) f v).mp b))
    exact ⟨d,_,(Tmem.eqv _).refl _,u⟩
  intro i k x y p q f _
  exact (equal Tmem ((Tmem.eqv _).trans ((Tmem.eqv _).symm p) q) f v).mp

/-- Code the truth vector at a single level, constant throughout each old class. -/
theorem palette (v : Val Tree) (t : Nat) (P : List BForm) :
    ∃ c : Tree → Fin (2^P.length), ∀ x y, c x=c y ↔
      ∀ f ∈ P, dst T v (box f) t x ↔ dst T v (box f) t y := by
  induction P with
  | nil => exact ⟨fun _ => ⟨0,by simp⟩,fun _ _ => ⟨fun _ _ u => False.elim (by cases u),fun _ => rfl⟩⟩
  | cons a P ih =>
    obtain ⟨c,e⟩ := ih
    let b := fun x => dst T v (box a) t x
    let w : Tree → Fin (2^(a::P).length) := fun x =>
      ⟨2*(c x).val+(if b x then 1 else 0),by
        have h := (c x).isLt
        rw [List.length_cons,Nat.pow_succ]
        split <;> omega⟩
    refine ⟨w,fun x y => ⟨fun d => ?_,fun z => ?_⟩⟩
    · have l : 2*(c x).val+(if b x then 1 else 0)=2*(c y).val+(if b y then 1 else 0) :=
        congrArg Fin.val d
      have u : c x=c y := by apply Fin.ext;split at l <;> split at l <;> omega
      intro f k
      cases k with
      | tail _ p => exact (e x y).mp u f p
      | head =>
        change b x ↔ b y
        by_cases h : b x <;> by_cases q : b y <;> simp [h,q] at l ⊢ <;> omega
    have h := (e x y).mpr fun f k => z f (.tail _ k)
    have l : b x ↔ b y := z _ (.head _)
    apply Fin.ext
    simp only [w,h,propext l]

theorem pack (w : 2^P.length≤j) (v : Val Tree) (t : Nat) :
    ∃ c : Tree → Fin j, ∀ x y, c x=c y ↔
      ∀ f ∈ P, dst T v (box f) t x ↔ dst T v (box f) t y := by
  obtain ⟨c,e⟩ := palette v t P
  exact ⟨fun x => ⟨(c x).val,Nat.lt_of_lt_of_le (c x).isLt w⟩,fun x y =>
    ⟨fun d => (e x y).mp (Fin.ext (congrArg (@Fin.val j) d)),fun d =>
      Fin.ext (congrArg (@Fin.val (2^P.length)) ((e x y).mpr d))⟩⟩

theorem few_positive (w : 2^P.length≤j) (N : List BForm) (v : Val Tree) :
    ∃ D : Menu j, D.Covers v P N := by
  obtain ⟨a,h⟩ := pack w v 2
  obtain ⟨b,q⟩ := pack w v 3
  let A := fun i x => T 1 root x ∧ a x=i
  let first := fun i => if z : ∃ x, A i x then z.choose else root
  have base (i) : T 1 root (first i) := by
    dsimp only [first];split
    · next z => exact z.choose_spec.1
    exact (Tmem.eqv _).refl _
  have alpha (x) (l : T 1 root x) : a (first (a x))=a x := by
    have z : ∃ y, A (a x) y := ⟨x,l,rfl⟩
    dsimp only [first];rw [dif_pos z];exact z.choose_spec.2
  let B := fun i k x => A (a (first i)) x ∧ b x=k
  let last := fun i k => if z : ∃ x, B i k x then z.choose else first i
  have beta (i k) : A (a (first i)) (last i k) := by
    dsimp only [last];split
    · next z => exact z.choose_spec.1
    exact ⟨base _,rfl⟩
  have slot (i x) (l : A (a (first i)) x) : B i (b (last i (b x))) x := by
    have z : ∃ y, B i (b x) y := ⟨x,l,rfl⟩
    exact ⟨l,by dsimp only [last];rw [dif_pos z,z.choose_spec.2]⟩
  let D : Menu j := {
    atSlot := fun i k => B i (b (last i k))
    inhab := fun i k => ⟨last i k,beta _ _,rfl⟩
    stable := by
      intro i k x y l e
      exact ⟨⟨(Tmem.eqv _).trans e.1.1 (earlier Tmem l (by decide)),
          ((h y x).mpr fun f _ => (equal Tmem (Tmem.back 2 _ _ l) f v).symm).trans e.1.2⟩,
          ((q y x).mpr fun f _ => (equal Tmem l f v).symm).trans e.2⟩
    initial := fun _ _ _ d => d.1.1 }
  refine ⟨D,?_,?_,?_,?_⟩
  · intro f _ d
    exact byContradiction fun u => d fun x l => byContradiction fun r =>
      u ⟨a x,b x,x,slot _ _ ⟨l,(alpha _ l).symm⟩,r⟩
  · intro i k g x y d e f p
    exact ((h x y).mp (d.1.2.trans e.1.2.symm) f p).mp
  · intro i k x e f _ d
    apply byContradiction
    intro u
    apply d
    intro y l
    have eq := (h x y).mpr fun g _ => equal Tmem l g v
    exact byContradiction fun r =>
      u ⟨b y,y,slot i y ⟨(Tmem.eqv _).trans e.1.1 (Tmem.back 1 _ _ l),eq.symm.trans e.1.2⟩,r⟩
  intro i k x y d e f p
  exact ((q x y).mp (d.2.trans e.2.symm) f p).mp

/-- Only boxes strictly below another positive box can constrain
    histories in the added component after the initial time. -/
def deep : Bool → BForm → List BForm
  | _,atom _ => []
  | b,neg a => deep (!b) a
  | b,next a => deep b a
  | b,conj a c | b,untilF a c => deep b a ++ deep b c
  | b,box a => if b then demand false a else deep b a

theorem saved (a : BForm) (b : Bool) :
    (deep b a).length=0 ∨ (deep b a).length < negCount (!b) a := by
  induction a generalizing b with
  | atom _ => exact .inl rfl
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | conj a d ih jh | untilF a d ih jh =>
    have u := ih b
    have w := jh b
    simp only [deep,List.length_append,negCount]
    omega
  | box a ih =>
    cases b
    · exact ih false
    exact .inr (by simp [deep,ThreeSingle.length,negCount])

theorem on_left {D : Menu j} (c : D.Covers v P N) (a : BForm) (t : Nat) (x : Tree) :
    let w := Sample.atoms v D.read
    ((∀ f ∈ deep true a, f ∈ P) → (∀ f ∈ demand true a, f ∈ N) →
      dst T v a t x → dst (F j) w a t (.inl x)) ∧
    ((∀ f ∈ deep false a, f ∈ P) → (∀ f ∈ demand false a, f ∈ N) →
      dst (F j) w a t (.inl x) → dst T v a t x) := by
  dsimp only
  induction a generalizing t x with
  | atom _ => exact ⟨fun _ _ => id,fun _ _ => id⟩
  | neg a ih => exact ⟨fun p n b z => b ((ih t x).2 p n z),fun p n b z => b ((ih t x).1 p n z)⟩
  | next _ ih => exact ih (t+1) x
  | conj a b ih jh =>
    constructor <;> intro p n e
    · exact ⟨(ih t x).1 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) e.1,
        (jh t x).1 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) e.2⟩
    exact ⟨(ih t x).2 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) e.1,
        (jh t x).2 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) e.2⟩
  | untilF a b ih jh =>
    constructor <;> intro p n <;> rintro ⟨k,l,w,z⟩
    · exact ⟨k,l,(ih k x).1 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) w,
        fun i u q => (jh i x).1 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) (z i u q)⟩
    exact ⟨k,l,(ih k x).2 (fun _ h => p _ (List.mem_append_of_mem_left _ h))
        (fun _ h => n _ (List.mem_append_of_mem_left _ h)) w,
        fun i u q => (jh i x).2 (fun _ h => p _ (List.mem_append_of_mem_right _ h))
        (fun _ h => n _ (List.mem_append_of_mem_right _ h)) (z i u q)⟩
  | box a ih =>
    constructor
    · intro p n e y u
      by_cases b : t=0
      · subst t
        exact (D.follow c a y 0).1 p n (e _ (fun _ d => by omega))
      obtain ⟨z,rfl,d⟩ := only_left (by omega) u
      -- The descendants of this positive box may be transferred throughout.
      exact (D.follow c a (.inl z) t).1 p n (e z d)
    intro p n e y u
    exact (ih t y).2 p (fun _ z => n _ (.tail _ z)) (e _ ((left ..).mpr u))

def Universal (k : Nat) {H : Type} (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤k → FibExt.Sat a → ∃ v, dst s v a 0 h

theorem supports (j : Nat) (l : 0<j) : Universal (j+j.log2+1) (F j) (origin j) := by
  intro a cost sat
  obtain ⟨v,w⟩ := FoundationsCheck.universal a sat
  have ex : ∃ D : Menu j, D.Covers v (deep true a) (demand true a) := by
    by_cases b : (demand true a).length < j
    · exact few_negative b _ _
    apply few_positive
    rw [ThreeSingle.length] at b
    have u := total a true
    have e := saved a true
    simp only [Bool.not_true] at e u
    exact Nat.le_trans (Nat.pow_le_pow_of_le_right (by decide) (show (deep true a).length≤j.log2
      by omega)) (Nat.log2_self_le (by omega))
  obtain ⟨D,c⟩ := ex
  exact ⟨_,(on_left c a 0 root).1 (fun _ z => z) (fun _ z => z) w⟩

end Foundations.LogCheck
