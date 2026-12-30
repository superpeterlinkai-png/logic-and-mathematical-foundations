import PowerTest
/-! A full source plus an additional component with bounded branching
and no repeated paths. The components separate at time one. -/
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical Higher
variable {m n t p : Nat}

abbrev Ray (m : Nat) :=
  { a : Nat → Nat // (∀ i, a i<m) ∧ ∃ k, ∀ i, k≤i → a i=0 }
def R (m t : Nat) (x y : Ray m) := ∀ i, i<t → x.val i=y.val i
theorem memory (m : Nat) : Memory (R m) :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun e i h => (e i h).symm,fun e d i h => (e i h).trans (d i h)⟩,
    fun _ _ _ e i h => e i (Nat.lt.step h)⟩

def zero (l : 0<m) : Ray m := ⟨fun _ => 0,fun _ => l,0,fun _ _ => rfl⟩
def write (x : Ray m) (t k : Nat) (l : k<m) : Ray m :=
  ⟨fun i => if i<t then x.val i else if i=t then k else 0,by
    constructor
    · intro i;dsimp;split
      · exact x.property.1 _
      split <;> omega
    exact ⟨t+1,fun i d => by simp [show ¬i<t by omega,show i≠t by omega]⟩⟩

theorem before (x : Ray m) (t k : Nat) (l : k<m) :
    R m t x (write x t k l) := fun _ b => (if_pos b).symm
theorem at_write (x : Ray m) (t k : Nat) (l : k<m) :
    (write x t k l).val t=k := by simp [write]
theorem after (x : Ray m) (t k : Nat) (l : k<m) (b : t<n) :
    (write x t k l).val n=0 := by simp [write,Nat.not_lt_of_ge (Nat.le_of_lt b),Nat.ne_of_gt b]

abbrev Space (m : Nat) := Sum Tree (Ray m)
def base (m : Nat) : Space m := .inl root
def F (m t : Nat) : Space m → Space m → Prop
  | .inl x,.inl y => T t x y
  | .inr x,.inr y => R m t x y
  | _,_ => t=0

theorem start (x y : Space m) : F m 0 x y := by
  cases x <;> cases y
  · exact fun _ l => by omega
  · rfl
  · rfl
  exact fun _ l => by omega

theorem mem (m : Nat) : Memory (F m) := by
  constructor
  · intro t
    cases t with
    | zero => exact ⟨fun _ => start _ _,fun _ => start _ _,fun _ _ => start _ _⟩
    | succ t =>
      constructor
      · rintro (x|x)
        · exact (Tmem.eqv _).refl _
        exact ((memory m).eqv _).refl _
      · rintro (x|x) (y|y) e
        · exact (Tmem.eqv _).symm e
        · exact e
        · exact e
        exact ((memory m).eqv _).symm e
      rintro (x|x) (y|y) (z|z) a b <;> simp only [F,Nat.succ_ne_zero] at *
      · exact (Tmem.eqv _).trans a b
      all_goals first | contradiction | exact ((memory m).eqv _).trans a b
  rintro t (x|x) (y|y) e
  · exact Tmem.back _ _ _ e
  · exact False.elim (Nat.succ_ne_zero _ e)
  · exact False.elim (Nat.succ_ne_zero _ e)
  exact (memory m).back _ _ _ e

def flags (m : Nat) : Val (Ray m)
  | 0,0,_ => False
  | 0,t+1,x => 2≤x.val t
  | _,t,x => x.val t=1

theorem rich (l : 3≤m) :
    Nonempty (Power.Rich (R m) (zero (by omega : 0<m)) (flags m) (m-1)) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,fun t x => x.val t-1,?_,?_⟩
  · exact fun _ z => Nat.not_succ_le_zero _ z
  · intro x _
    obtain ⟨k,e⟩ := x.property.2
    exact ⟨k,fun i b => show ¬2≤x.val i by rw [e i b];omega⟩
  · intro x _ t y e
    change 2≤x.val t → 2≤y.val t
    rw [e t (Nat.lt_succ_self _)]
    exact id
  · intro x _ t
    refine ⟨_,before x t 2 (by omega),Nat.le_of_eq (at_write _ _ _ _).symm,?_⟩
    intro i d
    simp [flags,after _ _ _ _ d]
  · exact fun _ => Nat.zero_ne_one
  · intro x _ t
    refine ⟨_,before x t 1 (by omega),at_write _ _ _ _,?_⟩
    intro i d
    have q := Nat.lt_of_le_of_lt d (Nat.lt_succ_self _)
    cases Nat.eq_or_lt_of_le d with
    | inl e => subst i;simp [flags,at_write,after _ _ _ _ q]
    | inr e => simp [flags,after _ _ _ _ e,after _ _ _ _ q]
  · intro t x _ y e
    exact congrArg (fun k => k-1) (e t (Nat.lt_succ_self _))
  intro t x _ k a b
  refine ⟨_,before x t (k+1) (by omega),?_,?_⟩
  · simp [flags,at_write];omega
  simp [at_write]

def lookup (l : List BForm) (x : Ray m) : Tree :=
  ⟨fun i => LogCheck.selectWith l (x.val i),by
    obtain ⟨n,h⟩ := x.property.2
    exact ⟨n,fun j p => by simp [h j p,LogCheck.selectWith]⟩⟩

def join (π : Ray m → Tree) : Space m → Tree
  | .inl x => x
  | .inr x => π x

theorem routes (l : List BForm) (p : l.length<m) :
    ThreeSingle.Routes (F m) (base m) l (join (lookup l)) := by
  refine ⟨rfl,?_,?_⟩
  · rintro (x|x) _ t (y|y) z
    · exact z
    · have h : t=0 := z
      exact fun _ u => by omega
    · have h : t=0 := z
      exact fun _ u => by omega
    · exact fun i h => congrArg (LogCheck.selectWith l) (z i h)
  rintro (x|x) _ t f a
  · exact ⟨.inl (reroute x t f),show T t x _ from fun _ b => (if_pos b).symm,rfl⟩
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp a
  let y := write x t (k.val+1) (by omega)
  refine ⟨.inr y,before x _ _ _,Subtype.eq ?_⟩
  funext i
  change LogCheck.selectWith l (y.val i)=(reroute (lookup l x) t (l.get k)).val i
  rcases Nat.lt_trichotomy i t with u|u|u
  · rw [←before x t _ _ i u]
    exact (if_pos u).symm
  · subst i
    simp [y,at_write,LogCheck.selectWith,List.get?_eq_get k.isLt,reroute]
  simp [y,after _ _ _ _ u,LogCheck.selectWith,reroute,Nat.not_lt.mpr (Nat.le_of_lt u),Nat.ne_of_gt u]

theorem few_neg (a : BForm) (l : negCount true a<m) (u : FibExt.Sat a) :
    ∃ v, dst (F m) v a 0 (base m) :=
  enough (mem m) (routes (demand true a) (by rw [ThreeSingle.length];exact l)) (fun _ e => e) u

theorem on_left {π : Space m → Tree} {P N : List BForm} {w : Val Tree}
    (r : Route (F m) (base m) w π P N P N) (eq : ∀ x, π (.inl x)=x)
    (a : BForm) (t : Nat) (x : Tree) :
    let v := Sample.atoms w π
    ((∀ f ∈ LogCheck.deep true a, f ∈ P) → (∀ f ∈ demand true a, f ∈ N) →
      dst T w a t x → dst (F m) v a t (.inl x)) ∧
    ((∀ f ∈ LogCheck.deep false a, f ∈ P) → (∀ f ∈ demand false a, f ∈ N) →
      dst (F m) v a t (.inl x) → dst T w a t x) := by
  dsimp only
  induction a generalizing t x with
  | atom a => simp only [dst,Sample.atoms,eq];exact ⟨fun _ _ => id,fun _ _ => id⟩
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
        exact (Higher.follow (mem m) r a 0 y (start _ _) false (by simp)).1 p n (e _ (fun _ d => by omega))
      have l : ∃ z : Tree, y=Sum.inl z ∧ T t x z := by
        cases y with
        | inl z => exact ⟨z,rfl,u⟩
        | inr z => exact False.elim (b u)
      obtain ⟨z,rfl,d⟩ := l
      -- The descendants of this positive box may be transferred throughout.
      exact (Higher.follow (mem m) r a t (.inl z) (start _ _) false (by simp)).1 p n (by rw [eq];exact e z d)
    intro p n e y u
    exact (ih t y).2 p (fun _ z => n _ (.tail _ z)) (e (.inl y) u)

theorem few_deep (l : 3≤m) (a : BForm) (b : 2^(LogCheck.deep true a).length≤m-1)
    (u : FibExt.Sat a) : ∃ v, dst (F m) v a 0 (base m) := by
  obtain ⟨w,e⟩ := FoundationsCheck.universal a u
  obtain ⟨g⟩ := rich l
  obtain ⟨π,k,_⟩ := Power.lift (memory m) g w _ b 0 root
  let P := LogCheck.deep true a
  let N := demand true a
  have d := grouped_local (N:=N) k (Nat.le_refl _)
  let f := join π
  have r : Route (F m) (base m) w f P N P N := by
    refine ⟨⟨?_,?_⟩,rfl,?_,?_⟩
    · rintro t _ (x|x) _ (y|y) z
      · exact fun _ _ => equal Tmem z _ w
      · exact fun _ _ => equal Tmem (show T t x (π y) from fun i h =>
          False.elim (Nat.not_lt_zero _ ((show t=0 from z) ▸ h))) _ w
      · exact fun _ _ => equal Tmem (show T t (π x) y from fun i h =>
          False.elim (Nat.not_lt_zero _ ((show t=0 from z) ▸ h))) _ w
      exact d.pos t (Nat.zero_le _) x (fun _ p => by omega) y z
    · rintro t _ (x|x) _ j z b
      · exact byContradiction fun q => b fun y h => byContradiction fun c => q ⟨.inl y,h,c⟩
      obtain ⟨y,h,c⟩ := d.neg t (Nat.zero_le _) x (fun _ q => by omega) j z b
      exact ⟨.inr y,h,c⟩
    · rintro t (y|y) z j _
      · exact equal Tmem z j w
      have q : t=0 := z
      exact equal Tmem (show T t root (π y) from fun i h => by omega) j w
    exact fun _ _ _ z => byContradiction fun q => z fun y h =>
      byContradiction fun c => q ⟨.inl y,h,c⟩
  exact ⟨_,(on_left r (fun _ => rfl) a 0 root).1 (fun _ z => z) (fun _ z => z) e⟩

theorem large (l : 2≤p) : 3≤2^p :=
  Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_of_le_right (by decide) l)

theorem supports (l : 2≤p) : LogCheck.Universal (2^p+p) (F (2^p)) (base _) := by
  intro a u e
  by_cases b : negCount true a<2^p
  · exact few_neg a b e
  have z := ThreePolarity.total a true
  have c : (LogCheck.deep true a).length<p := by
    rcases LogCheck.saved a true with h|h <;> omega
  apply few_deep (large l) a _ e
  have v := Nat.pow_le_pow_of_le_right (by decide : 0<2) c
  rw [Nat.pow_succ] at v
  have q := large l
  omega

end Foundations.Spectrum
