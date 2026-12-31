import FibExtDense
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree Polarity LinearSplit
variable {H D : Type} {s : Slice H} {v : Val H} {h : H} {r : Slice D}
  {a : BForm} {π : D → H} {idH : H → Nat} {b : Nat → Nat}

/-- Reserve 0 for the stem, 1 through t for unopened cohorts,
    and the remaining k * ways k slots for all visible tags. -/
def address (t k : Nat) : Option (Nat × Nat) → Nat
  | none => 0
  | some (d,l) => if d<k then t+1+(d*ways k+l) else d+1

theorem fits (t k : Nat) (x : Copy s h idH) :
    address t k (key t k x) < 1+t+cost k := by
  cases x with
  | none => change 0<1+t+cost k;omega
  | some x =>
    by_cases a : x.date<t
    · by_cases z : x.date<k
      · have u : x.date*ways k+(rank x.tag k).val < cost k :=
          (Sample.block (⟨x.date,z⟩ : Fin k) (rank x.tag k)).isLt
        simp only [key,if_pos a,address,if_pos z,label]
        omega
      simp only [key,if_pos a,address,if_neg z]
      omega
    simp only [key,if_neg a,address]
    omega

theorem nonzero (t k : Nat) (x : Exit s h idH) : address t k (some (x.date,label k x))≠0 := by
  simp only [address]
  have n := Nat.zero_le (x.date*ways k)
  split <;> omega

theorem unpair (t k : Nat) (x y : Copy s h idH)
    (e : address t k (key t k x)=address t k (key t k y)) : key t k x=key t k y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      by_cases d : y.date<t
      · simp only [key,if_pos d] at e
        exact False.elim (nonzero t k y e.symm)
      simp [key,d]
  | some x =>
    cases y with
    | none =>
      by_cases d : x.date<t
      · simp only [key,if_pos d] at e
        exact False.elim (nonzero t k x e)
      simp [key,d]
    | some y =>
      by_cases a : x.date<t
      · by_cases d : y.date<t
        · simp only [key,if_pos a,if_pos d] at e ⊢
          by_cases c : x.date<k
          · by_cases l : y.date<k
            · simp only [address,label,if_pos c,if_pos l] at e ⊢
              have f : Sample.block (⟨x.date,c⟩ : Fin k) (rank x.tag k)=
                  Sample.block (⟨y.date,l⟩ : Fin k) (rank y.tag k) := Fin.ext (Nat.add_left_cancel e)
              obtain ⟨v,w⟩ := Sample.block_inj f
              exact congrArg some (Prod.ext (congrArg Fin.val v) (congrArg Fin.val w))
            simp only [address,if_pos c,if_neg l] at e
            have n := Nat.zero_le (x.date*ways k)
            omega
          by_cases l : y.date<k
          · simp only [address,if_neg c,if_pos l] at e
            have n := Nat.zero_le (y.date*ways k)
            omega
          simp only [address,if_neg c,if_neg l] at e
          simp only [label,if_neg c,if_neg l,Nat.succ.inj e]
        simp only [key,if_pos a,if_neg d] at e
        exact False.elim (nonzero t k x e)
      by_cases d : y.date<t
      · simp only [key,if_neg a,if_pos d] at e
        exact False.elim (nonzero t k y e.symm)
      simp [key,a,d]

theorem width (b : Nat → Nat) (s : Slice H) (h : H) (idH : H → Nat) (t : Nat) :
    AtMost (bundle b s h idH) none t (1+t+b t) := by
  let k := stage b t
  refine ⟨fun x => ⟨address t k (key t k x),Nat.lt_of_lt_of_le (fits t k x)
    (Nat.add_le_add_left (affordable b t t (Nat.le_refl _)) _)⟩,fun x y _ _ => ?_⟩
  exact ⟨fun d => Fin.ext (congrArg (address t k) d),
    fun d => unpair t k x y (congrArg Fin.val d)⟩

def Up (s : Slice H) (r : Slice D) (π : D → H) :=
  ∀ t g w, s t (π g) w → ∃ x, r t g x ∧ π x=w

theorem stem {x : Copy s h idH} {t k : Nat} (m : Memory s)
    (e : key t k x=none) : s t h (proj x) := by
  cases x with
  | none => exact (m.eqv t).refl _
  | some x =>
    by_cases d : x.date<t
    · simp [key,d] at e
    exact past m _ _ _ _ (Nat.le_of_not_lt d) x.ok

theorem from_stem (k : Nat) (idH : H → Nat) {t : Nat} {w : H} (e : s t h w) :
    ∃ x : Copy s h idH, key t k x=none ∧ proj x=w := by
  obtain ⟨x,a,z,_⟩ := retag idH e zeroTag 0
  exact ⟨some x,by simp [key,a],z⟩

/-- A departed class still has a representative for every history that
    was available when it departed. Only finitely many tag bits are fixed. -/
theorem lift_all (m : Memory s) (h : H) (idH : H → Nat) (b : Nat → Nat) :
    Up s (bundle b s h idH) proj := by
  intro t g w d
  let k := stage b t
  by_cases a : key t k g=none
  · obtain ⟨x,u,z⟩ := from_stem k idH ((m.eqv t).trans (stem m a) d)
    exact ⟨x,a.trans u.symm,z⟩
  cases g with
  | none => exact False.elim (a rfl)
  | some g =>
    have l : g.date<t := by
      apply Nat.lt_of_not_ge
      intro c
      exact a (by simp [key,Nat.not_lt_of_le c])
    have q : s g.date h w :=
      (m.eqv g.date).trans g.ok (past m _ t _ _ (Nat.le_of_lt l) d)
    obtain ⟨x,u,z,v⟩ := retag idH q g.tag k
    have y : label k g=label k x := (label_iff u.symm k).mpr (fun _ i p => (v i p).symm)
    refine ⟨some x,?_,z⟩
    change key t k (some g)=key t k (some x)
    simp [key,u,l,y]

theorem up (u : Up s r π) (v : Val H) (a : BForm) (t : Nat) (g : D) :
    (mono true a → dst r (Sample.atoms v π) a t g → dst s v a t (π g)) ∧
    (mono false a → dst s v a t (π g) → dst r (Sample.atoms v π) a t g) := by
  induction a generalizing t g with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e b => e ((ih t g).2 z b),fun z e b => e ((ih t g).1 z b)⟩
  | next _ ih => exact ih _ g
  | box _ ih =>
    refine ⟨fun z e w b => ?_,fun z => Bool.noConfusion z.1⟩
    obtain ⟨x,d,rfl⟩ := u t g w b
    exact (ih t x).1 z.2 (e x d)
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih t g).1 z.1 e.1,(jh t g).1 z.2 e.2⟩,
      fun z e => ⟨(ih t g).2 z.1 e.1,(jh t g).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,b⟩ => ⟨n,l,(ih n g).1 z.1 e,fun j d c => (jh j g).1 z.2 (b j d c)⟩,
      fun z ⟨n,l,e,b⟩ => ⟨n,l,(ih n g).2 z.1 e,fun j d c => (jh j g).2 z.2 (b j d c)⟩⟩

theorem wide_transfer {g : D} (u : Up s r π) (b : ∀ t x, r t g x → s t (π g) (π x))
    (v : Val H) (a : BForm) (t : Nat) :
    (inside false true a → dst s v a t (π g) → dst r (Sample.atoms v π) a t g) ∧
    (inside false false a → dst r (Sample.atoms v π) a t g → dst s v a t (π g)) := by
  induction a generalizing t with
  | atom _ => exact ⟨fun _ => id,fun _ => id⟩
  | neg _ ih => exact ⟨fun z e c => e ((ih t).2 z c),fun z e c => e ((ih t).1 z c)⟩
  | next _ ih => exact ih _
  | box f _ =>
    refine ⟨fun z e w l => (up u v f t w).2 z (e _ (b t w l)),fun z e w l => ?_⟩
    obtain ⟨x,d,rfl⟩ := u t g w l
    exact (up u v f t x).1 z (e x d)
  | conj _ _ ih jh =>
    exact ⟨fun z e => ⟨(ih t).1 z.1 e.1,(jh t).1 z.2 e.2⟩,
      fun z e => ⟨(ih t).2 z.1 e.1,(jh t).2 z.2 e.2⟩⟩
  | untilF _ _ ih jh =>
    exact ⟨fun z ⟨n,l,e,c⟩ => ⟨n,l,(ih n).1 z.1 e,fun j d f => (jh j).1 z.2 (c j d f)⟩,
      fun z ⟨n,l,e,c⟩ => ⟨n,l,(ih n).2 z.1 e,fun j d f => (jh j).2 z.2 (c j d f)⟩⟩

def Bounded (a : BForm) (b : Nat → Nat) := ∃ (A : Type) (r : Slice A) (w : Val A) (g : A),
    Memory r ∧ Distinct r ∧ dst r w a 0 g ∧ (∀ t, AtMost r g t (1+t+b t))

theorem wide_model (m : Memory s) (e : dst s v a 0 h) (z : inside false true a)
    (d : Escapes b) : Bounded a b := by
  obtain ⟨r,w,p,_,_,_,u⟩ := Sample.small m e z
  let idN := @nameNumber a
  let l := bundle b r none idN
  have g : ∀ t x, l t none x → r t (proj (s:=r) (h:=none) (idH:=idN) none) (proj x) :=
    fun t x q => stem (k:=stage b t) p (Eq.symm q)
  exact ⟨_,l,_,none,mem ..,bundle_dist name_inj d,
    (wide_transfer (lift_all p none idN b) g w a 0).1 z u,width b r none idN⟩

theorem thin_bound (m : Memory s) (e : dst s v a 0 h) {q : BForm} (z : Thin q true a)
    (b : Nat → Nat) : Bounded a b := by
  obtain ⟨w,u⟩ := thin_model m e z
  refine ⟨_,fan,w,none,LinearSplit.memory,fan_dist,u,fun t => ?_⟩
  obtain ⟨c,v⟩ := stamp_width t
  exact ⟨fun x => ⟨(c x).val,by have d := (c x).isLt;omega⟩,fun x y l r =>
    (v x y l r).trans ⟨fun p => Fin.ext (congrArg (@Fin.val (t+1)) p),
      fun p => Fin.ext (congrArg (@Fin.val (1+t+b t)) p)⟩⟩

/-- For two occurrences, any prescribed divergent additive allowance suffices. -/
theorem slow (m : Memory s) (e : dst s v a 0 h) (z : (scopes a).length≤2)
    (d : Escapes b) : Bounded a b := by
  rcases two z true with x|⟨q,y⟩
  · exact wide_model m e x d
  exact thin_bound m e y b

end Foundations.FibExt
