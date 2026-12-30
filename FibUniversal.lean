import FibExt
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree Polarity LinearSplit
variable {H D : Type} {s : Slice H} {r : Slice D} {h g w : H} {o : D}
  {t k : Nat} {a : BForm} {π : H → D}

/-- Every natural number occurs in every class in the initial component.
    For color i, use a later selection time pair i j. -/
def Tagged (s : Slice H) (h g : H) (i : Nat) :=
  ∃ j, pick s h (Repair.pair i j) g=g

noncomputable def color (s : Slice H) (h g : H) : Nat :=
  @dite Nat (∃ i, Tagged s h g i) (Classical.propDecidable _) (fun z => z.choose) (fun _ => 0)

theorem color_full (m : Memory s) (u : Strict s h) (a : Many s h) (p : s 0 h g)
    (t i : Nat) : ∃ w, s t g w ∧ color s h w=i := by
  have l : t≤Repair.pair i t := by
    unfold Repair.pair
    by_cases q : 0<i+t
    · have z := Nat.le_mul_of_pos_right (i+t) q
      omega
    have z := Nat.zero_le ((i+t)*(i+t))
    omega
  let j := Repair.pair i t
  let w := pick s h j g
  have y : s j g w := (choice_ok m u a p j).1
  have z : pick s h j w=w := (same_pick m h y).symm
  have b : ∃ k, Tagged s h w k := ⟨i,t,z⟩
  refine ⟨w,past m t j _ _ l y,?_⟩
  unfold color
  rw [dif_pos b]
  obtain ⟨n,d⟩ := b.choose_spec
  have f := FibSplit.root m p y
  rcases Nat.lt_trichotomy (Repair.pair b.choose n) j with q|q|q
  · exact False.elim (once m u a f q d z)
  · exact (Repair.pair_injective q).1
  exact False.elim (once m u a f q z d)

def Leaves (s : Slice H) (h g : H) (t : Nat) :=
  s t h g ∧ ¬s (t+1) h g

theorem left (p : s 0 h g) (z : ¬s t h g) :
    ∃ d, d<t ∧ Leaves s h g d := by
  induction t with
  | zero => exact False.elim (z p)
  | succ t ih =>
    by_cases b : s t h g
    · exact ⟨t,Nat.lt_succ_self _,b,z⟩
    obtain ⟨d,l,q⟩ := ih b
    exact ⟨d,Nat.lt_succ_of_lt l,q⟩

theorem leaves_eq (m : Memory s) (p : Leaves s h g t) (q : Leaves s h g k) : t=k := by
  rcases Nat.lt_trichotomy t k with l|l|l
  · exact False.elim (p.2 (past m _ _ _ _ l q.1))
  · exact l
  exact False.elim (q.2 (past m _ _ _ _ l p.1))

theorem shares (m : Memory s) (q : Leaves s h g k) (l : k<t) (e : s t g w) :
    Leaves s h w k :=
  ⟨(m.eqv _).trans q.1 (past m _ _ _ _ (Nat.le_of_lt l) e),
    fun b => q.2 ((m.eqv _).trans b ((m.eqv _).symm (past m _ _ _ _ l e)))⟩

noncomputable def date (s : Slice H) (h g : H) : Option Nat :=
  @dite (Option Nat) (∃ d, Leaves s h g d) (Classical.propDecidable _)
    (fun z => some z.choose) (fun _ => none)

theorem date_of (m : Memory s) (q : Leaves s h g k) : date s h g=some k := by
  have e : ∃ d, Leaves s h g d := ⟨k,q⟩
  unfold date
  rw [dif_pos e,leaves_eq m e.choose_spec q]

theorem date_self (m : Memory s) (h : H) : date s h h=none := by
  have e : ¬∃ d, Leaves s h h d := fun ⟨_,p⟩ => p.2 ((m.eqv _).refl _)
  exact dif_neg e

theorem date_root (m : Memory s) (p : s t h g) : HoldsTo t (date s h g) := by
  unfold date
  split
  · next z =>
    change t≤z.choose
    exact Nat.le_of_not_lt (fun b => z.choose_spec.2 (past m _ _ _ _ b p))
  exact trivial

theorem fan_down (m : Memory s) (h : H) (a : ∀ g, s 0 h g) : Down fan s (date s h) := by
  intro t g w e
  by_cases d : s t h g
  · have b := (m.eqv _).trans d e
    exact fun _ l => ⟨fun _ => date_root m (past m _ _ _ _ l b),
      fun _ => date_root m (past m _ _ _ _ l d)⟩
  obtain ⟨k,l,q⟩ := left (a g) d
  rw [date_of m q,date_of m (shares m q l e)]
  exact (LinearSplit.memory.eqv t).refl _

theorem fan_up (m : Memory s) (a : ∀ g, s 0 h g) (u : Strict s h) :
    Up fan s (date s h) := by
  intro t g w e
  by_cases d : s t h g
  · have b := (e t (Nat.le_refl _)).mp (date_root m d)
    cases w with
    | none => exact ⟨h,(m.eqv _).symm d,date_self m _⟩
    | some i =>
      obtain ⟨x,l,q⟩ := u i
      exact ⟨x,(m.eqv _).trans ((m.eqv _).symm d) (past m t i _ _ b l),
        date_of m (k:=i) ⟨l,q⟩⟩
  obtain ⟨k,l,q⟩ := left (a g) d
  refine ⟨g,(m.eqv t).refl _,?_⟩
  rw [date_of m q] at e ⊢
  have x := e (k+1) l
  cases w with
  | none => exact False.elim (Nat.not_succ_le_self _ (x.mpr trivial))
  | some i =>
    have y : k≤i := (e k (Nat.le_of_lt l)).mp (Nat.le_refl _)
    have z : ¬k+1≤i := fun b => Nat.not_succ_le_self _ (x.mpr b)
    exact congrArg some (by omega)

theorem morph (b : Down r s π) (c : Up r s π) (v : Val D) (f : BForm) (t : Nat) (g : H) :
    dst s (Sample.atoms v π) f t g ↔ dst r v f t (π g) := by
  induction f generalizing t g with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih t g)
  | next _ ih => exact ih _ _
  | box _ ih =>
    refine ⟨fun e w d => ?_,fun e x l => (ih t x).mpr (e _ (b t g x l))⟩
    obtain ⟨x,y,rfl⟩ := c t g w d
    exact (ih t x).mp (e _ y)
  | conj _ _ ih jh => exact and_congr (ih t g) (jh t g)
  | untilF _ _ ih jh =>
    exact ⟨fun ⟨n,l,e,u⟩ => ⟨n,l,(ih n g).mp e,fun j d z => (jh j g).mp (u j d z)⟩,
      fun ⟨n,l,e,u⟩ => ⟨n,l,(ih n g).mpr e,fun j d z => (jh j g).mpr (u j d z)⟩⟩

/-- Numbered histories of the old model, restricted to the old stem
    at date d. The default is always the old distinguished history. -/
noncomputable def read (r : Slice D) (o : D) (idD : D → Nat) (d i : Nat) : D :=
  @dite D (∃ x, r d o x ∧ idD x=i) (Classical.propDecidable _)
    (fun z => z.choose) (fun _ => o)

noncomputable def mapTo (s : Slice H) (h : H) (r : Slice D) (o : D) (idD : D → Nat) (g : H) : D :=
  (date s h g).elim o (fun d => read r o idD d (color s h g))

theorem maps (m : Memory s) (n : Memory r) (idD : D → Nat)
    (p : s t h g) : r t o (mapTo s h r o idD g) := by
  unfold mapTo date
  split
  · next z =>
    have l : t≤z.choose :=
      Nat.le_of_not_lt (fun b => z.choose_spec.2 (past m _ _ _ _ b p))
    change r t o (read r o idD z.choose (color s h g))
    unfold read
    split
    · next y => exact past n _ _ _ _ l y.choose_spec.1
    exact (n.eqv _).refl _
  exact (n.eqv _).refl _

theorem full_date (m : Memory s) (u : Strict s h) (q : Many s h)
    (p : Leaves s h g k) (l : k<t) (idD : D → Nat) (inj : ∀ x y, idD x=idD y → x=y)
    {w : D} (b : r k o w) :
    ∃ x, s t g x ∧ mapTo s h r o idD x=w := by
  obtain ⟨x,v,c⟩ := color_full m u q (past m 0 k _ _ (Nat.zero_le _) p.1) t (idD w)
  refine ⟨x,v,?_⟩
  unfold mapTo
  rw [date_of m (shares m p l v),c]
  change read r o idD k (idD w)=w
  have d : ∃ y, r k o y ∧ idD y=idD w := ⟨w,b,rfl⟩
  unfold read
  rw [dif_pos d]
  exact inj _ _ d.choose_spec.2

theorem maps_up (m : Memory s) (a : ∀ g, s 0 h g) (u : Strict s h) (q : Many s h)
    (n : Memory r) (o : D) (idD : D → Nat) (inj : ∀ x y, idD x=idD y → x=y) :
    Up r s (mapTo s h r o idD) := by
  intro t g w z
  by_cases l : s t h g
  · obtain ⟨y,p,v⟩ := u t
    have b := (n.eqv _).trans (maps m n idD l) z
    obtain ⟨x,c,d⟩ := full_date m u q (g:=y) (k:=t) ⟨p,v⟩ (Nat.lt_succ_self _) idD inj b
    exact ⟨x,(m.eqv _).trans ((m.eqv _).symm l) ((m.eqv _).trans p (m.back t _ _ c)),d⟩
  obtain ⟨k,f,p⟩ := left (a g) l
  have b := (n.eqv _).trans (maps m n idD p.1) (past n _ _ _ _ (Nat.le_of_lt f) z)
  exact full_date m u q p f idD inj b

def Sat (a : BForm) := ∃ (D : Type) (r : Slice D) (v : Val D) (o : D),
  Memory r ∧ dst r v a 0 o

def Universal (s : Slice H) (h : H) :=
  ∀ a, (scopes a).length≤2 → Sat a → ∃ v, dst s v a 0 h

def Admissible (a : BForm) := inside false true a ∨ ∃ q, Thin q true a

def Comprehensive (s : Slice H) (h : H) :=
  ∀ a, Admissible a → Sat a → ∃ v, dst s v a 0 h

theorem full_component (m : Memory s) (a0 : ∀ g, s 0 h g) (u : Strict s h) (q : Many s h) :
    Comprehensive s h := by
  rintro a z ⟨D,r,v,o,n,e⟩
  rcases z with x|⟨f,y⟩
  · obtain ⟨l,w,b,_,_,_,d⟩ := Sample.small n e x
    let p := mapTo s h l none (@nameNumber a)
    have k : p h=none := by dsimp only [p,mapTo];rw [date_self m];rfl
    have j : ∀ t g, s t h g → l t (p h) (p g) := by
      rw [k]
      exact fun _ _ c => maps m b _ c
    have d' : dst l w a 0 (p h) := by rw [k];exact d
    exact ⟨_,(wide_transfer (maps_up m a0 u q b none _ name_inj) j w a 0).1 x d'⟩
  obtain ⟨w,b⟩ := thin_model n e y
  refine ⟨_,(morph (fan_down m h a0) (fan_up m a0 u) w a 0 h).mpr ?_⟩
  rw [date_self m]
  exact b

theorem whole (m : Memory s) (a0 : ∀ g, s 0 h g) (u : Strict s h) (q : Many s h) :
    Universal s h :=
  fun a z => full_component m a0 u q a (two z true)

abbrev Component (s : Slice H) (h : H) := {g // s 0 h g}

theorem comprehensive (m : Memory s) (u : Strict s h) (q : Many s h) :
    Comprehensive s h := by
  let p : Component s h → H := Subtype.val
  let r := Sample.pull s p
  let o : Component s h := ⟨h,(m.eqv _).refl _⟩
  have a0 : ∀ g, r 0 o g := fun g => g.property
  have x : Strict r o := by
    intro t
    obtain ⟨w,d,b⟩ := u t
    exact ⟨⟨w,past m _ _ _ _ (Nat.zero_le _) d⟩,d,b⟩
  have y : Many r o := by
    intro g _ t xs
    obtain ⟨w,d,b⟩ := q (p g) g.property t (xs.map p)
    exact ⟨⟨w,FibSplit.root m g.property d⟩,d,fun l => b (List.mem_map_of_mem p l)⟩
  intro a z e
  obtain ⟨v,c⟩ := full_component (Sample.memory m p) a0 x y a z e
  let V : Val H := fun i t g => @dite Prop (s 0 h g) (Classical.propDecidable _)
    (fun f => v i t ⟨g,f⟩) (fun _ => False)
  have same : Sample.atoms V p=v := by
    funext i t g
    simp only [Sample.atoms,V,p,dif_pos g.property]
  have all : Sample.Dense a s V p := by
    intro t g w d
    exact ⟨⟨w,FibSplit.root m g.property d⟩,d,rfl⟩
  refine ⟨V,(Sample.preserve all a (Bridge.whole a) 0 o).mp ?_⟩
  rw [same]
  exact c

theorem universal (m : Memory s) (u : Strict s h) (q : Many s h) :
    Universal s h :=
  fun a z => comprehensive m u q a (two z true)

theorem universality (m : Memory s) : Universal s h ↔ Comprehensive s h := by
  constructor
  · intro z
    have c := (correspondence m).mp (z formula (Nat.le_of_eq shape.1)
      ⟨_,_,_,_,repeated_mem,repeated_model⟩)
    exact comprehensive m c.1 c.2
  · exact fun z a e => z a (two e true)

theorem universal_iff (m : Memory s) :
    Universal s h ↔ ∃ v, dst s v formula 0 h :=
  ⟨fun z => z formula (Nat.le_of_eq shape.1) ⟨_,_,_,_,repeated_mem,repeated_model⟩,
    fun p => universal m ((correspondence m).mp p).1 ((correspondence m).mp p).2⟩

theorem fixed : Universal repeated center :=
  universal repeated_mem repeated_strict repeated_many

theorem fixed_ext (b : Nat → Nat) :
    (∃ (H : Type) (s : Slice H) (h : H), Memory s ∧ Distinct s ∧ Universal s h ∧
      ∀ t, AtMost s h t (1+t+b t)) ↔ Escapes b := by
  rw [← envelope]
  exact ⟨fun ⟨_,_,_,m,d,p,w⟩ =>
      let ⟨v,z⟩ := (universal_iff m).mp p
      ⟨_,_,v,_,m,d,z,w⟩,
    fun ⟨_,_,v,_,m,d,z,w⟩ => ⟨_,_,_,m,d,(universal_iff m).mpr ⟨v,z⟩,w⟩⟩

/-- All paths of one binary tree, at a specified path. Atomic valuations
    may depend on the entire path, not just the current node. -/
theorem binary (h : Path) : Universal through h := by
  have z (g : Path) : Strict through g := by
    intro t
    obtain ⟨x,r⟩ := choose_path g t (!g t)
    refine ⟨_,x,fun e => ?_⟩
    have y := (e t (Nat.lt_succ_self _)).trans r
    cases b : g t <;> rw [b] at y <;> contradiction
  have d : Distinct through := fun _ _ e =>
    funext fun t => e (t+1) t (Nat.lt_succ_self _)
  apply universal prefix_mem (z h)
  apply (many_iff prefix_mem d).mpr
  intro g _ t
  obtain ⟨w,p,b⟩ := z g t
  exact ⟨t+1,w,Nat.le_succ _,p,b⟩

theorem binary_iff (h : Path) (z : (scopes a).length≤2) :
    Sat a ↔ ∃ v, dst through v a 0 h :=
  ⟨binary h a z,fun ⟨v,e⟩ => ⟨_,_,v,_,prefix_mem,e⟩⟩

theorem ordinary (z : (scopes a).length≤2) :
    Sat a ↔ ∃ v, dst repeated v a 0 center :=
  ⟨fixed a z,fun ⟨v,e⟩ => ⟨_,_,v,_,repeated_mem,e⟩⟩

/-- The ordinary width envelope is exactly 1+t. -/
theorem ordinary_width (b : Nat → Nat) :
    (∃ (H : Type) (s : Slice H) (h : H), Memory s ∧ Universal s h ∧
      ∀ t, AtMost s h t (b t)) ↔ ∀ t, t+1≤b t := by
  constructor
  · rintro ⟨_,_,_,m,u,w⟩ t
    obtain ⟨_,e⟩ := (universal_iff m).mp u
    exact strict_width m (strict m e) (w t)
  · intro e
    refine ⟨_,_,_,repeated_mem,fixed,fun t => ?_⟩
    obtain ⟨c,d⟩ := (repeated_width t).1
    exact ⟨fun g => ⟨(c g).val,Nat.lt_of_lt_of_le (c g).isLt (e t)⟩,fun g w p q =>
      (d g w p q).trans ⟨fun h => Fin.ext (congrArg (@Fin.val (t+1)) h),
        fun h => Fin.ext (congrArg (@Fin.val (b t)) h)⟩⟩

def OrdinaryExtra (a : BForm) := Sat a ∧ ∀ {H : Type} {s : Slice H} {v : Val H} {h : H},
    Memory s → dst s v a 0 h → Extra s h

theorem ordinary_min (p : OrdinaryExtra a) : 3≤(scopes a).length := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨_,e⟩ := fixed a (by omega) p.1
  obtain ⟨t,d⟩ := p.2 repeated_mem e 1
  exact d t (Nat.le_refl _) (repeated_width t).1

theorem fib_positive (i : Nat) : 1≤FibSplit.width i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i b => exact Nat.le_trans b (FibSplit.increasing i)

theorem fib_extra : OrdinaryExtra FibSplit.formula := by
  refine ⟨FibSplit.attained.1.1,?_⟩
  intro U s v h m e k
  let n := (k+1)+(k+1)+4
  have a : n*2+k<FibSplit.width (n*2) := by
    have l : 1+n*2*(k+1)<2^n := FibSplit.growth (k+1)
    rw [Nat.mul_succ] at l
    have d := Nat.le_mul_of_pos_left k (by dsimp [n];omega : 0<n*2)
    exact Nat.lt_of_le_of_lt (by omega) (Nat.lt_of_lt_of_le l (FibSplit.exponential n))
  refine ⟨n*2,fun j d q => ?_⟩
  have y : j+k<FibSplit.width j := by
    clear q
    induction d with
    | refl => exact a
    | @step i l ih =>
      cases i with
      | zero => dsimp [n] at l;omega
      | succ i =>
        have z := fib_positive i
        rw [FibSplit.width]
        omega
  exact Nat.not_le_of_lt y (FibSplit.lower m e q)

theorem ordinary_threshold (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ OrdinaryExtra a ∧ (scopes a).length≤k) ↔ 3≤k :=
  ⟨fun ⟨_,_,_,p,d⟩ => Nat.le_trans (ordinary_min p) d,
    fun d => ⟨FibSplit.formula,FibSplit.shape.2.2,FibSplit.shape.2.1,fib_extra,
      FibSplit.shape.1.symm ▸ d⟩⟩

theorem ordinary_all (k : Nat) :
    ((∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ Sharp.Forces a ∧ (scopes a).length≤k) ↔ 3≤k) ∧
    ((∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ OrdinaryExtra a ∧ (scopes a).length≤k) ↔ 3≤k) ∧
    ((∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ SampleThreshold.Forces a ∧
      (scopes a).length≤k) ↔ 3≤k) :=
  ⟨⟨fun ⟨_,_,_,p,d⟩ => Nat.le_trans (Sharp.minimum p) d,
    fun d => ⟨FibSplit.formula,FibSplit.shape.2.2,FibSplit.shape.2.1,FibSplit.attained.1,
      FibSplit.shape.1.symm ▸ d⟩⟩,
   ordinary_threshold k,
   ⟨fun ⟨_,_,_,p,d⟩ => Nat.le_trans (SampleThreshold.minimum p) d,
    fun d => ⟨FibSplit.formula,FibSplit.shape.2.2,FibSplit.shape.2.1,FibSplit.attained.2,
      FibSplit.shape.1.symm ▸ d⟩⟩⟩

end Foundations.FibExt
