import ThreeProbeChoice
set_option autoImplicit false
namespace Foundations.ThreeProbe
open Recall FibExt FoundationsCheck
variable {H : Type} {s : Slice H} {h x y : H} {t k n c b : Nat}

/-- Keep the old frame outside one offshoot. Replace that offshoot by c+1
    copies of the histories from the offshoot at k, without distinguishing
    the copies by the equivalence relations. -/
abbrev Outside (s : Slice H) (h : H) (n : Nat) := {x : H // ¬Leaves s h x n}
abbrev Inside (s : Slice H) (h : H) (k c : Nat) := {x : H // Leaves s h x k} × Fin (c+1)
abbrev Graft (s : Slice H) (h : H) (k n c : Nat) := Sum (Outside s h n) (Inside s h k c)

def base (m : Memory s) (h : H) (k n c : Nat) : Graft s h k n c :=
  .inl ⟨h,fun e => e.2 ((m.eqv _).refl _)⟩

def stem : Graft s h k n c → H
  | .inl x => x.val
  | .inr _ => h

def later (j : Nat) : Graft s h k n c → Graft s h k n c → Prop
  | .inl x, .inl y => s j x.val y.val
  | .inr x, .inr y => s (k+(j-n)) x.1.val y.1.val
  | _,_ => False

def graft (s : Slice H) (h : H) (k n c : Nat) : Slice (Graft s h k n c) :=
  fun t x y => if t≤n then s t (stem x) (stem y) else later t x y

theorem early (d : t≤n) (x y : Graft s h k n c) :
    graft s h k n c t x y ↔ s t (stem x) (stem y) := by rw [graft,if_pos d]

theorem late (d : n<t) (x y : Graft s h k n c) :
    graft s h k n c t x y ↔ later t x y := by rw [graft,if_neg (Nat.not_le.mpr d)]

theorem outside (t : Nat) (x y : Outside s h n) :
    graft s h k n c t (.inl x) (.inl y) ↔ s t x.val y.val := by
  by_cases e : t≤n
  · exact early e _ _
  exact late (Nat.lt_of_not_ge e) _ _

theorem inside (d : n<t) (x y : Inside s h k c) :
    graft s h k n c t (.inr x) (.inr y) ↔ s (k+(t-n)) x.1.val y.1.val := late d _ _

theorem graft_mem (m : Memory s) (h : H) (k n c : Nat) : Memory (graft s h k n c) := by
  constructor
  · intro t
    by_cases d : t≤n
    · exact ⟨fun _ => (early d ..).mpr ((m.eqv _).refl _),
        fun a => (early d ..).mpr ((m.eqv _).symm ((early d ..).mp a)),
        fun a b => (early d ..).mpr ((m.eqv _).trans ((early d ..).mp a) ((early d ..).mp b))⟩
    have u := late (Nat.lt_of_not_ge d) (s:=s) (h:=h) (k:=k) (c:=c)
    constructor
    · intro x; apply (u _ _).mpr
      cases x <;> exact (m.eqv _).refl _
    · intro x y a
      apply (u _ _).mpr
      have p := (u _ _).mp a
      cases x <;> cases y <;> simp only [later] at p ⊢
      all_goals solve | exact (m.eqv _).symm p | exact p
    · intro x y z a b
      apply (u _ _).mpr
      have p := (u _ _).mp a
      have q := (u _ _).mp b
      cases x <;> cases y <;> cases z <;> simp only [later] at p q ⊢
      all_goals solve | exact (m.eqv _).trans p q | contradiction
  intro t x y d
  rcases Nat.lt_trichotomy t n with a|a|a
  · exact (early (Nat.le_of_lt a) ..).mpr (m.back _ _ _ ((early a ..).mp d))
  · subst t
    have e := (late (Nat.lt_succ_self _) ..).mp d
    apply (early (Nat.le_refl _) ..).mpr
    cases x <;> cases y <;> simp only [later,stem] at e ⊢
    all_goals solve | exact m.back _ _ _ e | contradiction | exact (m.eqv _).refl _
  have e := (late (Nat.lt_succ_of_lt a) ..).mp d
  apply (late a ..).mpr
  cases x <;> cases y <;> simp only [later] at e ⊢
  all_goals solve | exact m.back _ _ _ e | contradiction | exact earlier m e (by omega)

theorem one_exit (z : Binary s) (p : Leaves s h x k) (q : Leaves s h y k) :
    s (k+1) x y := ((z k h x y p.1 q.1).resolve_left p.2).resolve_left q.2

theorem stay (m : Memory s) (x y : Outside s h n) (p : s n h x.val) (q : s n h y.val) :
    s (n+1) x.val y.val := by
  have a : s (n+1) h x.val := Classical.byContradiction fun e => x.property ⟨p,e⟩
  have b : s (n+1) h y.val := Classical.byContradiction fun e => y.property ⟨q,e⟩
  exact (m.eqv _).trans ((m.eqv _).symm a) b

theorem graft_binary (m : Memory s) (z : Binary s) (h : H) (k n c : Nat) :
    Binary (graft s h k n c) := by
  intro t x y w p q
  rcases Nat.lt_trichotomy t n with d|d|d
  · simp only [early d]
    exact z _ _ _ _ ((early (Nat.le_of_lt d) ..).mp p) ((early (Nat.le_of_lt d) ..).mp q)
  · subst t
    have a := (early (Nat.le_refl n) ..).mp p
    have b := (early (Nat.le_refl n) ..).mp q
    have same (u v : Inside s h k c) : s (k+(n.succ-n)) u.1.val v.1.val := by
      rw [show n.succ-n=1 by omega]
      exact one_exit z u.1.property v.1.property
    cases x <;> cases y <;> cases w <;>
      simp only [stem] at a b <;>
      simp only [late (Nat.lt_succ_self n),later, Nat.add_sub_cancel_left]
    · exact z _ _ _ _ a b
    · exact .inl (stay m _ _ ((m.eqv _).symm b) ((m.eqv _).trans ((m.eqv _).symm b) a))
    · exact .inr (.inl (stay m _ _ ((m.eqv _).symm a) ((m.eqv _).trans ((m.eqv _).symm a) b)))
    · exact .inr (.inr (same _ _))
    · exact .inr (.inr (stay m _ _ a b))
    · exact .inr (.inl (same _ _))
    · exact .inl (same _ _)
    exact .inl (same _ _)
  have a := (late d ..).mp p
  have b := (late d ..).mp q
  have e : k+(t+1-n)=k+(t-n)+1 := by omega
  cases x <;> cases y <;> cases w <;> simp only [later] at a b <;>
    simp only [late (Nat.lt_succ_of_lt d),later,e]
  all_goals solve | exact z _ _ _ _ a b | contradiction

theorem root_out (m : Memory s) (h : H) (k n c : Nat) (x : Outside s h n) :
    ¬Leaves (graft s h k n c) (base m h k n c) (.inl x) n := by
  intro p
  exact x.property ⟨(outside ..).mp p.1,fun e => p.2 ((outside ..).mpr e)⟩

theorem graft_bound (m : Memory s) (u : Bound s h k b) (n c : Nat) :
    Bound (graft s h k n c) (base m h k n c) n (b * (c+1)) := by
  obtain ⟨f,d⟩ := u
  let code : Graft s h k n c → Fin (b*(c+1))
    | .inl x => Sample.block (f x.val) 0
    | .inr x => Sample.block (f x.1.val) x.2
  refine ⟨code,fun x y a p r e => ?_⟩
  cases x with
  | inl x => exact False.elim (root_out m h k n c x a)
  | inr x =>
    cases y with
    | inl y => exact False.elim (root_out m h k n c y p)
    | inr y =>
      have all (t : Nat) : s t x.1.val y.1.val :=
        earlier m ((inside (show n<n+1+t by omega) ..).mp (r (n+1+t))) (by omega)
      have v : Sample.block (f x.1.val) x.2=Sample.block (f y.1.val) y.2 := e
      obtain ⟨a,b⟩ := Sample.block_inj v
      exact congrArg Sum.inr (Prod.ext (Subtype.eq (d _ _ x.1.property y.1.property all a)) b)

end Foundations.ThreeProbe