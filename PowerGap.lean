import PowerCone

/-!
# The obstruction at full capacity on the right component

At a positive time, all m−1 nonzero codes must be represented among
the m next digits. This leaves at most one digit for unmarked rays.
Two successive pulses would therefore have identical infinite paths.
-/
set_option autoImplicit false
namespace Foundations.Spectrum
open Recall Classical
variable {m t : Nat} {v : Val (Space m)} {z w : Ray m}

/-- If two unmarked rays split now, label their children 0 and m.
The marked children already realize every intermediate label. -/
theorem blank_step (r : Power.Rich (F m) (base m) v m) (ht : 0<t)
    (e : R m t z w) (a : ¬v 0 (t+1) (.inr z)) (b : ¬v 0 (t+1) (.inr w)) :
    z.val t=w.val t := by
  by_cases diff : z.val t=w.val t
  · exact diff
  exfalso
  let label := fun x : Ray m =>
    if v 0 (t+1) (.inr x) then r.code t (.inr x) else if x.val t=z.val t then 0 else m
  have same (x y : Ray m) (h : R m t z x) (g : R m t z y) (d : x.val t=y.val t) :
      label x=label y := by
    have u : F m (t+1) (.inr x) (.inr y) := by
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|lt
      · exact eq.symm ▸ d
      exact (h i lt).symm.trans (g i lt)
    have marked : v 0 (t+1) (.inr x) ↔ v 0 (t+1) (.inr y) :=
      ⟨r.base.same _ (start _ _) _ _ u,
       r.base.same _ (start _ _) _ _ (((mem m).eqv _).symm u)⟩
    have agree := r.agree _ _ (start _ _) _ u
    simp only [label,marked,agree,d]
  have pick (i : Fin (m+1)) : ∃ x : Ray m, R m t z x ∧ label x=i.val := by
    by_cases lo : i.val=0
    · exact ⟨z,fun _ _ => rfl,by simp [label,a,lo]⟩
    by_cases hi : i.val=m
    · exact ⟨w,e,by simp [label,b,Ne.symm diff,hi]⟩
    obtain ⟨x,g,c,k⟩ := r.send t (.inr z) (start _ _) i.val (by omega) (by omega)
    cases x with
    | inl x => exact False.elim (Nat.ne_of_gt ht g)
    | inr x => exact ⟨x,g,by simp [label,c,k]⟩
  let f : Fin (m+1) → Fin m := fun i =>
    ⟨(pick i).choose.val t,(pick i).choose.property.1 t⟩
  apply Nat.not_succ_le_self m
  apply LinearSplit.limit_of_injection f
  intro i j h
  have u := (pick i).choose_spec
  have d := (pick j).choose_spec
  exact Fin.ext (u.2.symm.trans ((same _ _ u.1 d.1 (congrArg Fin.val h)).trans d.2))

/-- Two rays with a common positive prefix and permanently unmarked
tails have the same value at each coordinate, hence are the same ray. -/
theorem blank_unique (r : Power.Rich (F m) (base m) v m) (ht : 0<t)
    (e : R m t z w) (a : ∀ i, t≤i → ¬v 0 (i+1) (.inr z))
    (b : ∀ i, t≤i → ¬v 0 (i+1) (.inr w)) : z=w := by
  have all (n : Nat) : R m n z w := by
    induction n with
    | zero => exact fun _ u => False.elim (Nat.not_lt_zero _ u)
    | succ n ih =>
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|lt
      · subst i
        by_cases h : t≤n
        · exact blank_step r (Nat.lt_of_lt_of_le ht h) ih (a _ h) (b _ h)
        exact e n (Nat.lt_of_not_ge h)
      exact ih _ lt
  exact Subtype.eq (funext fun i => all (i+1) i (Nat.lt_succ_self _))

/-- A pulse at time one forbids a pulse at time two on the same
history. The fresh supply would nevertheless require both histories. -/
theorem no_full_supply (hm : 0<m) (r : Power.Rich (F m) (base m) v m) : False := by
  obtain ⟨x,h,_,a⟩ := r.base.fresh (.inr (zero hm)) (start _ _) 1
  cases x with
  | inl _ => exact Nat.succ_ne_zero 0 h
  | inr z =>
    obtain ⟨y,e,c,b⟩ := r.base.fresh (.inr z) (start _ _) 2
    cases y with
    | inl _ => exact Nat.succ_ne_zero 1 e
    | inr w =>
      have eq : z=w := blank_unique r (by decide : 0<2) e
        (fun i l => (a i (by omega)).1) (fun i l => (b i l).1)
      subst w
      exact (a 1 (Nat.le_refl _)).2 c

theorem lacks (p : Nat) (l : 2≤p) : ¬Power.Anchored p (F (2^p)) (base _) := by
  intro h
  have pos : 0<p := by omega
  obtain ⟨v,e⟩ := (Power.anchored_iff (mem _) _ pos).mp h
  obtain ⟨r⟩ := Power.resources (mem _) pos e
  exact no_full_supply (Nat.pow_pos (by decide)) r

end Foundations.Spectrum
