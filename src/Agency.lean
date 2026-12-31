/- Discrete-time STIT.  Whole-moment elimination and acceptable histories. -/
set_option autoImplicit false
namespace Foundations.Agency

variable {S J B : Type}

/-- Candidates are disjoint moments. The grand coalition partition refines them. -/
structure Cells (S : Type) where
  same : S → S → Prop
  joint : S → S → Prop
  eqM : Equivalence same
  eqG : Equivalence joint
  refines : ∀ {x y}, joint x y → same x y

namespace Cells
variable (c : Cells S) (C R : S → S → Prop)

def Lifts : Prop :=
  ∀ {x y z}, R x y → c.same y z → ∃ w, c.joint x w ∧ R w z

def MaxEdge (x y : S) : Prop :=
  C x y ∧ ∀ z, c.same y z → ∃ w, c.joint x w ∧ C w z

theorem max_lifts : c.Lifts (c.MaxEdge C) := by
  intro x y z e yz
  obtain ⟨w, xw, wz⟩ := e.2 z yz
  refine ⟨w, xw, wz, ?_⟩
  intro u zu
  obtain ⟨v, xv, vu⟩ := e.2 u (c.eqM.trans yz zu)
  exact ⟨v, c.eqG.trans (c.eqG.symm xw) xv, vu⟩

theorem max_greatest (lift : c.Lifts R) (ok : ∀ x y, R x y → C x y) :
    ∀ x y, R x y → c.MaxEdge C x y := by
  intro x y xy
  refine ⟨ok x y xy, ?_⟩
  intro z yz
  obtain ⟨w, xw, wz⟩ := lift xy yz
  exact ⟨w, xw, ok w z wz⟩

def Whole (P : S → Prop) : Prop :=
  ∀ {x y}, P x → c.same x y → P y

theorem restrict_lifts {P : S → Prop} (whole : c.Whole P) (lift : c.Lifts R) :
    c.Lifts (fun x y => P x ∧ P y ∧ R x y) := by
  intro x y z e yz
  obtain ⟨w, xw, wz⟩ := lift e.2.2 yz
  exact ⟨w, xw, whole e.1 (c.refines xw), whole e.2.1 yz, wz⟩
end Cells

/-- A finite path to a target, allowing length zero. -/
inductive Reach (R : S → S → Prop) (goal : S → Prop) : S → Prop where
  | hit {x} : goal x → Reach R goal x
  | step {x y} : R x y → Reach R goal y → Reach R goal x

theorem reach_mono {R T : S → S → Prop} {g : S → Prop} {x : S}
    (h : ∀ u v, R u v → T u v) (r : Reach R g x) : Reach T g x := by
  induction r with
  | hit a => exact .hit a
  | step e _ ih => exact .step (h _ _ e) ih

namespace Elim
variable (c : Cells S) (R : S → S → Prop) (pass : J → S → Prop)

def Within (P : S → Prop) (x y : S) : Prop := P x ∧ P y ∧ R x y

def Works (P : S → Prop) (x : S) : Prop :=
  (∃ y, Within R P x y) ∧ ∀ j, Reach (Within R P) (pass j) x

def Prune (P : S → Prop) (x : S) : Prop :=
  ∀ y, c.same x y → P y ∧ Works R pass P y

theorem prune_le (P : S → Prop) (x : S) (h : Prune c R pass P x) : P x :=
  (h x (c.eqM.refl x)).1

theorem prune_whole (P : S → Prop) : c.Whole (Prune c R pass P) :=
  fun h hxy z hyz => h z (c.eqM.trans hxy hyz)

theorem prune_mono {P Q : S → Prop} (sub : ∀ x, P x → Q x) :
    ∀ x, Prune c R pass P x → Prune c R pass Q x := by
  have inc : ∀ x y, Within R P x y → Within R Q x y :=
    fun x y e => ⟨sub x e.1, sub y e.2.1, e.2.2⟩
  intro x hx y xy
  obtain ⟨hy, ⟨z, yz⟩, hits⟩ := hx y xy
  exact ⟨sub y hy, ⟨z, inc y z yz⟩, fun j => reach_mono inc (hits j)⟩

theorem supported_iff (P : S → Prop) :
    (∀ x, P x → Prune c R pass P x) ↔
    c.Whole P ∧ ∀ x, P x → Works R pass P x := by
  constructor
  · intro h
    exact ⟨fun {x y} hx xy => (h x hx y xy).1, fun x hx => (h x hx x (c.eqM.refl x)).2⟩
  · rintro ⟨whole, work⟩ x hx y xy
    exact ⟨whole hx xy, work y (whole hx xy)⟩

def Stage : Nat → S → Prop
  | 0 => fun _ => True
  | n + 1 => Prune c R pass (Stage n)

theorem survive {P : S → Prop} (stable : ∀ x, P x → Prune c R pass P x) (n : Nat) :
    ∀ x, P x → Stage c R pass n x := by
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih => exact fun x hx => prune_mono c R pass ih x (stable x hx)

theorem survivor_iff {n : Nat} (stop : ∀ x, Stage c R pass n x → Stage c R pass (n+1) x)
    (x : S) : Stage c R pass n x ↔
    ∃ P, P x ∧ c.Whole P ∧ ∀ y, P y → Works R pass P y := by
  constructor
  · intro hx
    exact ⟨Stage c R pass n, hx, (supported_iff c R pass _).mp stop⟩
  · rintro ⟨P, hx, ok⟩
    exact survive c R pass ((supported_iff c R pass P).mpr ok) n x hx

open Classical in
noncomputable def count (P : S → Prop) : List S → Nat
  | [] => 0
  | x :: xs => count P xs + (if P x then 1 else 0)

theorem count_le (P : S → Prop) (xs : List S) : count P xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [count, List.length_cons]
    split <;> omega

theorem count_compare {P Q : S → Prop} (sub : ∀ x, Q x → P x) (xs : List S) :
    count Q xs ≤ count P xs ∧
      (count Q xs = count P xs → ∀ x, x ∈ xs → P x → Q x) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _, fun _ _ h => by cases h⟩
  | cons a xs ih =>
    rw [count, count]
    obtain ⟨le, eq⟩ := ih
    by_cases qa : Q a
    · rw [if_pos qa, if_pos (sub a qa)]
      refine ⟨by omega, ?_⟩
      intro e x h
      cases h with
      | head => exact fun _ => qa
      | tail _ hx => exact eq (by omega) x hx
    · rw [if_neg qa]
      by_cases pa : P a
      · rw [if_pos pa]
        exact ⟨by omega, fun e => by omega⟩
      · rw [if_neg pa]
        refine ⟨by omega, ?_⟩
        intro e x h
        cases h with
        | head => exact fun ha => False.elim (pa ha)
        | tail _ hx => exact eq (by omega) x hx

theorem finite_stop (rows : List S) (cover : ∀ x, x ∈ rows) :
    ∃ n, n ≤ rows.length ∧ ∀ x, Stage c R pass n x → Stage c R pass (n+1) x := by
  let P := Stage c R pass
  have go : ∀ b n, count (P n) rows ≤ b →
      ∃ m, m ≤ n+b ∧ ∀ x, P m x → P (m+1) x := by
    intro b
    induction b with
    | zero =>
      intro n hn
      have sub : ∀ x, P (n+1) x → P n x := prune_le c R pass (P n)
      obtain ⟨le, eq⟩ := count_compare (P := P n) (Q := P (n+1)) sub rows
      exact ⟨n, Nat.le_refl _, fun x => eq (by omega) x (cover x)⟩
    | succ b ih =>
      intro n hn
      have sub : ∀ x, P (n+1) x → P n x := prune_le c R pass (P n)
      obtain ⟨le, eq⟩ := count_compare (P := P n) (Q := P (n+1)) sub rows
      by_cases same : count (P (n+1)) rows = count (P n) rows
      · exact ⟨n, by omega, fun x => eq same x (cover x)⟩
      · obtain ⟨m, len, done⟩ := ih (n+1) (by omega)
        exact ⟨m, by omega, done⟩
  obtain ⟨m, le, done⟩ := go rows.length 0 (count_le _ _)
  exact ⟨m, by omega, done⟩
end Elim

/- An acceptable history visits every pass set arbitrarily late.
   A pending until may pass only at its target. -/
def Fair (pass : J → S → Prop) (p : Nat → S) : Prop :=
  ∀ n j, ∃ k, n ≤ k ∧ pass j (p k)

structure Segment (R : S → S → Prop) where
  last : Nat
  val : Nat → S
  step : ∀ n, n < last → R (val n) (val (n+1))

namespace Segment
variable {R : S → S → Prop}

def Ext (p q : Segment R) : Prop :=
  p.last ≤ q.last ∧ ∀ n, n ≤ p.last → q.val n = p.val n

theorem refl (p : Segment R) : Ext p p := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem trans {p q r : Segment R} (pq : Ext p q) (qr : Ext q r) : Ext p r :=
  ⟨Nat.le_trans pq.1 qr.1, fun n hn => (qr.2 n (Nat.le_trans hn pq.1)).trans (pq.2 n hn)⟩

theorem push (p : Segment R) {y : S} (e : R (p.val p.last) y) :
    ∃ q, Ext p q ∧ q.last = p.last+1 ∧ q.val q.last = y := by
  let v := fun n => if n ≤ p.last then p.val n else y
  have step : ∀ n, n < p.last+1 → R (v n) (v (n+1)) := by
    intro n hn
    dsimp only [v]
    rw [if_pos (show n ≤ p.last by omega)]
    by_cases h : n < p.last
    · rw [if_pos (show n+1 ≤ p.last by omega)]
      exact p.step n h
    · rw [if_neg (show ¬ n+1 ≤ p.last by omega)]
      have eq : n = p.last := by omega
      rw [eq]
      exact e
  exact ⟨⟨p.last+1, v, step⟩, ⟨Nat.le_succ _, fun _ h => if_pos h⟩,
    rfl, if_neg (show ¬ p.last + 1 ≤ p.last by omega)⟩

theorem hit {g : S → Prop} {x : S} (r : Reach R g x) :
    ∀ p : Segment R, p.val p.last = x → ∃ q, Ext p q ∧ g (q.val q.last) := by
  induction r with
  | hit hg =>
    intro p eq
    exact ⟨p, refl p, eq.symm ▸ hg⟩
  | step e _ ih =>
    intro p eq
    obtain ⟨q, pq, _, hq⟩ := p.push (eq.symm ▸ e)
    obtain ⟨r, qr, gr⟩ := ih q hq
    exact ⟨r, trans pq qr, gr⟩

theorem serve (pass : J → S → Prop) (hits : ∀ x j, Reach R (pass j) x)
    (js : List J) (p : Segment R) :
    ∃ q, Ext p q ∧ ∀ j, j ∈ js → ∃ k, p.last ≤ k ∧ k ≤ q.last ∧ pass j (q.val k) := by
  induction js generalizing p with
  | nil => exact ⟨p, refl p, fun j hj => by cases hj⟩
  | cons i is ih =>
    obtain ⟨q, pq, iq⟩ := hit (hits _ i) p rfl
    obtain ⟨r, qr, served⟩ := ih q
    refine ⟨r, trans pq qr, ?_⟩
    intro j hj
    cases hj with
    | head =>
      exact ⟨q.last, pq.1, qr.1, (qr.2 _ (Nat.le_refl _)).symm ▸ iq⟩
    | tail _ h =>
      obtain ⟨k, a, b, c⟩ := served j h
      exact ⟨k, Nat.le_trans pq.1 a, b, c⟩

theorem fair_extension (pass : J → S → Prop) (js : List J) (all : ∀ j, j ∈ js)
    (serial : ∀ x, ∃ y, R x y) (hits : ∀ x j, Reach R (pass j) x) (p : Segment R) :
    ∃ h : Nat → S, (∀ n, n ≤ p.last → h n = p.val n) ∧
      (∀ n, R (h n) (h (n+1))) ∧ Fair pass h := by
  have round : ∀ a : Segment R, ∃ b, Ext a b ∧ a.last < b.last ∧
      ∀ j, ∃ k, a.last ≤ k ∧ k ≤ b.last ∧ pass j (b.val k) := by
    intro a
    obtain ⟨y, e⟩ := serial (a.val a.last)
    obtain ⟨q, aq, len, _⟩ := a.push e
    obtain ⟨b, qb, done⟩ := serve pass hits js q
    refine ⟨b, trans aq qb, Nat.lt_of_lt_of_le (by omega) qb.1, ?_⟩
    intro j
    obtain ⟨k, l, u, ok⟩ := done j (all j)
    exact ⟨k, Nat.le_trans aq.1 l, u, ok⟩
  let t : Nat → Segment R := Nat.rec p (fun _ a => Classical.choose (round a))
  have next (i : Nat) : Ext (t i) (t (i+1)) ∧ (t i).last < (t (i+1)).last ∧
      ∀ j, ∃ k, (t i).last ≤ k ∧ k ≤ (t (i+1)).last ∧ pass j ((t (i+1)).val k) :=
    Classical.choose_spec (round (t i))
  have long (i : Nat) : i ≤ (t i).last := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (next i).2.1
  have chain (i j : Nat) (h : i ≤ j) : Ext (t i) (t j) := by
    induction h with
    | refl => exact refl _
    | step _ ih => exact trans ih (next _).1
  let path := fun i => (t i).val i
  have agree (i n : Nat) (hn : n ≤ (t i).last) : path n = (t i).val n := by
    cases Nat.le_total i n with
    | inl h => exact (chain i n h).2 n hn
    | inr h => exact ((chain n i h).2 n (long n)).symm
  refine ⟨path, agree 0, ?_, ?_⟩
  · intro n
    have b := long (n+1)
    rw [agree (n+1) n (Nat.le_trans (Nat.le_succ _) b), agree (n+1) (n+1) b]
    exact (t (n+1)).step n b
  · intro n j
    obtain ⟨k, l, u, ok⟩ := (next n).2.2 j
    exact ⟨k, Nat.le_trans (long n) l, (agree (n+1) k u).symm ▸ ok⟩
end Segment

def Until (target guard : Nat → Prop) (n : Nat) : Prop :=
  ∃ m, n ≤ m ∧ target m ∧ ∀ k, n ≤ k → k < m → guard k

theorem until_iff {U target guard : Nat → Prop}
    (step : ∀ n, U n ↔ target n ∨ (guard n ∧ U (n+1)))
    (fair : ∀ n, ∃ k, n ≤ k ∧ (¬ U k ∨ target k)) (n : Nat) :
    U n ↔ Until target guard n := by
  constructor
  · obtain ⟨k, bound, ok⟩ := fair n
    have aux : ∀ d n, n + d = k → U n → Until target guard n := by
      intro d
      induction d with
      | zero =>
        intro n eq un
        have kn : k = n := eq.symm
        have hit : target n := kn ▸ (ok.resolve_left (fun no => no (kn.symm ▸ un)))
        exact ⟨n, Nat.le_refl _, hit, fun i hi il => False.elim (Nat.not_lt_of_le hi il)⟩
      | succ d ih =>
        intro n eq un
        cases (step n).mp un with
        | inl hit =>
          exact ⟨n, Nat.le_refl _, hit, fun i hi il => False.elim (Nat.not_lt_of_le hi il)⟩
        | inr more =>
          obtain ⟨m, l, hit, gs⟩ := ih (n+1) (by omega) more.2
          refine ⟨m, by omega, hit, ?_⟩
          intro i hi il
          cases Nat.eq_or_lt_of_le hi with
          | inl eq => exact eq ▸ more.1
          | inr gt => exact gs i gt il
    exact aux (k-n) n (by omega)
  · rintro ⟨m, nm, hit, gs⟩
    have aux : ∀ d i, n ≤ i → i + d = m → U i := by
      intro d
      induction d with
      | zero =>
        intro i _ eq
        exact (step i).mpr (.inl ((show m = i from eq.symm) ▸ hit))
      | succ d ih =>
        intro i ni eq
        exact (step i).mpr (.inr ⟨gs i ni (by omega), ih (i+1) (by omega) (by omega)⟩)
    exact aux (m-n) n (Nat.le_refl _) (by omega)

structure Paths (S J : Type) where
  cells : Cells S
  edge : S → S → Prop
  pass : J → S → Prop
  jobs : List J
  cover : ∀ j, j ∈ jobs
  lift : cells.Lifts edge
  serial : ∀ x, ∃ y, edge x y
  progress : ∀ x j, Reach edge (pass j) x

namespace Paths
variable (d : Paths S J)

structure History where
  atTime : Nat → S
  step : ∀ n, d.edge (atTime n) (atTime (n+1))
  fair : Fair d.pass atTime

def Same (h g : d.History) (n : Nat) : Prop :=
  d.cells.same (h.atTime n) (g.atTime n) ∧
    ∀ k, k < n → d.cells.joint (h.atTime k) (g.atTime k)

theorem at_zero (x : S) : ∃ h : d.History, h.atTime 0 = x := by
  let p : Segment d.edge := ⟨0, fun _ => x, fun n hn => False.elim (Nat.not_lt_zero n hn)⟩
  obtain ⟨v, agree, step, fair⟩ :=
    Segment.fair_extension d.pass d.jobs d.cover d.serial d.progress p
  exact ⟨⟨v, step, fair⟩, agree 0 (Nat.le_refl _)⟩

theorem backfill (h : d.History) (n : Nat) (y : S)
    (same : d.cells.same (h.atTime n) y) :
    ∃ p : Segment d.edge, p.last = n ∧ p.val n = y ∧
      ∀ k, k < n → d.cells.joint (h.atTime k) (p.val k) := by
  induction n generalizing y with
  | zero =>
    exact ⟨⟨0, fun _ => y, fun n hn => False.elim (Nat.not_lt_zero n hn)⟩, rfl, rfl,
      fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    obtain ⟨w, hw, wy⟩ := d.lift (h.step n) same
    obtain ⟨p, len, last, before⟩ := ih w (d.cells.refines hw)
    have edge : d.edge (p.val p.last) y := by rw [len, last]; exact wy
    obtain ⟨q, ext, lenq, lastq⟩ := p.push edge
    have qn : q.last = n+1 := lenq.trans (congrArg Nat.succ len)
    refine ⟨q, qn, by rw [← qn]; exact lastq, ?_⟩
    intro k hk
    rw [ext.2 k (by omega)]
    cases Nat.eq_or_lt_of_le (show k ≤ n by omega) with
    | inl eq => rw [eq, last]; exact hw
    | inr lt => exact before k lt

theorem back (h : d.History) (n : Nat) (y : S)
    (same : d.cells.same (h.atTime n) y) :
    ∃ g : d.History, d.Same h g n ∧ g.atTime n = y := by
  obtain ⟨p, len, last, before⟩ := d.backfill h n y same
  obtain ⟨v, agree, step, fair⟩ :=
    Segment.fair_extension d.pass d.jobs d.cover d.serial d.progress p
  have endpt := (agree n (by omega)).trans last
  refine ⟨⟨v, step, fair⟩, ⟨?_, ?_⟩, endpt⟩
  · change d.cells.same (h.atTime n) (v n)
    exact endpt.symm ▸ same
  · intro k hk
    change d.cells.joint (h.atTime k) (v k)
    exact (agree k (by omega)).symm ▸ before k hk

theorem d4 (h g : d.History) (n : Nat) (same : d.Same h g (n+1)) :
    d.Same h g n ∧ d.cells.joint (h.atTime n) (g.atTime n) :=
  have joint := same.2 n (Nat.lt_succ_self n)
  ⟨⟨d.cells.refines joint, fun k hk => same.2 k (Nat.lt_succ_of_lt hk)⟩, joint⟩

theorem modal_iff (A : S → S → Prop) (sub : ∀ x y, A x y → d.cells.same x y)
    (p : S → Prop) (h : d.History) (n : Nat) :
    (∀ g : d.History, d.Same h g n → A (h.atTime n) (g.atTime n) → p (g.atTime n)) ↔
    ∀ y, A (h.atTime n) y → p y := by
  constructor
  · intro all y ay
    obtain ⟨g, hg, eq⟩ := d.back h n y (sub _ _ ay)
    exact eq ▸ all g hg (eq.symm ▸ ay)
  · exact fun all g _ ag => all _ ag

theorem independent {I : Type} (choice : I → S → S → Prop)
    (realize : ∀ x (f : I → S), (∀ i, d.cells.same x (f i)) →
      ∃ y, d.cells.same x y ∧ ∀ i, choice i (f i) y)
    (h : d.History) (n : Nat) (f : I → d.History) (same : ∀ i, d.Same h (f i) n) :
    ∃ g : d.History, d.Same h g n ∧ ∀ i, d.Same (f i) g n ∧
      choice i ((f i).atTime n) (g.atTime n) := by
  obtain ⟨y, hy, choices⟩ := realize (h.atTime n) (fun i => (f i).atTime n)
    (fun i => (same i).1)
  obtain ⟨g, hg, eq⟩ := d.back h n y hy
  refine ⟨g, hg, ?_⟩
  intro i
  refine ⟨⟨d.cells.eqM.trans (d.cells.eqM.symm (same i).1) hg.1, ?_⟩, eq.symm ▸ choices i⟩
  intro k hk
  exact d.cells.eqG.trans (d.cells.eqG.symm ((same i).2 k hk)) (hg.2 k hk)

theorem until_value (h : d.History) (j : J) (U target guard : S → Prop)
    (unfolding : ∀ x y, d.edge x y → (U x ↔ target x ∨ (guard x ∧ U y)))
    (accept : ∀ x, d.pass j x → ¬ U x ∨ target x) (n : Nat) :
    U (h.atTime n) ↔ Until (fun k => target (h.atTime k)) (fun k => guard (h.atTime k)) n := by
  apply until_iff (U := fun k => U (h.atTime k)) (fun k => unfolding _ _ (h.step k))
  intro m
  obtain ⟨k, mk, hit⟩ := h.fair m j
  exact ⟨k, mk, accept _ hit⟩
end Paths

/- A formula carries one of four instantaneous modalities.
   The local tests refer only to bits in the table and consecutive edges. -/
inductive Mode (I : Type) where
  | box
  | stit (i : I)
  | grand
  | ought (i : I)

inductive Formula (I : Type) where
  | atom (p : Nat)
  | neg (p : Formula I)
  | both (p q : Formula I)
  | modal (a : Mode I) (p : Formula I)
  | next (p : Formula I)
  | untilF (p q : Formula I)

structure Labels (d : Paths S J) (I : Type) where
  bit : S → Formula I → Prop
  act : I → S → S → Prop
  allowed : I → S → Prop

namespace Labels
variable {I : Type} {d : Paths S J} (t : Labels d I)

def domain : Mode I → S → S → Prop
  | .box => d.cells.same
  | .stit i => fun x y => d.cells.same x y ∧ t.act i x y
  | .grand => d.cells.joint
  | .ought i => fun x y => d.cells.same x y ∧ t.allowed i y

theorem same_domain (a : Mode I) : ∀ x y, t.domain a x y → d.cells.same x y := by
  cases a with
  | box => exact fun _ _ h => h
  | stit _ => exact fun _ _ h => h.1
  | grand => exact fun _ _ h => d.cells.refines h
  | ought _ => exact fun _ _ h => h.1

def Holds : Formula I → d.History → Nat → Prop
  | .atom p, h, n => t.bit (h.atTime n) (.atom p)
  | .neg p, h, n => ¬ Holds p h n
  | .both p q, h, n => Holds p h n ∧ Holds q h n
  | .modal a p, h, n =>
      ∀ g : d.History, d.Same h g n →
        t.domain a (h.atTime n) (g.atTime n) → Holds p g n
  | .next p, h, n => Holds p h (n+1)
  | .untilF p q, h, n => Until (Holds p h) (Holds q h) n

def Checked : Formula I → Prop
  | .atom _ => True
  | .neg p => Checked p ∧ ∀ x, t.bit x (.neg p) ↔ ¬ t.bit x p
  | .both p q => Checked p ∧ Checked q ∧
      ∀ x, t.bit x (.both p q) ↔ t.bit x p ∧ t.bit x q
  | .modal a p => Checked p ∧
      ∀ x, t.bit x (.modal a p) ↔ ∀ y, t.domain a x y → t.bit y p
  | .next p => Checked p ∧ ∀ x y, d.edge x y → (t.bit x (.next p) ↔ t.bit y p)
  | .untilF p q => Checked p ∧ Checked q ∧
      (∀ x y, d.edge x y → (t.bit x (.untilF p q) ↔
        t.bit x p ∨ (t.bit x q ∧ t.bit y (.untilF p q)))) ∧
      ∃ j, ∀ x, d.pass j x → ¬ t.bit x (.untilF p q) ∨ t.bit x p

theorem truth (f : Formula I) :
    t.Checked f → ∀ h n, t.bit (h.atTime n) f ↔ t.Holds f h n := by
  induction f with
  | atom p => exact fun _ h n => Iff.rfl
  | neg p ih =>
    intro ok h n
    exact (ok.2 _).trans (not_congr (ih ok.1 h n))
  | both p q ih jh =>
    intro ok h n
    exact (ok.2.2 _).trans (and_congr (ih ok.1 h n) (jh ok.2.1 h n))
  | modal a p ih =>
    intro ok h n
    have modal := d.modal_iff (t.domain a) (t.same_domain a) (fun x => t.bit x p) h n
    refine ((ok.2 (h.atTime n)).trans modal.symm).trans ?_
    constructor
    · exact fun all g hg e => (ih ok.1 g n).mp (all g hg e)
    · exact fun all g hg e => (ih ok.1 g n).mpr (all g hg e)
  | next p ih =>
    intro ok h n
    exact (ok.2 _ _ (h.step n)).trans (ih ok.1 h (n+1))
  | untilF p q ih jh =>
    intro ok h n
    obtain ⟨j, accept⟩ := ok.2.2.2
    have hu := d.until_value h j (fun x => t.bit x (.untilF p q))
      (fun x => t.bit x p) (fun x => t.bit x q) ok.2.2.1 accept n
    refine hu.trans ?_
    constructor
    · rintro ⟨m, nm, hit, gs⟩
      exact ⟨m, nm, (ih ok.1 h m).mp hit, fun k lo hi =>
        (jh ok.2.1 h k).mp (gs k lo hi)⟩
    · rintro ⟨m, nm, hit, gs⟩
      exact ⟨m, nm, (ih ok.1 h m).mpr hit, fun k lo hi =>
        (jh ok.2.1 h k).mpr (gs k lo hi)⟩

theorem realized (f : Formula I) (ok : t.Checked f) {x : S} (yes : t.bit x f) :
    ∃ h, t.Holds f h 0 := by
  obtain ⟨h, at0⟩ := d.at_zero x
  exact ⟨h, (t.truth f ok h 0).mp (at0.symm ▸ yes)⟩
end Labels

/-- One point of an original history may have many finite copies. -/
structure Projection (H : Type) (c : Cells S) (C : S → S → Prop)
    (pass : J → S → Prop) where
  mark : H → Nat → S → Prop
  total : ∀ h n, ∃ x, mark h n x
  onto : ∀ h n x y, mark h n x → c.same x y → ∃ g, mark g n y
  coherent : ∀ h n x y, mark h n x → mark h (n+1) y → C x y
  repair : ∀ h g n x y z, mark h n x → mark h (n+1) y → c.same y z →
    mark g (n+1) z → ∃ w, mark g n w ∧ c.joint x w
  eventually : ∀ h n j, ∃ k, n ≤ k ∧ ∀ x, mark h k x → pass j x

namespace Projection
variable {H : Type} {c : Cells S} {C : S → S → Prop}
  {pass : J → S → Prop} (p : Projection H c C pass)

def image (x : S) : Prop := ∃ h n, p.mark h n x

theorem edge {h n x y} (hx : p.mark h n x) (hy : p.mark h (n+1) y) :
    Elim.Within (c.MaxEdge C) p.image x y := by
  refine ⟨⟨h, n, hx⟩, ⟨h, n+1, hy⟩, p.coherent h n x y hx hy, ?_⟩
  intro z yz
  obtain ⟨g, gz⟩ := p.onto _ _ _ _ hy yz
  obtain ⟨w, gw, xw⟩ := p.repair h g n x y z hx hy yz gz
  exact ⟨w, xw, p.coherent g n w z gw gz⟩

theorem reaches {h n x} (hx : p.mark h n x) (j : J) :
    Reach (Elim.Within (c.MaxEdge C) p.image) (pass j) x := by
  obtain ⟨k, le, hit⟩ := p.eventually h n j
  have aux : ∀ d i y, i+d = k → p.mark h i y →
      Reach (Elim.Within (c.MaxEdge C) p.image) (pass j) y := by
    intro d
    induction d with
    | zero =>
      intro i y eq hy
      exact .hit (hit y ((show i = k from eq) ▸ hy))
    | succ d ih =>
      intro i y eq hy
      obtain ⟨z, hz⟩ := p.total h (i+1)
      exact .step (p.edge hy hz) (ih (i+1) z (by omega) hz)
  exact aux (k-n) n x (by omega) hx

theorem retained (r : Nat) {h n x} (hx : p.mark h n x) :
    Elim.Stage c (c.MaxEdge C) pass r x := by
  apply Elim.survive c _ pass (P := p.image) _ r x ⟨h, n, hx⟩
  apply (Elim.supported_iff c _ pass p.image).mpr
  constructor
  · intro a b ha ab
    obtain ⟨g, k, ga⟩ := ha
    obtain ⟨f, fb⟩ := p.onto g k a b ga ab
    exact ⟨f, k, fb⟩
  · rintro y ⟨g, k, gy⟩
    obtain ⟨z, gz⟩ := p.total g (k+1)
    exact ⟨⟨z, p.edge gy gz⟩, p.reaches gy⟩
end Projection

namespace Elim
variable (c : Cells S) (R : S → S → Prop) (pass : J → S → Prop)

def liveCells (P : S → Prop) : Cells (Subtype P) where
  same x y := c.same x.val y.val
  joint x y := c.joint x.val y.val
  eqM := ⟨fun _ => c.eqM.refl _, fun h => c.eqM.symm h, fun h k => c.eqM.trans h k⟩
  eqG := ⟨fun _ => c.eqG.refl _, fun h => c.eqG.symm h, fun h k => c.eqG.trans h k⟩
  refines := fun h => c.refines h

theorem live_reach {P g : S → Prop} {x : S} (r : Reach (Within R P) g x) :
    ∀ hx : P x, Reach (fun a b : Subtype P => R a.val b.val)
      (fun a => g a.val) ⟨x, hx⟩ := by
  induction r with
  | hit a => exact fun _ => .hit a
  | @step x y e _ ih => exact fun _ => .step (y := ⟨y, e.2.1⟩) e.2.2 (ih e.2.1)

/-- Feed a stable set directly to the fair-history construction. -/
def livePaths (lift : c.Lifts R) (jobs : List J) (cover : ∀ j, j ∈ jobs)
    (P : S → Prop) (stable : ∀ x, P x → Prune c R pass P x) :
    Paths (Subtype P) J where
  cells := liveCells c P
  edge x y := R x.val y.val
  pass j x := pass j x.val
  jobs := jobs
  cover := cover
  lift := by
    intro x y z e yz
    obtain ⟨w, xw, wz⟩ := lift e yz
    exact ⟨⟨w, (stable x.val x.property w (c.refines xw)).1⟩, xw, wz⟩
  serial := by
    intro x
    obtain ⟨y, e⟩ := (stable _ x.property _ (c.eqM.refl _)).2.1
    exact ⟨⟨y, e.2.1⟩, e.2.2⟩
  progress := by
    intro x j
    exact live_reach R ((stable _ x.property _ (c.eqM.refl _)).2.2 j) x.property
end Elim

/- Local coding of exact grand-coalition cells using only two extra bit vectors. -/
namespace Coding
variable {I A : Type}

def mix (a b : B → Bool) : B → Bool := fun k => Bool.xor (a k) (b k)

theorem fix_left (a c : B → Bool) : mix a (mix a c) = c := by
  funext k
  dsimp only [mix]
  cases a k <;> cases c k <;> rfl

theorem fix_right (b c : B → Bool) : mix (mix c b) b = c := by
  funext k
  dsimp only [mix]
  cases b k <;> cases c k <;> rfl

structure Sheet (S I A B : Type) where
  left : I
  right : I
  apart : left ≠ right
  act : S → I → A
  color : S → B → Bool
  select : (I → A) → (B → Bool) → B → Bool
  exactColor : ∀ x, select (act x) (color x) = color x
  supported : ∀ x b, ∃ y, act y = act x ∧ color y = select (act x) b
  independent : ∀ f : I → S, ∃ y, ∀ i, act y i = act (f i) i

namespace Sheet
variable (d : Sheet S I A B)

structure Copy where
  node : S
  a : B → Bool
  b : B → Bool
  valid : d.select (d.act node) (mix a b) = d.color node

def SameAct (i : I) (x y : d.Copy) : Prop :=
  d.act x.node i = d.act y.node i ∧
    (i = d.left → x.a = y.a) ∧ (i = d.right → x.b = y.b)

def copyLeft (y : S) (a : B → Bool) : d.Copy :=
  ⟨y, a, mix a (d.color y), by rw [fix_left, d.exactColor]⟩

def copyRight (y : S) (b : B → Bool) : d.Copy :=
  ⟨y, mix (d.color y) b, b, by rw [fix_right, d.exactColor]⟩

theorem onto (y : S) : ∃ x : d.Copy, x.node = y :=
  ⟨d.copyLeft y (fun _ => false), rfl⟩

theorem back_individual [DecidableEq I] (i : I) (x : d.Copy) (y : S)
    (eq : d.act x.node i = d.act y i) :
    ∃ z : d.Copy, z.node = y ∧ d.SameAct i x z := by
  by_cases r : i = d.right
  · exact ⟨d.copyRight y x.b, rfl, eq,
      fun l => False.elim (d.apart (l.symm.trans r)), fun _ => rfl⟩
  · exact ⟨d.copyLeft y x.a, rfl, eq, fun _ => rfl, fun h => False.elim (r h)⟩

theorem independent_copies (f : I → d.Copy) :
    ∃ z : d.Copy, ∀ i, d.SameAct i (f i) z := by
  obtain ⟨x, act⟩ := d.independent (fun i => (f i).node)
  let a := (f d.left).a
  let b := (f d.right).b
  obtain ⟨y, eq, color⟩ := d.supported x (mix a b)
  have ok : d.select (d.act y) (mix a b) = d.color y := by rw [eq, color]
  refine ⟨⟨y, a, b, ok⟩, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_⟩
  · change d.act (f i).node i = d.act y i
    rw [eq]
    exact (act i).symm
  · intro il
    exact congrArg (fun k => (f k).a) il
  · intro ir
    exact congrArg (fun k => (f k).b) ir

theorem joint_forth (x y : d.Copy) (h : ∀ i, d.SameAct i x y) :
    d.act x.node = d.act y.node ∧ d.color x.node = d.color y.node := by
  have act : d.act x.node = d.act y.node := funext (fun i => (h i).1)
  refine ⟨act, ?_⟩
  rw [← x.valid, ← y.valid, act, (h d.left).2.1 rfl, (h d.right).2.2 rfl]

theorem joint_back (x : d.Copy) (y : S) (act : d.act x.node = d.act y)
    (color : d.color x.node = d.color y) :
    ∃ z : d.Copy, z.node = y ∧ ∀ i, d.SameAct i x z := by
  have ok : d.select (d.act y) (mix x.a x.b) = d.color y := by
    rw [← act, ← color, x.valid]
  exact ⟨⟨y, x.a, x.b, ok⟩, rfl, fun i =>
    ⟨congrFun act i, fun _ => rfl, fun _ => rfl⟩⟩
end Sheet

theorem singleton_obstruction :
    ¬ ∃ f : (Unit → Bool) → Bool, ∀ a y, ∃ v, v () = a ∧ f v = y := by
  rintro ⟨f, h⟩
  obtain ⟨v, va, vy⟩ := h false false
  obtain ⟨w, wa, wy⟩ := h false true
  have eq : v = w := funext (fun u => by cases u; exact va.trans wa.symm)
  exact Bool.false_ne_true (vy.symm.trans ((congrArg f eq).trans wy))
end Coding

end Foundations.Agency
