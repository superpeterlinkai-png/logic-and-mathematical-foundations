import Challenge
set_option autoImplicit false
namespace Foundations.TurnOrder
open TraceGame Encoding
variable {k m : Nat}
namespace Challenge

namespace Arena
open Row
variable {r : Nat} {a : Nat → Fin k} {A : Arena k m} {q : Nat}

theorem tip_eq {w n : Nat} (d : edge w n) : tip w (n/w) = n := by
  have h := Nat.div_add_mod n w
  unfold edge at d
  unfold tip
  omega

theorem whole_row {w i q : Nat} (p : 0 < w) : i ≤ tip w q ↔ i/w ≤ q := by
  conv => rhs; rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p,Nat.succ_mul,Nat.mul_comm q w]
  unfold tip
  omega

theorem valid_tip {e u : Stream m} {y z : Stream k}
    (b : Agree y z (tip (2^r) q)) (h : Past e u q)
    (v : A.Valid a r y e (tip (2^r) q)) : A.Valid a r z u (tip (2^r) q) := by
  have eq (i : Nat) (l : i ≤ tip (2^r) q) : y i = z i :=
    funext fun j => propext (b i l j)
  obtain ⟨c,d,ini,localOK,⟨j,jl,t⟩,update⟩ := v
  refine ⟨fun i l k g => (b i l (a k)).symm.trans (c i l k g),d,?_,?_,
    ⟨j,jl,by rw [← eq _ jl]; exact t⟩,?_⟩
  · intro i l
    have bound : i ≤ tip (2^r) q := Nat.le_trans (Nat.le_sub_one_of_lt l) (Nat.le_add_left _ _)
    rw [← eq _ bound]
    exact ini i l
  · intro i l
    rw [← eq i l]
    refine ⟨(localOK i l).1,?_⟩
    intro inner
    have lt : i < tip (2^r) q := Nat.lt_of_le_of_ne l fun u => inner (u.symm ▸ d)
    rw [← eq (i+1) lt]
    exact (localOK i l).2 inner
  · intro i l
    have earlier : i / (2^r) < q := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm q (2^r)]
      have p := Nat.two_pow_pos r
      unfold tip at l
      omega
    have action : e (i / (2^r)) = u (i / (2^r)) :=
      funext fun j => propext (h _ earlier j)
    rw [← action,← eq i (Nat.le_trans (Nat.le_add_right _ _) l),← eq _ l]
    exact update i l

theorem rows_agree {τ : Stream m → Stream k} {e u : Stream m}
    (s : StrictRows (2^r) τ) (h : Past e u q) : Agree (τ e) (τ u) (tip (2^r) q) :=
  fun i b => s _ _ i fun j l => h j
    (Nat.lt_of_lt_of_le l ((whole_row (Nat.two_pow_pos r)).mp b))

theorem bounded_rows {τ : Stream m → Stream k} (s : StrictRows (2^r) τ)
    (win : ∀ e, ∃ n, A.Valid a r (τ e) e n) :
    ∃ N, ∀ e, ∃ t, t ≤ N ∧ A.Valid a r (τ e) e (tip (2^r) t) := by
  apply Play.finite_cover (fun e t => A.Valid a r (τ e) e (tip (2^r) t))
  · intro e w i b
    have h : Past e w i := fun _ l => b _ (Nat.le_of_lt l)
    exact valid_tip (rows_agree s h) h
  · intro u
    obtain ⟨n,p⟩ := win u
    exact ⟨n/2^r,by rw [tip_eq p.2.1]; exact p⟩

/-- A finite alternating certificate. Only the first q+1 rows of y and
    the first q replies of u matter. Each successor extends those rows. -/
inductive Certificate (B : Arena k m) (addr : Nat → Fin k) (width : Nat) :
    Nat → Stream k → Stream m → Prop where
  | done {t y u} : B.Valid addr width y u (tip (2^width) t) →
      Certificate B addr width t y u
  | branch {t y u} (child : (Fin m → Prop) → Stream k)
      (share : ∀ b, Agree y (child b) (tip (2^width) t))
      (sub : ∀ b, Certificate B addr width (t+1) (child b) (Play.put t u b)) :
      Certificate B addr width t y u

theorem certificate_of_bound {τ : Stream m → Stream k} (s : StrictRows (2^r) τ)
    (d : Nat) (u : Stream m)
    (bound : ∀ w, Past w u q → ∃ j, q ≤ j ∧ j ≤ q+d ∧ A.Valid a r (τ w) w (tip (2^r) j)) :
    A.Certificate a r q (τ u) u := by
  induction d generalizing q u with
  | zero =>
    obtain ⟨j,l,h,p⟩ := bound u (fun _ _ _ => Iff.rfl)
    have eq : j = q := by omega
    subst j
    exact .done p
  | succ d ih =>
    by_cases hit : A.Valid a r (τ u) u (tip (2^r) q)
    · exact .done hit
    · refine .branch (fun b => τ (Play.put q u b)) ?_ ?_
      · intro b
        apply rows_agree s
        intro i l j
        simp only [Play.put,if_neg (Nat.ne_of_lt l)]
      · intro b
        apply ih
        intro w hw
        have h : Past w u q := by
          intro i l j
          have t := hw i (Nat.lt_succ_of_lt l) j
          simpa only [Play.put,if_neg (Nat.ne_of_lt l)] using t
        obtain ⟨j,l,mx,p⟩ := bound w h
        have ne : j ≠ q := by
          intro eq
          subst j
          exact hit (valid_tip (rows_agree s h) h p)
        exact ⟨j,by omega,by omega,p⟩

theorem strategy_of_certificate {y : Stream k} {u : Stream m} (cert : A.Certificate a r q y u) :
    ∃ τ : Stream m → Stream k, StrictRows (2^r) τ ∧
      (∀ w, Agree y (τ w) (tip (2^r) q)) ∧
      ∀ w, Past w u q → ∃ n, A.Valid a r (τ w) w n := by
  induction cert with
  | @done t y u p =>
    exact ⟨fun _ => y,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,
      fun _ h => ⟨_,valid_tip (fun _ _ _ => Iff.rfl) (fun i l j => (h i l j).symm) p⟩⟩
  | @branch t y u child share _sub ih =>
    let τ := fun b => Classical.choose (ih b)
    have spec (b) : StrictRows (2^r) (τ b) ∧
        (∀ w, Agree (child b) (τ b w) (tip (2^r) (t+1))) ∧
        ∀ w, Past w (Play.put t u b) (t+1) → ∃ n, A.Valid a r (τ b w) w n :=
      Classical.choose_spec (ih b)
    have agreed (w : Stream m) : Agree y (τ (w t) w) (tip (2^r) t) := by
      intro i l j
      have g := (whole_row (Nat.two_pow_pos r)).mp l
      have b := (whole_row (Nat.two_pow_pos r)).mpr (Nat.le_succ_of_le g)
      exact (share (w t) i l j).trans ((spec (w t)).2.1 w i b j)
    refine ⟨fun w => τ (w t) w,?_,agreed,fun w b => (spec _).2.2 w (Play.past_put b)⟩
    intro w z i p j
    by_cases b : t < i/2^r
    · have eq : w t = z t := funext fun a => propext (p t b a)
      change τ (w t) w i j ↔ τ (z t) z i j
      rw [eq]
      exact (spec _).1 _ _ _ p _
    · have h := (whole_row (Nat.two_pow_pos r)).mpr (Nat.le_of_not_gt b)
      exact (agreed w i h j).symm.trans (agreed z i h j)

theorem certificate_iff : A.Wins a r ↔ ∃ y, A.Certificate a r 0 y (Play.blank m) := by
  constructor
  · rintro ⟨τ,s,h⟩
    obtain ⟨d,b⟩ := bounded_rows s h
    refine ⟨_,certificate_of_bound s d (Play.blank m) ?_⟩
    intro w _
    obtain ⟨j,l,p⟩ := b w
    exact ⟨j,Nat.zero_le _,by omega,p⟩
  · rintro ⟨y,cert⟩
    obtain ⟨τ,s,_,h⟩ := strategy_of_certificate cert
    exact ⟨τ,s,fun e => h e fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

end Arena

namespace Grid
open Row

abbrev Line (k r : Nat) := Fin (2^r) → Fin k → Prop
abbrev Table (k r : Nat) := Nat → Line k r

def col (r i : Nat) : Fin (2^r) := ⟨i%2^r,Nat.mod_lt _ (Nat.two_pow_pos r)⟩
def pos {r : Nat} (q : Nat) (j : Fin (2^r)) := 2^r*q+j.val
def view (r : Nat) (y : Stream k) : Table k r := fun q j => y (pos q j)
def flatten {r : Nat} (u : Table k r) : Stream k := fun i => u (i/2^r) (col r i)

variable {r : Nat}
theorem row_pos (q : Nat) (j : Fin (2^r)) : pos q j / 2^r = q := by
  rw [pos,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt j.isLt,Nat.add_zero]

theorem col_pos (q : Nat) (j : Fin (2^r)) : pos q j % 2^r = j.val := by
  rw [pos,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem pos_col (r i : Nat) : pos (i/2^r) (col r i) = i :=
  Nat.div_add_mod i (2^r)

theorem pos_next (q : Nat) (j : Fin (2^r)) : pos (q+1) j = pos q j + 2^r := by
  unfold pos
  rw [Nat.mul_succ,Nat.add_right_comm]

theorem view_flatten (u : Table k r) : view r (flatten u) = u := by
  funext q j
  have eq : col r (pos q j) = j := Fin.ext (col_pos q j)
  simp only [view,flatten,row_pos,eq]

theorem pos_bound {q t : Nat} (l : t ≤ q) (j : Fin (2^r)) : pos t j ≤ tip (2^r) q := by
  rw [Arena.whole_row (Nat.two_pow_pos _),row_pos]
  exact l

theorem pos_zero (j : Fin (2^r)) : pos 0 j = j.val := by simp [pos]

theorem in_row (q : Nat) (j : Fin (2^r)) (h : j.val+1 < 2^r) :
    ¬edge (2^r) (pos q j) := by
  rw [edge,col_pos]
  exact Nat.ne_of_lt h

theorem same_bits (q : Nat) (j : Fin (2^r)) :
    ∀ b, b < r → (Binary.bit (pos q j) b ↔ Binary.bit j.val b) :=
  (Binary.same_iff _ _ _).mpr ((col_pos q j).trans (Nat.mod_eq_of_lt j.isLt).symm)

def CausalRows (τ : Stream m → Table k r) :=
  ∀ e u q, Past e u q → τ e q = τ u q

theorem view_causal {τ : Stream m → Stream k} (s : StrictRows (2^r) τ) :
    CausalRows (fun e => view r (τ e)) := by
  intro e u q h
  funext j b
  exact propext (s e u (pos q j) (by rw [row_pos]; exact h) b)

theorem flatten_causal {τ : Stream m → Table k r} (s : CausalRows τ) :
    StrictRows (2^r) (fun e => flatten (τ e)) := by
  intro e u i h b
  simp only [flatten,s e u _ h]

end Grid

namespace Arena
open Row Grid

variable (A : Arena k m) (a : Nat → Fin k) {r : Nat}

def Initial (l : Line k r) := ∀ j, A.initial.eval (l j)

def Legal (l : Line k r) :=
  ∀ j, (∀ b, b < r → (l j (a b) ↔ Binary.bit j.val b)) ∧ A.cell.eval (l j) ∧
    ∀ j' : Fin (2^r), j'.val = j.val+1 → A.across.eval (join (l j) (l j'))

def Move (x z : Line k r) (u : Fin m → Prop) :=
  ∀ j, A.update.eval (join (x j) (join (z j) u))

def Goal (l : Line k r) := ∃ j, A.target.eval (l j)

def Path (y : Table k r) (e : Stream m) (q : Nat) :=
  (∀ t, t ≤ q → A.Legal a (y t)) ∧
  (∀ t, t < q → A.Move (y t) (y (t+1)) (e t)) ∧ A.Goal (y q)

variable {A a} {q : Nat} {y : Stream k} {e : Stream m}

theorem matrix_of_valid (v : A.Valid a r y e (tip (2^r) q)) :
    A.Initial (view r y 0) ∧ ∃ h, h ≤ q ∧ A.Path a (view r y) e h := by
  obtain ⟨c,_,ini,l,⟨i,b,t⟩,u⟩ := v
  have bnd := (whole_row (Nat.two_pow_pos r)).mp b
  refine ⟨?_,i/2^r,bnd,?_,?_,?_⟩
  · intro j
    rw [view,pos_zero]
    exact ini j.val j.isLt
  · intro s h j
    have g := pos_bound (Nat.le_trans h bnd) j
    refine ⟨fun z p => (c _ g z p).trans (same_bits s j z p),(l _ g).1,?_⟩
    intro j' eq
    have d : j.val+1 < 2^r := eq ▸ j'.isLt
    have f : pos s j' = pos s j + 1 := by rw [pos,eq,pos,Nat.add_assoc]
    unfold view
    rw [f]
    exact (l _ g).2 (in_row _ _ d)
  · intro s h j
    have g := pos_bound (Nat.le_trans h bnd) j
    rw [pos_next] at g
    have p := u _ g
    rw [row_pos] at p
    unfold view
    rw [pos_next]
    exact p
  · refine ⟨col r i,?_⟩
    rw [view,pos_col]
    exact t

theorem valid_of_matrix (ini : A.Initial (view r y 0)) (p : A.Path a (view r y) e q) :
    A.Valid a r y e (tip (2^r) q) := by
  obtain ⟨l,u,⟨j,t⟩⟩ := p
  refine ⟨?_,tip_edge (Nat.two_pow_pos _) _,?_,?_,⟨pos q j,pos_bound (Nat.le_refl _) _,t⟩,?_⟩
  · intro i b z h
    have g := l _ ((whole_row (Nat.two_pow_pos r)).mp b) (col r i)
    have m := (same_bits (i/2^r) (col r i) z h)
    rw [pos_col] at m
    have d := g.1 z h
    rw [view,pos_col] at d
    exact d.trans m.symm
  · intro i b
    have d := ini ⟨i,b⟩
    rw [view,pos_zero] at d
    exact d
  · intro i b
    have g := l _ ((whole_row (Nat.two_pow_pos r)).mp b) (col r i)
    have d := g.2.1
    rw [view,pos_col] at d
    refine ⟨d,?_⟩
    intro h
    have lt : (col r i).val+1 < 2^r := by
      have ne : (col r i).val+1 ≠ 2^r := h
      exact Nat.lt_of_le_of_ne (col r i).isLt ne
    have v := g.2.2 ⟨_,lt⟩ rfl
    have eq : pos (i/2^r) (⟨_,lt⟩ : Fin (2^r)) = i+1 := by
      change 2^r*(i/2^r)+((col r i).val+1) = i+1
      rw [← Nat.add_assoc]
      exact congrArg Nat.succ (pos_col r i)
    unfold view at v
    rw [pos_col,eq] at v
    exact v
  · intro i b
    have h : pos (i/2^r+1) (col r i) ≤ tip (2^r) q := by rw [pos_next,pos_col]; exact b
    rw [Arena.whole_row (Nat.two_pow_pos _),row_pos] at h
    have d := u _ h (col r i)
    unfold view at d
    rw [pos_next,pos_col] at d
    exact d


theorem path_iff :
    A.Wins a r ↔
      ∃ τ : Stream m → Table k r, CausalRows τ ∧ ∃ N,
        ∀ u, A.Initial (τ u 0) ∧ ∃ t, t ≤ N ∧ A.Path a (τ u) u t := by
  constructor
  · rintro ⟨τ,s,p⟩
    obtain ⟨N,g⟩ := bounded_rows s p
    refine ⟨_,view_causal s,N,?_⟩
    intro u
    obtain ⟨t,l,v⟩ := g u
    obtain ⟨ini,h,d,z⟩ := matrix_of_valid v
    exact ⟨ini,h,Nat.le_trans d l,z⟩
  · rintro ⟨τ,s,_,g⟩
    refine ⟨_,flatten_causal s,?_⟩
    intro u
    obtain ⟨ini,h,_,z⟩ := g u
    refine ⟨tip (2^r) h,valid_of_matrix ?_ ?_⟩
    · rw [view_flatten]
      exact ini
    · rw [view_flatten]
      exact z

theorem path_zero {z : Line k r} (l : A.Legal a z) (p : A.Goal z) :
    A.Path a (fun _ => z) e 0 :=
  ⟨fun _ _ => l,fun _ h => False.elim (Nat.not_lt_zero _ h),p⟩

theorem path_succ {T : Table k r} :
    A.Path a T e (q+1) ↔ A.Legal a (T 0) ∧ A.Move (T 0) (T 1) (e 0) ∧
      A.Path a (fun i => T (i+1)) (dropFirst e) q := by
  constructor
  · rintro ⟨l,b,g⟩
    exact ⟨l 0 (Nat.zero_le _),b 0 (Nat.zero_lt_succ _),
      fun i h => l _ (Nat.succ_le_succ h),fun i h => b _ (Nat.succ_lt_succ h),g⟩
  · rintro ⟨i,d,l,b,g⟩
    refine ⟨?_,?_,g⟩
    · intro t h
      cases t with
      | zero => exact i
      | succ t => exact l t (Nat.le_of_succ_le_succ h)
    · intro t h
      cases t with
      | zero => exact d
      | succ t => exact b t (Nat.lt_of_succ_lt_succ h)

end Arena

/-- The existential player names a choice, then a universal move determines
    the successor. Ordinary alternating states ignore one of the two inputs.
    Acceptance is inductive reachability, including immediate acceptance. -/
structure Machine (S : Type) (d m : Nat) where
  start : S
  final : S → Prop
  step : S → (Fin d → Prop) → (Fin m → Prop) → S

namespace Machine
variable {S : Type} {d : Nat}

inductive Accept (M : Machine S d m) : S → Prop where
  | stop {s} : M.final s → Accept M s
  | step {s} (b : Fin d → Prop) :
      (∀ u, Accept M (M.step s b u)) → Accept M s

end Machine

open Grid
variable {S : Type} {d r : Nat}

/-- The obligations only concern one row or a pair of rows. There is no
    assumption about strategies, accepting computation trees or winners. -/
structure Presentation (M : Machine S d m) (D : Input k m r) where
  state : Line k r → S
  action : Line k r → Fin d → Prop
  write : S → (Fin d → Prop) → Line k r
  legal : ∀ s b, D.arena.Legal D.index (write s b)
  decode : ∀ s b, state (write s b) = s
  act : ∀ s b, action (write s b) = b
  initial : ∀ z, D.arena.Legal D.index z →
    (D.arena.Initial z ↔ state z = M.start)
  goal : ∀ z, D.arena.Legal D.index z →
    (D.arena.Goal z ↔ M.final (state z))
  move : ∀ x z u, D.arena.Legal D.index x → D.arena.Legal D.index z →
    (D.arena.Move x z u ↔ state z = M.step (state x) (action x) u)

namespace Presentation
variable {M : Machine S d m} {D : Input k m r} (E : Presentation M D)

def Solves (s : S) (N : Nat) :=
  ∃ τ : Stream m → Table k r, CausalRows τ ∧ ∀ u, E.state (τ u 0) = s ∧
    ∃ q, q ≤ N ∧ D.arena.Path D.index (τ u) u q

theorem solves_start : (∃ N, E.Solves M.start N) ↔ D.Wins := by
  rw [Input.Wins,Arena.path_iff]
  constructor
  · rintro ⟨N,τ,b,q⟩
    refine ⟨τ,b,N,?_⟩
    intro u
    obtain ⟨eq,n,l,z⟩ := q u
    exact ⟨(E.initial _ (z.1 0 (Nat.zero_le _))).mpr eq,n,l,z⟩
  · rintro ⟨τ,b,N,q⟩
    refine ⟨N,τ,b,?_⟩
    intro u
    obtain ⟨ini,n,l,z⟩ := q u
    exact ⟨(E.initial _ (z.1 0 (Nat.zero_le _))).mp ini,n,l,z⟩

def push (z : Line k r) (τ : (Fin m → Prop) → Stream m → Table k r)
    (u : Stream m) : Table k r
  | 0 => z
  | i+1 => τ (u 0) (dropFirst u) i

theorem push_causal (z : Line k r) {τ : (Fin m → Prop) → Stream m → Table k r}
    (h : ∀ b, CausalRows (τ b)) : CausalRows (push z τ) := by
  intro u w q p
  cases q with
  | zero => rfl
  | succ q =>
    have eq : u 0 = w 0 := funext fun j => propext (p 0 (Nat.zero_lt_succ _) j)
    rw [push,push,eq]
    exact h _ _ _ _ fun _ l => p _ (Nat.succ_lt_succ l)

theorem solves_of_accept {s : S} (p : M.Accept s) : ∃ N, E.Solves s N := by
  induction p with
  | @stop s g =>
    let b : Fin d → Prop := fun _ => False
    let z := E.write s b
    have goal : D.arena.Goal z := (E.goal z (E.legal s b)).mpr (by
      rw [show E.state z = s from E.decode s b]
      exact g)
    exact ⟨0,fun _ _ => z,fun _ _ _ _ => rfl,fun _ =>
      ⟨E.decode s b,0,Nat.le_refl _,Arena.path_zero (E.legal s b) goal⟩⟩
  | @step s b _ ih =>
    let z := E.write s b
    let N := fun u => Classical.choose (ih u)
    have win (u) : E.Solves (M.step s b u) (N u) := Classical.choose_spec (ih u)
    let τ := fun u => Classical.choose (win u)
    have ok (u) : CausalRows (τ u) ∧ ∀ w, E.state (τ u w 0) = M.step s b u ∧
        ∃ q, q ≤ N u ∧ D.arena.Path D.index (τ u w) w q :=
      Classical.choose_spec (win u)
    obtain ⟨B,h⟩ := Play.vector_bound N
    refine ⟨B+1,push z τ,push_causal z (fun u => (ok u).1),?_⟩
    intro u
    obtain ⟨eq,q,l,p⟩ := (ok (u 0)).2 (dropFirst u)
    refine ⟨E.decode s b,q+1,Nat.succ_le_succ (Nat.le_trans l (h _)),Arena.path_succ.mpr ?_⟩
    refine ⟨E.legal s b,?_,p⟩
    apply (E.move _ _ _ (E.legal s b) (p.1 _ (Nat.zero_le _))).mpr
    rw [E.decode,E.act]
    exact eq

def descend (τ : Stream m → Table k r) (b : Fin m → Prop) (u : Stream m) : Table k r :=
  fun i => τ (prepend b u) (i+1)

theorem descend_causal {τ : Stream m → Table k r} (p : CausalRows τ) (b : Fin m → Prop) :
    CausalRows (descend τ b) := by
  intro e u q h
  apply p
  intro j l
  cases j with
  | zero => exact fun _ => Iff.rfl
  | succ j => exact h j (Nat.lt_of_succ_lt_succ l)

theorem accept_of_solves {N : Nat} {s : S} (w : E.Solves s N) : M.Accept s := by
  induction N generalizing s with
  | zero =>
    obtain ⟨τ,_,g⟩ := w
    obtain ⟨eq,q,l,p⟩ := g (Play.blank m)
    have z : q = 0 := Nat.eq_zero_of_le_zero l
    subst q
    exact .stop (eq ▸ (E.goal _ (p.1 _ (Nat.le_refl _))).mp p.2.2)
  | succ N ih =>
    obtain ⟨τ,c,g⟩ := w
    by_cases done : M.final s
    · exact .stop done
    let b := E.action (τ (Play.blank m) 0)
    apply Machine.Accept.step b
    intro u
    apply ih
    refine ⟨descend τ u,descend_causal c u,?_⟩
    intro e
    obtain ⟨eq,q,l,p⟩ := g (prepend u e)
    cases q with
    | zero =>
      exact False.elim (done (eq ▸ (E.goal _ (p.1 _ (Nat.le_refl _))).mp p.2.2))
    | succ q =>
      obtain ⟨l0,d,p⟩ := Arena.path_succ.mp p
      have move := (E.move _ _ _ l0 (p.1 0 (Nat.zero_le _))).mp d
      have initial : τ (prepend u e) 0 = τ (Play.blank m) 0 :=
        c _ _ 0 fun _ h => False.elim (Nat.not_lt_zero _ h)
      rw [eq,initial] at move
      exact ⟨move,q,Nat.le_of_succ_le_succ l,p⟩

theorem accept_iff : M.Accept M.start ↔ D.Wins := by
  rw [← E.solves_start]
  exact ⟨E.solves_of_accept,fun ⟨_,w⟩ => E.accept_of_solves w⟩


theorem complement {I : Type} [DecidableEq I] [Tableau.Enum I] (agent : I) :
    M.Accept M.start ↔ ¬Tableau.Sat (embed I D.target) :=
  E.accept_iff.trans (D.complement agent)

theorem certificate :
    M.Accept M.start ↔
      ∃ y, D.arena.Certificate D.index r 0 y (Play.blank m) :=
  E.accept_iff.trans Arena.certificate_iff

end Presentation

/-- Two available transitions at each ordinary alternating state.
    Setting both transitions equal implements a deterministic state. -/
structure Alternating (S : Type) where
  start : S
  final : S → Prop
  universal : S → Bool
  next : S → Bool → S

namespace Alternating
variable (T : Alternating S)

inductive Accept : S → Prop where
  | done {s} : T.final s → Accept s
  | someBranch {s} : T.universal s = false → (b : Bool) → Accept (T.next s b) → Accept s
  | bothBranches {s} : T.universal s = true → (∀ b, Accept (T.next s b)) → Accept s

open Classical in
noncomputable def bit (a : Fin 1 → Prop) : Bool := if a 0 then true else false

def choose (b : Bool) : Fin 1 → Prop := fun _ => b = true

theorem bit_choose (b : Bool) : bit (choose b) = b := by
  cases b <;> simp [bit,choose]

noncomputable def machine : Machine S 1 1 where
  start := T.start
  final := T.final
  step := fun s d u => T.next s (if T.universal s then bit u else bit d)

theorem accept_iff (s : S) : T.Accept s ↔ T.machine.Accept s := by
  constructor
  · intro p
    induction p with
    | done g => exact .stop g
    | someBranch h b _ ih =>
      apply Machine.Accept.step (choose b)
      intro u
      simpa only [machine,h,Bool.false_eq_true,if_false,bit_choose] using ih
    | bothBranches h _ ih =>
      apply Machine.Accept.step (choose false)
      intro u
      simpa only [machine,h,if_true] using ih (bit u)
  · intro p
    induction p with
    | stop g => exact .done g
    | @step s d _ ih =>
      cases h : T.universal s with
      | false =>
        apply Accept.someBranch h (bit d)
        simpa only [machine,h,Bool.false_eq_true,if_false] using ih (choose false)
      | true =>
        apply Accept.bothBranches h
        intro b
        simpa only [machine,h,if_true,bit_choose] using ih (choose b)

theorem rows {D : Input k 1 r} (E : Presentation T.machine D) :
    T.Accept T.start ↔ D.Wins :=
  (T.accept_iff _).trans E.accept_iff

theorem lower {D : Input k 1 r} (E : Presentation T.machine D)
    {I : Type} [DecidableEq I] [Tableau.Enum I] (agent : I) :
    T.Accept T.start ↔ ¬ Tableau.Sat (embed I D.target) :=
  (T.rows E).trans (D.complement agent)

end Alternating


namespace Head
variable {w : Nat} {head seen : Fin w → Prop}

/-- seen i records whether a head occurs strictly to the left of i. -/
def before (head : Fin w → Prop) (i : Fin w) := ∃ j, j.val < i.val ∧ head j

structure Scan (head seen : Fin w → Prop) : Prop where
  first : ∀ i, i.val = 0 → ¬ seen i
  step : ∀ i j, j.val = i.val+1 → (seen j ↔ seen i ∨ head i)
  fresh : ∀ i, head i → ¬ seen i
  final : ∀ i, i.val+1 = w → seen i ∨ head i

def Unique (head : Fin w → Prop) := ∃ i, head i ∧ ∀ j, head j → j = i

theorem before_step (head : Fin w → Prop) (i j : Fin w) (e : j.val = i.val+1) :
    before head j ↔ before head i ∨ head i := by
  constructor
  · rintro ⟨b,h,p⟩
    by_cases l : b.val < i.val
    · exact .inl ⟨b,l,p⟩
    · have eq : b = i := Fin.ext (by omega)
      exact .inr (eq ▸ p)
  · rintro (⟨b,l,p⟩ | p)
    · exact ⟨b,by omega,p⟩
    · exact ⟨i,by omega,p⟩

theorem scan_correct (s : Scan head seen) (i : Fin w) : seen i ↔ before head i := by
  obtain ⟨n,b⟩ := i
  induction n with
  | zero =>
    exact iff_of_false (s.first _ rfl) (fun ⟨_,l,_⟩ => Nat.not_lt_zero _ l)
  | succ n ih =>
    let j : Fin w := ⟨n,Nat.lt_of_succ_lt b⟩
    rw [s.step j ⟨n+1,b⟩ rfl,before_step head j ⟨n+1,b⟩ rfl]
    exact or_congr (ih _) Iff.rfl

theorem scan_unique (p : 0 < w) (s : Scan head seen) : Unique head := by
  let j : Fin w := ⟨w-1,by omega⟩
  have e : j.val+1 = w := Nat.sub_add_cancel p
  have ex : ∃ i, head i := by
    cases s.final j e with
    | inl h =>
      obtain ⟨i,_,b⟩ := (scan_correct s j).mp h
      exact ⟨i,b⟩
    | inr b => exact ⟨j,b⟩
  obtain ⟨i,b⟩ := ex
  refine ⟨i,b,?_⟩
  intro t g
  have l : ¬t.val < i.val := fun h => s.fresh i b ((scan_correct s i).mpr ⟨t,h,g⟩)
  have u : ¬i.val < t.val := fun h => s.fresh t g ((scan_correct s t).mpr ⟨i,h,b⟩)
  exact Fin.ext (by omega)

theorem unique_scan (u : Unique head) : Scan head (before head) := by
  obtain ⟨i,b,h⟩ := u
  refine ⟨?_,before_step head,?_,?_⟩
  · rintro j e ⟨t,l,_⟩
    omega
  · rintro j g ⟨t,l,p⟩
    rw [h t p,h j g] at l
    exact Nat.lt_irrefl _ l
  · intro j e
    by_cases l : i.val < j.val
    · exact .inl ⟨i,l,b⟩
    · have eq : i = j := Fin.ext (by omega)
      exact .inr (eq ▸ b)

theorem scan_iff (p : 0 < w) : (∃ bits, Scan head bits) ↔ Unique head :=
  ⟨fun ⟨_,s⟩ => scan_unique p s,fun u => ⟨_,unique_scan u⟩⟩

/-- Equality on adjacent cells forces one common branch choice. -/
theorem shared {α : Type} (d : Fin w → α)
    (adj : ∀ i j, j.val = i.val+1 → d i = d j) (p : 0 < w) (i : Fin w) :
    d i = d ⟨0,p⟩ := by
  obtain ⟨n,b⟩ := i
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin w := ⟨n,Nat.lt_of_succ_lt b⟩
    exact (adj j ⟨n+1,b⟩ rfl).symm.trans (ih _)

end Head

end Challenge
end Foundations.TurnOrder
