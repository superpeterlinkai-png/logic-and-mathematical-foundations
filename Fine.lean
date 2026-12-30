import Canonical
import Tableau

/- Embed the old one-agent calculus into the two-agent language without
   identifying its individual and joint symbols. -/
set_option autoImplicit false
namespace Foundations.Fine

open Singleton Repair Repair.Pair

def keepMode : Rel → Pair.Mode
  | .box => .box
  | .one => .stit false
  | .joint => .grand
  | .ought => .ought false

def keep : F → Agency.Formula Bool
  | .atom p => .atom p
  | .neg a => .neg (keep a)
  | .meet a b => .both (keep a) (keep b)
  | .app .next a => .next (keep a)
  | .app (.modal r) a => .modal (keepMode r) (keep a)
  | .untilF a b => .untilF (keep a) (keep b)

def forgetMode : Pair.Mode → Rel
  | .box => .box
  | .stit false => .one
  | .stit true => .box
  | .grand => .joint
  | .ought false => .ought
  | .ought true => .box

def forget : Agency.Formula Bool → F
  | .atom p => .atom p
  | .neg a => .neg (forget a)
  | .both a b => .meet (forget a) (forget b)
  | .next a => X (forget a)
  | .modal m a => atR (forgetMode m) (forget a)
  | .untilF a b => .untilF (forget a) (forget b)

theorem retract (a : F) : forget (keep a) = a := by
  induction a with
  | app m a ih =>
    cases m with
    | next => rw [keep,forget,ih]; rfl
    | modal m => rw [keep,forget,ih]; cases m <;> rfl
  | _ => simp only [forget,keep, *]

theorem keep_erase (a : F) : keep (erase a) = Pair.up a := by
  induction a with
  | app m a ih =>
    cases m with
    | next => simp only [erase,reduceOp,keep,Pair.up,ih]
    | modal r => simp only [erase,reduceOp,keep,Pair.up,ih]; cases r <;> rfl
  | _ => simp only [erase,keep,Pair.up, *]

theorem keep_size (a : F) :
    (Tableau.parts (keep a)).length = (Canonical.sub a).length := by
  induction a with
  | app m a ih => cases m <;>
      simp only [keep,Tableau.parts,Canonical.sub,List.length_cons,ih]
  | atom _ => rfl
  | _ => simp only [keep,Tableau.parts,Canonical.sub,List.length_cons,List.length_append, *]

/- Syntactic conservativity for the larger fragment including joint. -/
theorem keep_s5 {m : Rel} (hm : m ≠ .ought) : s5 (keepMode m) := by
  cases m <;> first | exact True.intro | contradiction

theorem forget_s5 {m : Pair.Mode} (hm : s5 m) : forgetMode m ≠ .ought := by
  cases m with
  | ought _ => exact False.elim hm
  | stit i => cases i <;> intro h <;> contradiction
  | _ => intro h; contradiction

theorem proof_keep {a : F} (p : Provable a) : Theorem2 (keep a) := by
  induction p with
  | pc _ h =>
    exact .pc _ fun v n j => h (fun b => v (keep b)) (fun _ => n _) (fun _ _ => j _ _)
  | dist m a b => cases m with
    | modal r => exact .dist (keepMode r) (keep a) (keep b)
    | next => exact .nextK _ _
  | refl _ h _ => exact .refl _ (keep_s5 h) _
  | four _ h _ => exact .four _ (keep_s5 h) _
  | five _ h _ => exact .five _ (keep_s5 h) _
  | a1 _ => exact .a1 false _
  | a2 _ => exact self _
  | a3 _ => exact first_joint _
  | a4 _ => exact .a4 _
  | a5 _ => exact .a5 false _
  | a6 _ => exact .a6 false _
  | a7 _ => exact .a7 false _
  | a8 _ => exact .a8 false _
  | xfunc _ => exact .xfunc _
  | ufix _ _ => exact .ufix _ _
  | uind b _ ih => exact .uind (keep b) ih
  | mp _ _ p q => exact .mp p q
  | nec m _ p => cases m with
    | modal r => exact .nec (keepMode r) p
    | next => exact .necX p

theorem joint_back_proof (a b : F) :
    Provable (arr (.meet (atR .one a) (atR .box b)) (atR .joint (.meet a b))) := by
  apply original.all
  intro w
  rw [w.imp]
  exact fun h => w.mp (w.mp h (w.proof (reduced_joint a b))) (w.proof (.a3 _))

theorem proof_forget {a : Pair.Form} (p : Theorem2 a) : Provable (forget a) := by
  induction p with
  | pc _ h =>
    exact .pc _ fun v n j => h (fun b => v (forget b)) (fun _ => n _) (fun _ _ => j _ _)
  | dist m a b => exact .dist (.modal (forgetMode m)) (forget a) (forget b)
  | nextK a b => exact .dist .next (forget a) (forget b)
  | refl _ h _ => exact .refl _ (forget_s5 h) _
  | four _ h _ => exact .four _ (forget_s5 h) _
  | five _ h _ => exact .five _ (forget_s5 h) _
  | a1 i _ => cases i with
    | false => exact .a1 _
    | true => exact identity_arrow _
  | a2 _ _ => exact reduced_independence _ _
  | a3 _ _ => exact joint_back_proof _ _
  | a4 _ => exact .a4 _
  | a5 i _ => cases i with
    | false => exact .a5 _
    | true => exact identity_arrow _
  | a6 i _ => cases i with
    | false => exact .a6 _
    | true => exact reduced_serial _
  | a7 i _ => cases i with
    | false => exact .a7 _
    | true => exact .four .box (by intro e; contradiction) _
  | a8 i _ => cases i with
    | false => exact .a8 _
    | true => exact .four .box (by intro e; contradiction) _
  | xfunc _ => exact .xfunc _
  | ufix _ _ => exact .ufix _ _
  | uind b _ ih => exact .uind (forget b) ih
  | mp _ _ p q => exact .mp p q
  | nec m _ p => exact .nec (.modal (forgetMode m)) p
  | necX _ p => exact .nec .next p

theorem proof_iff (a : F) : Provable a ↔ Theorem2 (keep a) := by
  refine ⟨proof_keep,fun h => ?_⟩
  have p := proof_forget h
  rw [retract] at p
  exact p

/- Reduct of a pointed model. Intersect both personal relations before
   forgetting the second agent. -/
variable {H : Type}

def dropAgent (M : Tableau.Model Bool H) (point : H) : Auxiliary H where
  inhabited := ⟨point⟩
  r m t := M.Rel t (keepMode m)
  eqv := by
    intro m hm t
    cases m with
    | box => exact M.frame.boxEq t
    | one => exact M.frame.actEq false t
    | joint =>
      exact ⟨fun _ i => (M.frame.actEq i t).refl _,
        fun p i => (M.frame.actEq i t).symm (p i),
        fun p q i => (M.frame.actEq i t).trans (p i) (q i)⟩
    | ought => contradiction
  d1 := M.frame.d1 false
  d2 := fun t _ k p => ⟨k,p,(M.frame.actEq false t).refl k⟩
  d3sub := fun _ _ _ p => p false
  d4 := M.frame.d4
  d5 := M.frame.d5 false
  d6 := M.frame.d6 false
  d7 := M.frame.d7 false
  d8 := M.frame.d8 false

theorem drop_truth (M : Tableau.Model Bool H) (point : H) (a : F) (h : H) (t : Nat) :
    M.Holds (keep a) h t ↔ eval (dropAgent M point) M.atom a t h := by
  induction a generalizing t h with
  | app m _ ih =>
    cases m with
    | next => exact ih _ _
    | modal _ =>
      exact ⟨fun p k e => (ih k t).mp (p k e),fun p k e => (ih k t).mpr (p k e)⟩
  | _ => simp_all only [keep,Tableau.Model.Holds,Agency.Until,eval]


/- A cover for any auxiliary frame. A label at time t picks a joint cell
   separately within each personal cell. -/
namespace Cover

variable (s : Auxiliary H)

theorem eqR (t : Nat) : Equivalence (s.r .box t) := s.eqv _ (by intro h; contradiction) t
theorem eqE (t : Nat) : Equivalence (s.r .one t) := s.eqv _ (by intro h; contradiction) t
theorem eqJ (t : Nat) : Equivalence (s.r .joint t) := s.eqv _ (by intro h; contradiction) t

theorem memory : Recall.Memory (s.r .box) :=
  ⟨eqR s,fun t h k p => s.d1 t h k (s.d3sub t h k (s.d4 t h k p))⟩

theorem earlier {h k : H} {t u : Nat} (r : s.r .box t h k) (l : u < t) :
    s.r .joint u h k :=
  s.d4 u h k (Recall.past (memory s) (u+1) t h k l r)

open Classical in
noncomputable def pick (P : H → Prop) (p : ∃ y, P y) (x : H) : H :=
  if P x then x else Classical.choose p

theorem pick_in (P : H → Prop) (p : ∃ y, P y) (x : H) : P (pick P p x) := by
  unfold pick
  split
  · assumption
  · exact Classical.choose_spec p

theorem pick_fixed (P : H → Prop) (p : ∃ y, P y) (x : H) (e : P x) : pick P p x = x := by
  rw [pick,if_pos e]

theorem pick_eq {P Q : H → Prop} (p : ∃ y, P y) (q : ∃ y, Q y) (e : P = Q) (x : H) :
    pick P p x = pick Q q x := by subst Q; rfl

noncomputable def sel (t : Nat) (h x : H) :=
  pick (s.r .one t h) ⟨h,(eqE s t).refl h⟩ x

theorem sel_in (t : Nat) (h x : H) : s.r .one t h (sel s t h x) := pick_in _ _ _

theorem sel_self (t : Nat) (h : H) : sel s t h h = h :=
  pick_fixed _ _ h ((eqE s t).refl h)

theorem sel_eq {t : Nat} {h k : H} (e : s.r .one t h k) (x : H) :
    sel s t h x = sel s t k x := by
  have u := eqE s t
  have same : s.r .one t h = s.r .one t k :=
    funext fun _ => propext ⟨u.trans (u.symm e),u.trans e⟩
  exact pick_eq _ _ same x

def Fits (t : Nat) (h x : H) := s.r .joint t h (sel s t h x)

theorem fits_self (t : Nat) (h : H) : Fits s t h h := by
  rw [Fits,sel_self]
  exact (eqJ s t).refl h

theorem fits_sel (t : Nat) (h x : H) : Fits s t (sel s t h x) x := by
  rw [Fits,← sel_eq s (sel_in s t h x) x]
  exact (eqJ s t).refl _

theorem fits_transfer {t : Nat} {h k x : H} (e : s.r .joint t h k) (p : Fits s t h x) :
    Fits s t k x := by
  rw [Fits,← sel_eq s (s.d3sub t h k e) x]
  exact (eqJ s t).trans ((eqJ s t).symm e) p

structure Copy where
  node : H
  label : Nat → H
  legal : ∀ t, Fits s t node (label t)

def seed (h : H) : Copy s := ⟨h,fun _ => h,fun t => fits_self s t h⟩

def same (t : Nat) (p q : Copy s) : Prop :=
  s.r .box t p.node q.node ∧ ∀ u, u < t → p.label u = q.label u

theorem same_eqv (t : Nat) : Equivalence (same s t) :=
  ⟨fun p => ⟨(eqR s t).refl p.node,fun _ _ => rfl⟩,
   fun e => ⟨(eqR s t).symm e.1,fun u l => (e.2 u l).symm⟩,
   fun e f => ⟨(eqR s t).trans e.1 f.1,fun u l => (e.2 u l).trans (f.2 u l)⟩⟩

/-- Keep the source's labels strictly before t, install x at t and use the
    new node's own name at later times. D4 validates the entire common past. -/
theorem splice (p : Copy s) (t : Nat) (k x : H) (r : s.r .box t p.node k)
    (ok : Fits s t k x) :
    ∃ q : Copy s, q.node = k ∧ same s t p q ∧ q.label t = x := by
  let labels : Nat → H := fun u => if u < t then p.label u else if u = t then x else k
  have valid : ∀ u, Fits s u k (labels u) := by
    intro u
    dsimp only [labels]
    split
    · rename_i l
      exact fits_transfer s (earlier s r l) (p.legal u)
    · split
      · rename_i e
        exact e.symm ▸ ok
      · exact fits_self s u k
  refine ⟨⟨k,labels,valid⟩,rfl,⟨r,fun _ e => (if_pos e).symm⟩,?_⟩
  change labels t = x
  dsimp only [labels]
  rw [if_neg (Nat.lt_irrefl _),if_pos rfl]

def act : Bool → Recall.Slice (Copy s)
  | false => fun t p q => same s t p q ∧ s.r .one t p.node q.node
  | true => fun t p q => same s t p q ∧ p.label t = q.label t

def duty : Bool → Recall.Slice (Copy s)
  | false => fun t p q => same s t p q ∧ s.r .ought t p.node q.node
  | true => same s

theorem act_eqv (i : Bool) (t : Nat) : Equivalence (act s i t) := by
  have r := same_eqv s t
  cases i with
  | false =>
    have e := eqE s t
    exact ⟨fun _ => ⟨r.refl _,e.refl _⟩,fun a => ⟨r.symm a.1,e.symm a.2⟩,
      fun a b => ⟨r.trans a.1 b.1,e.trans a.2 b.2⟩⟩
  | true =>
    exact ⟨fun _ => ⟨r.refl _,rfl⟩,fun a => ⟨r.symm a.1,a.2.symm⟩,
      fun a b => ⟨r.trans a.1 b.1,a.2.trans b.2⟩⟩

theorem independent (t : Nat) (p : Copy s) (f : Bool → Copy s)
    (r : ∀ i, same s t p (f i)) :
    ∃ q, same s t p q ∧ ∀ i, act s i t (f i) q := by
  let h := (f false).node
  let x := (f true).label t
  have e := sel_in s t h x
  have rk := (eqR s t).trans (r false).1 (s.d1 t _ _ e)
  obtain ⟨q,eq,pq,label⟩ := splice s p t (sel s t h x) x rk (fits_sel s t h x)
  have near (i : Bool) := (same_eqv s t).trans ((same_eqv s t).symm (r i)) pq
  refine ⟨q,pq,?_⟩
  intro i
  cases i with
  | false => exact ⟨near _,eq.symm ▸ e⟩
  | true => exact ⟨near _,label.symm⟩

theorem undivided (t : Nat) (p q : Copy s) (r : same s (t+1) p q) :
    ∀ i, act s i t p q := by
  have j := s.d4 t _ _ r.1
  have e := s.d3sub t _ _ j
  have prev : same s t p q := ⟨s.d1 t _ _ e,fun u l => r.2 u (Nat.lt_succ_of_lt l)⟩
  intro i
  cases i with
  | false => exact ⟨prev,e⟩
  | true => exact ⟨prev,r.2 t (Nat.lt_succ_self _)⟩

theorem duty_serial (i : Bool) (t : Nat) (p : Copy s) : ∃ q, duty s i t p q := by
  cases i with
  | true => exact ⟨p,(same_eqv s t).refl _⟩
  | false =>
    obtain ⟨k,d⟩ := s.d6 t p.node
    obtain ⟨q,eq,pq,_⟩ := splice s p t k k (s.d5 t _ _ d) (fits_self s t k)
    exact ⟨q,pq,eq.symm ▸ d⟩

def frame : Recall.Expansion Bool (same s) where
  act := act s
  ought := duty s
  boxEq := same_eqv s
  actEq := act_eqv s
  d1 := by
    intro i t p q e
    cases i <;> exact e.1
  d2 := independent s
  d4 := undivided s
  d5 := by
    intro i t p q e
    cases i with
    | false => exact e.1
    | true => exact e
  d6 := duty_serial s
  d7 := by
    intro i t p q u d e
    cases i with
    | false => exact ⟨(same_eqv s t).trans d.1 e.1,s.d7 t _ _ _ d.2 e.2⟩
    | true => exact (same_eqv s t).trans d e.1
  d8 := by
    intro i t p q u e d
    cases i with
    | false => exact ⟨(same_eqv s t).trans e d.1,s.d8 t _ _ _ e.1 d.2⟩
    | true => exact (same_eqv s t).trans e d

def model (v : Singleton.Val H) : Tableau.Model Bool (Copy s) :=
  ⟨same s,frame s,fun i t p => v i t p.node⟩


/-- The intersection of the two new actions projects into the old joint cell. -/
theorem joint_forth (t : Nat) (p q : Copy s) (h : ∀ i, act s i t p q) :
    s.r .joint t p.node q.node := by
  have e := (h false).2
  have l := (h true).2
  have a := p.legal t
  have b := q.legal t
  unfold Fits at a b
  rw [sel_eq s e,l] at a
  exact (eqJ s t).trans a ((eqJ s t).symm b)

/-- Conversely the current label can be reused at every node in that cell. -/
theorem joint_back (t : Nat) (p : Copy s) (k : H) (e : s.r .joint t p.node k) :
    ∃ q : Copy s, q.node = k ∧ ∀ i, act s i t p q := by
  have a := s.d3sub t _ _ e
  obtain ⟨q,eq,pq,l⟩ := splice s p t k (p.label t) (s.d1 t _ _ a)
    (fits_transfer s e (p.legal t))
  refine ⟨q,eq,?_⟩
  intro i
  cases i with
  | false => exact ⟨pq,eq.symm ▸ a⟩
  | true => exact ⟨pq,l.symm⟩

theorem forth (v : Singleton.Val H) (r : Rel) (t : Nat) (p q : Copy s)
    (e : (model s v).Rel t (keepMode r) p q) : s.r r t p.node q.node := by
  cases r with
  | box => exact e.1
  | one => exact e.2
  | joint => exact joint_forth s t p q e
  | ought => exact e.2

theorem back (v : Singleton.Val H) (r : Rel) (t : Nat) (p : Copy s) (k : H)
    (e : s.r r t p.node k) :
    ∃ q : Copy s, q.node = k ∧ (model s v).Rel t (keepMode r) p q := by
  cases r with
  | box =>
    obtain ⟨q,eq,pq,_⟩ := splice s p t k k e (fits_self s t k)
    exact ⟨q,eq,pq⟩
  | one =>
    obtain ⟨q,eq,pq,_⟩ := splice s p t k k (s.d1 t _ _ e) (fits_self s t k)
    exact ⟨q,eq,pq,eq.symm ▸ e⟩
  | joint => exact joint_back s t p k e
  | ought =>
    obtain ⟨q,eq,pq,_⟩ := splice s p t k k (s.d5 t _ _ e) (fits_self s t k)
    exact ⟨q,eq,pq,eq.symm ▸ e⟩

theorem image (v : Singleton.Val H) (r : Rel) (t : Nat) (p : Copy s) (k : H) :
    s.r r t p.node k ↔ ∃ q : Copy s, q.node = k ∧ (model s v).Rel t (keepMode r) p q := by
  refine ⟨back s v r t p k,?_⟩
  rintro ⟨q,rfl,e⟩
  exact forth s v r t p q e

theorem truth (v : Singleton.Val H) (a : F) (p : Copy s) (t : Nat) :
    (model s v).Holds (keep a) p t ↔ eval s v a t p.node := by
  induction a generalizing t p with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih p t)
  | meet _ _ ih jh => exact and_congr (ih p t) (jh p t)
  | app m _ ih =>
    cases m with
    | next => exact ih p (t+1)
    | modal r =>
      constructor
      · intro all k e
        obtain ⟨q,rfl,f⟩ := back s v r t p k e
        exact (ih q t).mp (all q f)
      · exact fun all q e => (ih q t).mpr (all q.node (forth s v r t p q e))
  | untilF _ _ ih jh =>
    constructor
    · rintro ⟨u,l,h,g⟩
      exact ⟨u,l,(ih p u).mp h,fun j a b => (jh p j).mp (g j a b)⟩
    · rintro ⟨u,l,h,g⟩
      exact ⟨u,l,(ih p u).mpr h,fun j a b => (jh p j).mpr (g j a b)⟩

theorem realization (v : Singleton.Val H) (h : H) :
    ∃ (K : Type) (M : Tableau.Model Bool K) (q : K),
      ∀ a t, M.Holds (keep a) q t ↔ eval s v a t h :=
  ⟨Copy s,model s v,seed s h,fun a t => truth s v a (seed s h) t⟩

end Cover

def Valid (a : Pair.Form) :=
  ∀ (K : Type) (M : Tableau.Model Bool K) (h : K) (t : Nat), M.Holds a h t

theorem sat_iff (a : F) : Tableau.Sat (keep a) ↔
    ∃ (K : Type) (s : Auxiliary K) (v : Singleton.Val K) (h : K) (t : Nat), eval s v a t h := by
  constructor
  · rintro ⟨K,M,h,t,p⟩
    exact ⟨K,dropAgent M h,M.atom,h,t,(drop_truth M h a h t).mp p⟩
  · rintro ⟨K,s,v,h,t,p⟩
    obtain ⟨L,M,q,truth⟩ := Cover.realization s v h
    exact ⟨L,M,q,t,(truth a t).mpr p⟩

theorem valid_iff (a : F) : Provable a ↔ Valid (keep a) := by
  rw [← Canonical.original_complete]
  constructor
  · intro all K M h t
    exact (drop_truth M h a h t).mpr (all K _ M.atom t h)
  · intro all K s v t h
    obtain ⟨L,M,q,truth⟩ := Cover.realization s v h
    exact (truth a t).mp (all L M q t)

theorem fragment_complete (a : F) : Valid (keep a) ↔ Theorem2 (keep a) :=
  (valid_iff a).symm.trans (proof_iff a)

theorem valid_neg (a : Pair.Form) : Valid a ↔ ¬Tableau.Sat (.neg a) := by
  constructor
  · rintro all ⟨K,M,h,t,n⟩
    exact n (all K M h t)
  · exact fun no K M h t => Classical.byContradiction fun n => no ⟨K,M,h,t,n⟩

theorem decide_iff (a : F) :
    Provable a ↔ Tableau.decideDTDS false (.neg (keep a)) = false := by
  rw [valid_iff,valid_neg,← Tableau.decideDTDS_iff false]
  cases Tableau.decideDTDS false (.neg (keep a)) <;> decide

theorem repaired_decide_iff (a : F) :
    Repaired a ↔ Tableau.decideDTDS false (.neg (Pair.up a)) = false := by
  rw [elimination,decide_iff,keep_erase]

/-- The executable tests consist only of structural translation and the
    existing finite decision procedure. The infinite cover is used in proofs. -/
def check (a : F) : Bool := !(Tableau.decideDTDS false (.neg (keep a)))

theorem check_iff (a : F) : check a = true ↔ Provable a := by
  rw [decide_iff,check]
  cases Tableau.decideDTDS false (.neg (keep a)) <;> decide

theorem check_repaired_iff (a : F) : check (erase a) = true ↔ Repaired a := by
  rw [check_iff,elimination]

def provableDecidable (a : F) : Decidable (Provable a) :=
  decidable_of_iff _ (check_iff a)

def repairedDecidable (a : F) : Decidable (Repaired a) :=
  decidable_of_iff _ (check_repaired_iff a)

theorem separates : check theta = false ∧ check (erase theta) = true := by
  have n : ¬check theta = true := fun p => unprovable ((check_iff theta).mp p)
  have z : check theta = false := by
    cases e : check theta with
    | false => rfl
    | true => exact False.elim (n e)
  exact ⟨z,(check_repaired_iff _).mpr strict_extension.1⟩

/-- An explicit two-agent frame and a Tableau model differ only in whether
    the intersection for the grand coalition is a field or a definition. -/
def toTableau (d : Pair.Frame H) (v : Singleton.Val H) : Tableau.Model Bool H where
  slice := d.r .box
  atom := v
  frame :=
    { act := fun i => d.r (.stit i)
      ought := fun i => d.r (.ought i)
      boxEq := d.eqv .box True.intro
      actEq := fun i => d.eqv (.stit i) True.intro
      d1 := d.d1
      d2 := by
        intro t h f e
        obtain ⟨y,y1,y2⟩ := d.d2 t h (f false) (f true) (e false) (e true)
        have box := d.eqv .box True.intro t
        refine ⟨y,box.trans (e false) (d.d1 false t _ _ y1),?_⟩
        intro i
        cases i with
        | false => exact y1
        | true => exact y2
      d4 := by
        intro t h k e i
        have m := (d.d3 t h k).mp (d.d4 t h k e)
        cases i with
        | false => exact m.1
        | true => exact m.2
      d5 := d.d5
      d6 := d.d6
      d7 := d.d7
      d8 := d.d8 }

def asPair (M : Tableau.Model Bool H) (point : H) : Pair.Frame H where
  inhabited := ⟨point⟩
  r m t := M.Rel t m
  eqv := by
    intro m hm t
    cases m with
    | box => exact M.frame.boxEq t
    | stit i => exact M.frame.actEq i t
    | grand => exact (dropAgent M point).eqv .joint (by intro e; contradiction) t
    | ought _ => exact False.elim hm
  d1 := M.frame.d1
  d2 := by
    intro t h k u e l
    let f : Bool → H := fun i => if i then u else k
    have a : ∀ i, M.slice t h (f i) := by
      intro i
      cases i with
      | false => exact e
      | true => exact l
    obtain ⟨y,_,p⟩ := M.frame.d2 t h f a
    exact ⟨y,p false,p true⟩
  d3 := by
    intro t h k
    refine ⟨fun p => ⟨p false,p true⟩,?_⟩
    intro p i
    cases i with
    | false => exact p.1
    | true => exact p.2
  d4 := M.frame.d4
  d5 := M.frame.d5
  d6 := M.frame.d6
  d7 := M.frame.d7
  d8 := M.frame.d8

theorem same_truth (M : Tableau.Model Bool H) (d : Pair.Frame H)
    (eq : ∀ r t h k, M.Rel t r h k ↔ d.r r t h k)
    (a : Pair.Form) (h : H) (t : Nat) :
    M.Holds a h t ↔ Pair.holds d M.atom a t h := by
  induction a generalizing t h with
  | modal r a ih =>
    exact ⟨fun p k e => (ih k t).mp (p k ((eq r t h k).mpr e)),
      fun p k e => (ih k t).mpr (p k ((eq r t h k).mp e))⟩
  | _ => simp_all only [Tableau.Model.Holds,Agency.Until,Pair.holds]

theorem pair_valid_iff (a : Pair.Form) : Valid a ↔ Pair.Valid2 a := by
  constructor
  · intro all K d v t h
    have eq : ∀ r t h k, (toTableau d v).Rel t r h k ↔ d.r r t h k := by
      intro r n x y
      cases r with
      | grand =>
        rw [d.d3]
        refine ⟨fun p => ⟨p false,p true⟩,?_⟩
        intro p i
        cases i with
        | false => exact p.1
        | true => exact p.2
      | _ => exact Iff.rfl
    exact (same_truth (toTableau d v) d eq a h t).mp (all K _ h t)
  · intro all K M h t
    exact (same_truth M (asPair M h) (fun _ _ _ _ => Iff.rfl) a h t).mpr
      (all K (asPair M h) M.atom t h)

theorem pair_complete (a : F) : Pair.Valid2 (keep a) ↔ Theorem2 (keep a) :=
  (pair_valid_iff _).symm.trans (fragment_complete a)

/-- A syntactic test on a two-agent formula. The second agent is allowed
    to occur as a member of the grand coalition, but never individually. -/
def visible : Pair.Form → Bool
  | .atom _ => true
  | .neg a | .next a => visible a
  | .both a b | .untilF a b => visible a && visible b
  | .modal (.stit true) _ | .modal (.ought true) _ => false
  | .modal _ a => visible a

theorem kept_visible (a : F) : visible (keep a) = true := by
  induction a with
  | app m a ih =>
    cases m with
    | next => exact ih
    | modal r => cases r <;> exact ih
  | _ => simp only [keep,visible,Bool.and_eq_true, *,and_self]

theorem visible_retract (a : Pair.Form) (p : visible a = true) : keep (forget a) = a := by
  induction a with
  | atom _ => rfl
  | neg _ ih => rw [forget,keep,ih p]
  | next _ ih => rw [forget,X,keep,ih p]
  | both _ _ ih jh | untilF _ _ ih jh =>
    rw [visible,Bool.and_eq_true] at p
    rw [forget,keep,ih p.1,jh p.2]
  | modal r a ih =>
    rw [forget,atR,keep]
    cases r with
    | box | grand => rw [ih p]; rfl
    | stit i | ought i =>
      cases i with
      | false => rw [ih p]; rfl
      | true => contradiction

theorem visible_iff (a : Pair.Form) : visible a = true ↔ ∃ b : F, keep b = a := by
  refine ⟨fun p => ⟨_,visible_retract a p⟩,?_⟩
  rintro ⟨b,rfl⟩
  exact kept_visible b

theorem visible_complete (a : Pair.Form) (p : visible a = true) :
    Pair.Valid2 a ↔ Theorem2 a := by
  obtain ⟨b,rfl⟩ := (visible_iff a).mp p
  exact pair_complete b

theorem visible_decide (a : Pair.Form) (p : visible a = true) :
    Theorem2 a ↔ Tableau.decideDTDS false (.neg a) = false := by
  obtain ⟨b,rfl⟩ := (visible_iff a).mp p
  exact (proof_iff b).symm.trans (decide_iff b)

theorem round_bound (a : F) :
    Tableau.rounds (Tableau.holders false) (.neg (keep a)) ≤
      2 ^ (2 ^ (3 * ((Canonical.sub a).length + 1) + 2 + 1)) := by
  have b := Tableau.Bound.double (Tableau.holders false) (.neg (keep a))
  rw [Tableau.parts,List.length_cons,keep_size] at b
  exact b

/- The small countermodel in Singleton is stationary from time 1 on.
   Use its fixed valuation to reject a class of non-theorems before enumeration. -/
namespace Probe

def wide : Rel → Bool
  | .joint => false
  | _ => true

def modal (m : Rel) (now h : Bool) (p : Bool → Bool) :=
  if now && wide m then p false && p true else p h

def test : F → Bool → Bool → Bool
  | .atom i, now, h => decide (i = 0) && now && h
  | .neg a, now, h => !(test a now h)
  | .meet a b, now, h => test a now h && test b now h
  | .app .next a, _, h => test a false h
  | .app (.modal m) a, now, h => modal m now h (test a now)
  | .untilF a b, now, h => test a now h || (test b now h && test a false h)

theorem targets (m : Rel) (t : Nat) (h k : Bool) :
    two.r m t h k ↔ (decide (t = 0) && wide m) = true ∨ h = k := by
  cases m <;> simp [two,Singleton.split,wide]

theorem modal_iff (m : Rel) (t : Nat) (h : Bool) (p : Bool → Bool) :
    modal m (decide (t = 0)) h p = true ↔ ∀ k, two.r m t h k → p k = true := by
  simp only [modal,targets]
  split
  · rename_i yes
    rw [Bool.and_eq_true]
    constructor
    · intro e k _
      cases k with
      | false => exact e.1
      | true => exact e.2
    · exact fun e => ⟨e false (.inl yes),e true (.inl yes)⟩
  · rename_i no
    exact ⟨fun e _ r => (r.resolve_left no) ▸ e,fun e => e h (.inr rfl)⟩

theorem after_zero {t : Nat} (p : 0 < t) : decide (t = 0) = false :=
  decide_eq_false (Nat.ne_of_gt p)

theorem test_iff (a : F) (t : Nat) (h : Bool) :
    test a (decide (t = 0)) h = true ↔ eval two witness a t h := by
  induction a generalizing h t with
  | atom i => simp [test,eval,witness,and_assoc]
  | neg a ih => simp [test,eval,← ih]
  | meet a b ih jh => simp only [test,Bool.and_eq_true,eval,ih,jh]
  | app m a ih =>
    cases m with
    | next =>
      have e := ih (t+1) h
      rw [after_zero (Nat.succ_pos t)] at e
      exact e
    | modal m =>
      rw [test,modal_iff]
      exact ⟨fun p k e => (ih t k).mp (p k e),fun p k e => (ih t k).mpr (p k e)⟩
  | untilF a b ih jh =>
    have later (u : Nat) (p : t < u) : test a false h = true ↔ eval two witness a u h := by
      have e := ih u h
      rw [after_zero (Nat.lt_of_le_of_lt (Nat.zero_le t) p)] at e
      exact e
    rw [test,Bool.or_eq_true,Bool.and_eq_true,ih,jh]
    constructor
    · intro p
      cases p with
      | inl q => exact ⟨t,Nat.le_refl _,q,fun _ l u => False.elim (Nat.not_lt_of_ge l u)⟩
      | inr q =>
        refine ⟨t+1,Nat.le_succ _,(later _ (Nat.lt_succ_self t)).mp q.2,?_⟩
        intro j l u
        have e : t = j := by omega
        exact e ▸ q.1
    · rintro ⟨u,l,p,q⟩
      cases Nat.eq_or_lt_of_le l with
      | inl eq => exact .inl (eq.symm ▸ p)
      | inr lt => exact .inr ⟨q _ (Nat.le_refl _) lt,(later _ lt).mpr p⟩

end Probe

def fast (a : F) : Bool := if Probe.test a true true then check a else false

theorem fast_eq (a : F) : fast a = check a := by
  unfold fast
  split
  · rfl
  · rename_i no
    cases e : check a with
    | false => rfl
    | true =>
      have h := sound two ((check_iff a).mp e) witness 0 true
      exact False.elim (no ((Probe.test_iff a 0 true).mpr h))

theorem fast_iff (a : F) : fast a = true ↔ Provable a := by rw [fast_eq,check_iff]

theorem fast_repaired_iff (a : F) : fast (erase a) = true ↔ Repaired a := by
  rw [fast_eq,check_repaired_iff]

end Foundations.Fine

