import SevenExits
/-!
# A family of tests for many simultaneous departures

The first group of successors has the marker at the next time.
A nested chain reserves additional successors without the marker,
as well as a common synchronization of the low bits.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree ThreeSingle FoundationsCheck Blocks Classical
open LogCheck (bits tag Matches tags sync matches_unique)
open FibArity (possible)

variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {t p r i j : Nat}

def chain (p : Nat) : Nat → BForm
  | 0 => box (conj (neg (atom p)) (always (bits p)))
  | r+1 => possible (conj (next (tag (r+1) p)) (always (chain p r)))

def markedCodes (p : Nat) : Nat → BForm
  | 0 => truth
  | n+1 => conj (markedCodes p n) (possible (next (conj (atom p) (tag n p))))

def extraCheck (p r : Nat) :=
  always (conj (tag 0 p) (conj (chain p r) (markedCodes p (2^p))))

def fanCheck (p : Nat) := extraCheck p 0

theorem extra_resources (p r : Nat) :
    (scopes (extraCheck p r)).length=2^p+r+p+1 ∧ negCount true (extraCheck p r)=2^p+r ∧
    BitSyntax.extent (extraCheck p r) ≤ p+1 := by
  have a (i n : Nat) : scopes (tag i n)=[] ∧ (∀ b, negCount b (tag i n)=0) ∧
      BitSyntax.extent (tag i n) ≤ max 1 n := by
    induction n with
    | zero => simp [tag,truth,scopes,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      cases w : i.testBit n <;> simp [tag,w,scopes,negCount,ih.1,ih.2.1,
        Encoding.embed,Definitions.limit] <;> omega
  have b (n : Nat) : (scopes (bits n)).length=n ∧ negCount true (bits n)=0 ∧
      BitSyntax.extent (bits n) ≤ max 1 n := by
    induction n with
    | zero => simp [bits,truth,scopes,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      simp [bits,implies,scopes,negCount,ih.1,ih.2.1,Encoding.embed,Definitions.limit] <;> omega
  have c (n : Nat) : (scopes (chain p n)).length=n+p+1 ∧ negCount true (chain p n)=n ∧
      BitSyntax.extent (chain p n) ≤ p+1 := by
    induction n with
    | zero =>
      have z := b p
      unfold BitSyntax.extent at *
      simp [chain,always,truth,scopes,negCount,z.1,z.2.1,Encoding.embed,Definitions.limit] <;> omega
    | succ n ih =>
      have z := a (n+1) p
      unfold BitSyntax.extent at *
      simp [chain,possible,always,truth,scopes,negCount,z.1,z.2.1,
        Encoding.embed,Definitions.limit,ih.1,ih.2.1] <;> omega
  have d (n : Nat) : (scopes (markedCodes p n)).length=n ∧ negCount true (markedCodes p n)=n ∧
      BitSyntax.extent (markedCodes p n) ≤ p+1 := by
    induction n with
    | zero =>
      simp [markedCodes,truth,scopes,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit] <;> omega
    | succ n ih =>
      have z := a n p
      unfold BitSyntax.extent at *
      simp [markedCodes,possible,scopes,negCount,z.1,z.2.1,ih.1,ih.2.1,
        Encoding.embed,Definitions.limit] <;> omega
  have x := a 0 p
  have y := c r
  have z := d (2^p)
  unfold BitSyntax.extent at *
  simp [extraCheck,always,truth,scopes,negCount,x.1,x.2.1,y.1,y.2.1,z.1,z.2.1,
    Encoding.embed,Definitions.limit] <;> omega

theorem extra_cost (p r : Nat) : (scopes (extraCheck p r)).length=2^p+r+p+1 :=
  (extra_resources p r).1

theorem extra_extent (p r : Nat) : BitSyntax.extent (extraCheck p r) ≤ p+1 :=
  (extra_resources p r).2.2

theorem fan_cost (p : Nat) : (scopes (fanCheck p)).length=2^p+p+1 :=
  extra_cost p 0

theorem codes_iff (p n : Nat) : dst s v (markedCodes p n) t h ↔
    ∀ i, i<n → ∃ y, s t h y ∧ v p (t+1) y ∧ Matches v (t+1) y i p := by
  induction n with
  | zero => exact ⟨fun _ i l => False.elim (Nat.not_lt_zero _ l),fun _ w => w.2 w.1⟩
  | succ n ih =>
    constructor
    · rintro ⟨d,u⟩ i l
      by_cases a : i=n
      · subst i
        obtain ⟨y,g,k⟩ := (may ..).mp u
        exact ⟨y,g,k.1,(tags ..).mp k.2⟩
      exact ih.mp d i (by omega)
    intro d
    obtain ⟨y,g,k,c⟩ := d n (by omega)
    exact ⟨ih.mpr fun i l => d i (by omega),(may ..).mpr ⟨y,g,k,(tags ..).mpr c⟩⟩

def Guard (s : Slice H) (v : Val H) (p t : Nat) (h : H) :=
  ∀ y, s t h y → ¬ v p t y ∧ ∀ j, t≤j → dst s v (bits p) j y

theorem guard_of_chain (m : Memory s) (e : dst s v (chain p r) t h) : Guard s v p t h := by
  induction r generalizing h with
  | zero => exact fun y g => ⟨(e y g).1,(glob ..).mp (e y g).2⟩
  | succ r ih =>
    obtain ⟨x,g,u⟩ := (may ..).mp e
    exact fun y b => ih ((glob ..).mp u.2 t (Nat.le_refl _)) y
      ((m.eqv _).trans ((m.eqv _).symm g) b)

theorem extra_quiet (m : Memory s) (e : dst s v (extraCheck p r) t h) (d : s t h y) :
    ¬v p t y :=
  (guard_of_chain m ((glob ..).mp e t (Nat.le_refl _)).2.1 y d).1

theorem extra_cut (e : dst s v (extraCheck p r) t h) :
    ∃ y, s t h y ∧ v p (t+1) y := by
  obtain ⟨y,g,k,_⟩ := (codes_iff ..).mp ((glob ..).mp e t (Nat.le_refl _)).2.2
    0 (Nat.pow_pos (by decide : 0 < 2))
  exact ⟨y,g,k⟩

theorem chain_asks (m : Memory s) (e : dst s v (chain p r) t h) (a : i<r) :
    ∃ y, s t h y ∧ Guard s v p (t+1) y ∧ Matches v (t+1) y (i+1) p := by
  induction r generalizing h with
  | zero => omega
  | succ r ih =>
    obtain ⟨x,g,u⟩ := (may ..).mp e
    by_cases z : i=r
    · subst i
      exact ⟨x,g,guard_of_chain m ((glob ..).mp u.2 (t+1) (by omega)),(tags ..).mp u.1⟩
    obtain ⟨y,f,w⟩ := ih ((glob ..).mp u.2 t (Nat.le_refl _)) (by omega)
    exact ⟨y,(m.eqv _).trans g f,w⟩

def Port (s : Slice H) (v : Val H) (p t : Nat) (x : H) (i : Nat) :=
  if i<2^p then v p (t+1) x ∧ Matches v (t+1) x i p
  else Guard s v p (t+1) x ∧ Matches v (t+1) x (i-2^p+1) p

theorem choose_port (m : Memory s) (e : dst s v (extraCheck p r) t h) (i : Fin (2^p+r)) :
    ∃ x, s t h x ∧ Port s v p t x i.val := by
  have u := (glob ..).mp e t (Nat.le_refl _)
  by_cases a : i.val<2^p
  · obtain ⟨y,g,w⟩ := (codes_iff ..).mp u.2.2 i.val a
    exact ⟨y,g,by rw [Port,if_pos a];exact w⟩
  obtain ⟨y,g,w⟩ := chain_asks m u.2.1 (i:=i.val-2^p) (by omega)
  exact ⟨y,g,by rw [Port,if_neg a];exact w⟩

theorem same_code (m : Memory s) (u : Guard s v p t h) (a : s t h x) (d : s (t+1) x y)
    (c : Matches v (t+1) x i p) (f : Matches v (t+1) y j p) (l : i<2^p) (k : j<2^p) :
    i=j := by
  have b := (m.eqv _).trans a (m.back _ _ _ d)
  apply matches_unique c _ l k
  intro n q
  exact Iff.trans ⟨fun z => (sync ..).mp ((u x a).2 (t+1) (by omega)) n q z y d,
    fun z => (sync ..).mp ((u y b).2 (t+1) (by omega)) n q z x ((m.eqv _).symm d)⟩ (f n q)

theorem extra_ports (m : Memory s) (b : r<2^p) (e : dst s v (extraCheck p r) t h) :
    ∃ x : Fin (2^p+r) → H, (∀ i, s t h (x i)) ∧ (∀ i j, s (t+1) (x i) (x j) → i=j) ∧
      ∀ i y, dst s v (extraCheck p r) (t+1) y → ¬ s (t+1) (x i) y := by
  let x := fun i => (choose_port m e i).choose
  have w (i : Fin (2^p+r)) : s t h (x i) ∧ Port s v p t (x i) i.val :=
    (choose_port m e i).choose_spec
  have u := guard_of_chain m ((glob ..).mp e t (Nat.le_refl _)).2.1
  refine ⟨x,fun i => (w i).1,?_,?_⟩
  · intro i j d
    have v' := (w i).2
    have w' := (w j).2
    apply Fin.ext
    unfold Port at v' w'
    split at v' <;> split at w'
    · exact same_code m u (w i).1 d v'.2 w'.2 (by omega) (by omega)
    · exact False.elim ((w'.1 _ ((m.eqv _).symm d)).1 v'.1)
    · exact False.elim ((v'.1 _ d).1 w'.1)
    · have z := same_code m u (w i).1 d v'.2 w'.2 (by omega) (by omega)
      omega
  intro i y a d
  have v' := (w i).2
  unfold Port at v'
  split at v'
  · exact extra_quiet m a ((m.eqv _).symm d) v'.1
  have k := (tags ..).mp ((glob ..).mp a (t+1) (Nat.le_refl _)).1
  have z := same_code m u (w i).1 d v'.2 k (by omega) (by omega)
  omega

theorem extra_from (e : dst s v (extraCheck p r) t h) (l : t≤j) :
    dst s v (extraCheck p r) j h :=
  (glob ..).mpr fun n a => (glob ..).mp e n (Nat.le_trans l a)

theorem extra_exits (m : Memory s) (b : r<2^p) (e : dst s v (extraCheck p r) 0 h) :
    Exits s h (2^p+r) := by
  intro t
  obtain ⟨x,u,d,z⟩ := extra_ports m b (extra_from e (Nat.zero_le t))
  exact ⟨x,fun i => ⟨u i,fun a => z i h (extra_from e (Nat.zero_le _)) ((m.eqv _).symm a)⟩,d⟩

theorem fan_exits (m : Memory s) (e : dst s v (fanCheck p) 0 h) : Exits s h (2^p) :=
  extra_exits m (Nat.pow_pos (by decide : 0<2)) e

def codeNat : Option BForm → Nat
  | some (atom j) => j
  | some (neg (atom j)) => j
  | _ => 0

def codeMark : Option BForm → Prop
  | some (neg (atom _)) => True
  | _ => False

def bus (p : Nat) : Val Tree
  | _,0,_ => False
  | i,t+1,x => if i=p then codeMark (x.val t) else (codeNat (x.val t)).testBit i=true

theorem code_same {x y : Tree} (d : T t x y) : bus p i t x ↔ bus p i t y := by
  cases t with
  | zero => exact Iff.rfl
  | succ t => simp only [bus,d t (Nat.lt_succ_self _)]

theorem all_bits (p t : Nat) (x : Tree) : dst T (bus p) (bits p) t x :=
  (sync ..).mpr fun _ _ a _ d => (code_same d).mp a

theorem bus_match (p t : Nat) (x : Tree) :
    Matches (bus p) (t+1) x (codeNat (x.val t)) p :=
  fun i l => by simp [bus,Nat.ne_of_lt l]

theorem select_chain {x : Tree} (r : Nat) (a : ¬ bus p p t x) :
    dst T (bus p) (chain p r) t x := by
  induction r generalizing t x with
  | zero =>
    exact fun y g =>
      ⟨fun u => a ((code_same g).mpr u),(glob ..).mpr fun j _ => all_bits p j y⟩
  | succ r ih =>
    let y := reroute x t (atom (r+1))
    have d : T t x y := fun _ b => (if_pos b).symm
    refine (may ..).mpr ⟨y,d,(tags ..).mpr ?_,(glob ..).mpr ?_⟩
    · simpa [y,reroute,codeNat] using bus_match p t y
    intro j l
    apply ih
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact fun u => a ((code_same d).mpr u)
    cases j with
    | zero => omega
    | succ j =>
      simp [bus,y,reroute,show ¬j<t by omega]
      split <;> simp [codeMark]

theorem extra_realized (p r : Nat) : dst T (bus p) (extraCheck p r) 0 root := by
  apply (glob ..).mpr
  intro t _
  have clear : ¬bus p p t root := by cases t <;> simp [bus,root,codeMark]
  refine ⟨?_,select_chain r clear,(codes_iff ..).mpr ?_⟩
  · apply (tags ..).mpr
    intro i l
    cases t <;> simp [bus,root,codeNat,Nat.ne_of_lt l]
  intro i _
  let y := reroute root t (neg (atom i))
  refine ⟨y,fun _ l => (if_pos l).symm,?_,?_⟩
  · simp [bus,y,reroute,codeMark]
  simpa [y,reroute,codeNat] using bus_match p t y

theorem extra_sat (p r : Nat) (_b : r<2^p) : FibExt.Sat (extraCheck p r) :=
  ⟨Tree,T,bus p,root,Tmem,extra_realized p r⟩

theorem fan_sat (p : Nat) : FibExt.Sat (fanCheck p) :=
  extra_sat p 0 (Nat.pow_pos (by decide : 0<2))

theorem universal_exits (m : Memory s) (b : r<2^p)
    (u : LogCheck.Universal (2^p+r+p+1) s h) : Exits s h (2^p+r) := by
  obtain ⟨v,e⟩ := u _ (Nat.le_of_eq (extra_cost p r)) (extra_sat p r b)
  exact extra_exits m b e

/-- Counting the distinguished successor as well as the departures. -/
theorem exits_bound {d k : Nat} (m : Memory s) (a : Exits s h d)
    (t : Nat) (c : H → Fin k)
    (q : ∀ x y, s t h x → s t h y → c x=c y → s (t+1) x y) : d+1 ≤ k := by
  obtain ⟨x,e,g⟩ := a t
  let f : Fin (d+1) → Fin k := fun i => if l : i.val<d then c (x ⟨i.val,l⟩) else c h
  have z := (m.eqv t).refl h
  apply LinearSplit.limit_of_injection f
  intro i j b
  dsimp only [f] at b
  split at b <;> split at b
  · exact Fin.ext (congrArg (@Fin.val d) (g _ _ (q _ _ (e _).1 (e _).1 b)))
  · exact False.elim ((e _).2 (q _ _ z (e _).1 b.symm))
  · exact False.elim ((e _).2 (q _ _ z (e _).1 b))
  exact Fin.ext (by omega)

/-- A four-way frame cannot support this particular seven-occurrence test. -/
theorem quad_rejects_fan (m : Memory s) (q : Quad s) (h : H) :
    ¬∃ v, dst s v (fanCheck 2) 0 h := by
  rintro ⟨v,e⟩
  obtain ⟨c,b⟩ := q 0 h
  exact Nat.not_succ_le_self 4 (exits_bound m (fan_exits m e) 0 c b)

theorem quad_not_seven (m : Memory s) (q : Quad s) (h : H) :
    ¬LogCheck.Universal 7 s h :=
  fun u => quad_rejects_fan m q h (u _ (Nat.le_of_eq (fan_cost 2)) (fan_sat 2))

end Foundations.Higher
