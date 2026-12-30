/-!
# S5 diamond degree under universal quantification

Caridroit, Lagniez, Le Berre, de Lima and Montmirail,
"A SAT-Based Approach for Solving the Modal Logic S5-Satisfiability
Problem", AAAI-17, pp. 3864–3866, Definition 2, Lemma 2 and Theorem 2.
Version checked against the proceedings text at
https://cdn.aaai.org/ojs/11128/11128-13-14656-1-2-20201228.pdf

We work directly in the paper's negation normal form. A model has a
nonempty world set with universal accessibility. Each formula uses a
finite alphabet, represented by natural-number indices below its width.
The statements concern the printed recurrence on this syntax.
-/

set_option autoImplicit false
namespace Foundations.S5Degree

inductive Formula where
  | top
  | bot
  | pos : Nat → Formula
  | neg : Nat → Formula
  | both : Formula → Formula → Formula
  | either : Formula → Formula → Formula
  | box : Formula → Formula
  | dia : Formula → Formula

open Formula
variable {W : Type} {n k : Nat}
abbrev Val (W : Type) := W → Nat → Prop

def holds (v : Val W) : Formula → W → Prop
  | top, _ => True
  | bot, _ => False
  | pos i, x => v x i
  | neg i, x => ¬ v x i
  | both a b, x => holds v a x ∧ holds v b x
  | either a b, x => holds v a x ∨ holds v b x
  | box a, _ => ∀ y, holds v a y
  | dia a, _ => ∃ y, holds v a y

def width : Formula → Nat
  | top | bot => 0
  | pos i | neg i => i+1
  | both a b | either a b => max (width a) (width b)
  | box a | dia a => width a

def depth : Formula → Nat
  | top | bot | pos _ | neg _ => 0
  | both a b | either a b => max (depth a) (depth b)
  | box a | dia a => depth a + 1

def diamonds : Formula → Nat
  | top | bot | pos _ | neg _ => 0
  | both a b | either a b => diamonds a + diamonds b
  | box a => diamonds a
  | dia a => diamonds a + 1

/-- Definition 2 restricted to inputs already in NNF. -/
def dd : Formula → Nat
  | top | bot | pos _ | neg _ => 0
  | both a b => dd a + dd b
  | either a b => max (dd a) (dd b)
  | box a => dd a
  | dia a => 1 + dd a

def Sat (a : Formula) := ∃ (D : Type) (v : Val D) (x : D), holds v a x
def AtSize (a : Formula) (m : Nat) := ∃ (v : Val (Fin m)) (x : Fin m), holds v a x

/-- A finite injection cannot decrease the size of its codomain below
the size of its domain. Delete the last argument and its image. -/
theorem fin_bound {m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f (Fin.last n))
    | succ m =>
      let r := f (Fin.last n)
      let u (i : Fin n) := f i.castSucc
      have miss (i : Fin n) : (u i).val ≠ r.val := by
        intro e
        have h := congrArg Fin.val (inj i.castSucc (Fin.last n) (Fin.ext e))
        change i.val = n at h
        omega
      let g (i : Fin n) : Fin m :=
        ⟨if (u i).val = m then r.val else (u i).val, by
          have := miss i
          split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      have h := congrArg Fin.val e
      have x := miss i
      have y := miss j
      dsimp [g] at h
      have e' : u i = u j := by
        apply Fin.ext
        split at h <;> split at h <;> omega
      have ij := congrArg Fin.val (inj i.castSucc j.castSucc e')
      exact Fin.ext ij

/-- A propositional label. Stage i requires the first i bits true and
the next bit false. Stage n only requires the first n bits true. -/
def prefixTrue : Nat → Formula
  | 0 => top
  | i+1 => both (prefixTrue i) (pos i)

def label (n i : Nat) :=
  if i < n then both (prefixTrue i) (neg i) else prefixTrue i

theorem prefix_iff (v : Val W) (x : W) (i : Nat) :
    holds v (prefixTrue i) x ↔ ∀ j, j < i → v x j := by
  induction i with
  | zero => simp [prefixTrue,holds,Nat.not_lt_zero]
  | succ i ih =>
    rw [prefixTrue,holds,ih]
    exact ⟨fun ⟨l,r⟩ j b => if e : j=i then e.symm ▸ r else l j (by omega),
      fun h => ⟨fun j b => h j (by omega), h i (by omega)⟩⟩

theorem label_iff (v : Val W) (x : W) (n i : Nat) :
    holds v (label n i) x ↔ (∀ j, j < i → v x j) ∧ (i < n → ¬ v x i) := by
  unfold label
  split <;> rename_i h <;> simp [holds,prefix_iff,h]

theorem unique {v : Val W} {x : W} {i j : Nat} (hi : i ≤ n) (hj : j ≤ n)
    (p : holds v (label n i) x) (q : holds v (label n j) x) : i = j := by
  obtain ⟨a,b⟩ := (label_iff ..).mp p
  obtain ⟨c,d⟩ := (label_iff ..).mp q
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun h => d (by omega) (a j h))
  · exact Nat.le_of_not_lt (fun h => b (by omega) (c i h))

/-- The disjunction has a terminal label and one transition per earlier
stage. The designated point starts in stage zero. -/
def steps (n : Nat) : Nat → Formula
  | 0 => label n n
  | i+1 => either (steps n i) (both (label n i) (dia (label n (i+1))))

def chain (n : Nat) := both (label n 0) (box (steps n n))

theorem steps_iff (v : Val W) (x : W) (n i : Nat) :
    holds v (steps n i) x ↔ holds v (label n n) x ∨
      ∃ j, j < i ∧ holds v (label n j) x ∧ ∃ y, holds v (label n (j+1)) y := by
  induction i with
  | zero => simp [steps,Nat.not_lt_zero]
  | succ i ih =>
    rw [steps,holds,ih,holds,holds]
    constructor
    · rintro ((p|⟨j,h,a,b⟩)|⟨a,b⟩)
      · exact .inl p
      · exact .inr ⟨j,by omega,a,b⟩
      · exact .inr ⟨i,by omega,a,b⟩
    · rintro (p|⟨j,h,a,b⟩)
      · exact .inl (.inl p)
      by_cases z : j=i
      · subst j
        exact .inr ⟨a,b⟩
      · exact .inl (.inr ⟨j,by omega,a,b⟩)

theorem stages {v : Val W} {x : W} (p : holds v (chain n) x) :
    ∀ i, i ≤ n → ∃ y, holds v (label n i) y := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨x,p.1⟩
  | succ i ih =>
    intro h
    obtain ⟨y,g⟩ := ih (by omega)
    rcases (steps_iff ..).mp (p.2 y) with e | ⟨j,l,b,c⟩
    · have := unique (by omega) (Nat.le_refl n) g e
      omega
    · have := unique (by omega) (by omega) g b
      subst j
      exact c

/-- Lower bound even for arbitrary infinite or finite world sets. -/
theorem many {v : Val W} {x : W} (p : holds v (chain n) x) :
    ∃ f : Fin (n+1) → W, ∀ i j, f i = f j → i = j := by
  have a (i : Fin (n+1)) := stages p i.val (by omega)
  refine ⟨fun i => (a i).choose, ?_⟩
  intro i j h
  have b := (a i).choose_spec
  change (a i).choose = (a j).choose at h
  rw [h] at b
  exact Fin.ext (unique (by omega) (by omega) b (a j).choose_spec)

def levels (n k : Nat) : Val (Fin k) := fun x i => i < min n x.val

theorem level_label (x : Fin k) : holds (levels n k) (label n (min n x.val)) x := by
  rw [label_iff]
  exact ⟨fun _ b => b, fun _ => Nat.lt_irrefl _⟩

theorem realize (e : n < k) : holds (levels n k) (chain n) ⟨0,by omega⟩ := by
  have stage (i : Nat) (b : i ≤ n) : holds (levels n k) (label n i) ⟨i,by omega⟩ := by
    have g := level_label (n:=n) (k:=k) ⟨i,by omega⟩
    rw [show min n i=i by omega] at g
    exact g
  refine ⟨stage 0 (Nat.zero_le _), fun x => (steps_iff ..).mpr ?_⟩
  by_cases b : x.val < n
  · exact .inr ⟨x.val,b,stage x.val (by omega),_,stage (x.val+1) b⟩
  · have h := level_label (n:=n) x
    rw [show min n x.val=n by omega] at h
    exact .inl h

theorem exact_size (n k : Nat) : AtSize (chain n) k ↔ n < k := by
  constructor
  · rintro ⟨v,x,p⟩
    obtain ⟨f,q⟩ := many p
    exact fin_bound f q
  · exact fun e => ⟨_,_,realize e⟩

theorem prefix_stats (i : Nat) :
    width (prefixTrue i) = i ∧ depth (prefixTrue i) = 0 ∧
    diamonds (prefixTrue i) = 0 ∧ dd (prefixTrue i) = 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ i ih =>
    simp [prefixTrue,width,depth,diamonds,dd,ih]
    omega

theorem label_stats (n i : Nat) :
    width (label n i) = (if i < n then i+1 else i) ∧ depth (label n i) = 0 ∧
    diamonds (label n i) = 0 ∧ dd (label n i) = 0 := by
  have h := prefix_stats i
  unfold label
  split <;> simp [width,depth,diamonds,dd,h]
  omega

theorem steps_stats (n i : Nat) (b : i ≤ n) :
    width (steps n i) = n ∧ depth (steps n i) = (if i=0 then 0 else 1) ∧
    diamonds (steps n i) = i ∧ dd (steps n i) = (if i=0 then 0 else 1) := by
  induction i with
  | zero => simp [steps,label_stats]
  | succ i ih =>
    have a := ih (by omega)
    have c := label_stats n i
    have d := label_stats n (i+1)
    simp [steps,width,depth,diamonds,dd,a,c,d]
    split <;> split <;> split <;> omega

/-- For n positive the chain uses n variables, exactly n diamonds, depth
two and degree one in the printed recurrence. -/
theorem chain_stats (n : Nat) (b : 0 < n) :
    width (chain n) = n ∧ depth (chain n) = 2 ∧
    diamonds (chain n) = n ∧ dd (chain n) = 1 := by
  have a := steps_stats n n (Nat.le_refl n)
  have d := label_stats n 0
  simp [chain,width,depth,diamonds,dd,a,d,b,Nat.ne_of_gt b]
  omega

theorem sat_chain (n : Nat) : Sat (chain n) :=
  ⟨_,_,_,realize (Nat.lt_succ_self n)⟩

/-- Every positive minimum size occurs at degree one. The singleton
case uses one literal under a diamond. -/
theorem unbounded (m : Nat) (h : 0 < m) :
    ∃ a, dd a = 1 ∧ Sat a ∧ ∀ k, AtSize a k ↔ m ≤ k := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      let v (k : Nat) : Val (Fin k) := fun _ _ => True
      refine ⟨dia (pos 0),rfl,⟨Fin 1,v 1,0,0,True.intro⟩,fun k => ?_⟩
      constructor
      · rintro ⟨_,w,_⟩
        have := w.isLt
        omega
      · intro b
        exact ⟨v k,⟨0,b⟩,⟨0,b⟩,True.intro⟩
    | succ n =>
      exact ⟨chain (n+1),(chain_stats _ (Nat.zero_lt_succ n)).2.2.2,
        sat_chain _,exact_size _⟩

/-- Two letters already suffice to refute the degree-plus-one bound. -/
theorem counterexample :
    width (chain 2) = 2 ∧ depth (chain 2) = 2 ∧ dd (chain 2) = 1 ∧
    AtSize (chain 2) 3 ∧ ¬ AtSize (chain 2) (dd (chain 2)+1) :=
  ⟨rfl,rfl,rfl,(exact_size ..).mpr (by decide), fun h =>
    (show ¬ 2 < dd (chain 2)+1 by decide) ((exact_size ..).mp h)⟩


/- A propositional expansion of the printed translation on p. 3865.
World numbers run from zero to k-1, with zero the designated world. -/
inductive PropForm where
  | top
  | bot
  | pos : Nat → Nat → PropForm
  | neg : Nat → Nat → PropForm
  | both : PropForm → PropForm → PropForm
  | either : PropForm → PropForm → PropForm

def eval (w : Val Nat) : PropForm → Prop
  | .top => True
  | .bot => False
  | .pos i p => w i p
  | .neg i p => ¬ w i p
  | .both a b => eval w a ∧ eval w b
  | .either a b => eval w a ∨ eval w b

def allOf (f : Nat → PropForm) : Nat → PropForm
  | 0 => .top
  | i+1 => .both (allOf f i) (f i)

def anyOf (f : Nat → PropForm) : Nat → PropForm
  | 0 => .bot
  | i+1 => .either (anyOf f i) (f i)

def tr (k : Nat) : Formula → Nat → PropForm
  | top, _ => .top
  | bot, _ => .bot
  | pos p, i => .pos i p
  | neg p, i => .neg i p
  | both a b, i => .both (tr k a i) (tr k b i)
  | either a b, i => .either (tr k a i) (tr k b i)
  | box a, _ => allOf (tr k a) k
  | dia a, _ => anyOf (tr k a) k

def SAT (a : Formula) (k : Nat) := ∃ w : Val Nat, eval w (tr k a 0)

theorem allOf_iff (w : Val Nat) (f : Nat → PropForm) (k : Nat) :
    eval w (allOf f k) ↔ ∀ i, i < k → eval w (f i) := by
  induction k with
  | zero => simp [eval,allOf,Nat.not_lt_zero]
  | succ k ih =>
    rw [allOf,eval,ih]
    exact ⟨fun ⟨l,r⟩ j b => if e : j=k then e.symm ▸ r else l j (by omega),
      fun h => ⟨fun j b => h j (by omega), h k (by omega)⟩⟩

theorem anyOf_iff (w : Val Nat) (f : Nat → PropForm) (k : Nat) :
    eval w (anyOf f k) ↔ ∃ i, i < k ∧ eval w (f i) := by
  induction k with
  | zero => simp [eval,anyOf,Nat.not_lt_zero]
  | succ k ih =>
    rw [anyOf,eval,ih]
    constructor
    · rintro (⟨i,h,g⟩|g)
      · exact ⟨i,by omega,g⟩
      · exact ⟨k,by omega,g⟩
    · rintro ⟨i,h,g⟩
      by_cases e : i=k
      · exact .inr (e ▸ g)
      · exact .inl ⟨i,by omega,g⟩

theorem tr_iff (w : Val Nat) (a : Formula) (x : Fin k) :
    eval w (tr k a x.val) ↔ holds (fun i : Fin k => w i.val) a x := by
  induction a generalizing x with
  | top | bot | pos _ | neg _ => rfl
  | both a b l r => exact and_congr (l x) (r x)
  | either a b l r => exact or_congr (l x) (r x)
  | box a ih =>
    rw [tr,allOf_iff,holds]
    exact ⟨fun p y => (ih y).mp (p y.val y.isLt),
      fun p i b => (ih ⟨i,b⟩).mpr (p ⟨i,b⟩)⟩
  | dia a ih =>
    rw [tr,anyOf_iff,holds]
    exact ⟨fun ⟨i,b,h⟩ => ⟨_,(ih ⟨i,b⟩).mp h⟩,
      fun ⟨y,h⟩ => ⟨y.val,y.isLt,(ih y).mpr h⟩⟩

theorem from_SAT {a : Formula} (b : 0 < k) (h : SAT a k) : AtSize a k := by
  obtain ⟨w,p⟩ := h
  exact ⟨_,_,(tr_iff w a (⟨0,b⟩ : Fin k)).mp p⟩

theorem tr_size (n k : Nat) (b : 0 < k) : SAT (chain n) k ↔ n < k := by
  refine ⟨fun p => (exact_size ..).mp (from_SAT b p),fun h => ?_⟩
  let w : Val Nat := fun i p => p < min n i
  exact ⟨w,(tr_iff w _ (⟨0,b⟩ : Fin k)).mpr (realize h)⟩

/-- The implication from satisfiability to the printed
bounded SAT translation in Theorem 2 fails for every n at least two. -/
theorem translation_fails (n : Nat) (b : 2 ≤ n) :
    Sat (chain n) ∧ ¬ SAT (chain n) (dd (chain n)+1) := by
  have e := (chain_stats n (by omega)).2.2.2
  rw [e,tr_size n 2 (by decide)]
  exact ⟨sat_chain _,by omega⟩


/- In a box, different worlds can choose different disjuncts. Keep both
budgets there. A diamond can pick one fixed witness across all worlds.
Below that diamond it is again enough to pay for one chosen disjunct. -/
def cost (shared : Bool) : Formula → Nat
  | top | bot | pos _ | neg _ => 0
  | both a b => cost shared a + cost shared b
  | either a b =>
      if shared then cost shared a + cost shared b else max (cost shared a) (cost shared b)
  | box a => cost true a
  | dia a => 1 + cost false a

/-- A sufficient syntactic restriction for the original bound.
At every disjunction whose nearest modal ancestor is a box,
at most one side may have nonzero degree. -/
def Safe (shared : Bool) : Formula → Prop
  | top | bot | pos _ | neg _ => True
  | both a b => Safe shared a ∧ Safe shared b
  | either a b => Safe shared a ∧ Safe shared b ∧
      (shared = true → dd a = 0 ∨ dd b = 0)
  | box a => Safe true a
  | dia a => Safe false a

theorem safe_cost (a : Formula) (b : Bool) (s : Safe b a) : cost b a = dd a := by
  induction a generalizing b with
  | top | bot | pos _ | neg _ => rfl
  | both a c l r => rw [cost,dd,l b s.1,r b s.2]
  | either a c l r =>
    rw [cost,dd,l b s.1,r b s.2.1]
    cases b with
    | false => rfl
    | true =>
      rcases s.2.2 rfl with h|h <;> simp [h]
  | box _ ih => exact ih true s
  | dia _ ih => rw [cost,dd,ih false s]

theorem cost_bounds (a : Formula) (b : Bool) :
    dd a ≤ cost b a ∧ cost b a ≤ diamonds a := by
  induction a generalizing b with
  | top | bot | pos _ | neg _ => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | both a c l r =>
    have := l b
    have := r b
    rw [dd,cost,diamonds]
    omega
  | either a c l r =>
    have := l b
    have := r b
    rw [dd,cost,diamonds]
    split <;> omega
  | box _ ih => exact ih true
  | dia _ ih =>
    have := ih false
    rw [dd,cost,diamonds]
    omega

def Covers {U : Type} (xs : List W) (f : U → W) :=
  ∀ y, y ∈ xs → ∃ j, f j = y

theorem cover_append {U : Type} {xs ys : List W} {f : U → W}
    (h : Covers (xs ++ ys) f) : Covers xs f ∧ Covers ys f := by
  induction xs with
  | nil => exact ⟨(fun _ m => nomatch m),h⟩
  | cons a xs ih =>
    have t := ih (fun _ m => h _ (.tail a m))
    refine ⟨fun y m => ?_,t.2⟩
    rcases List.mem_cons.mp m with rfl|e
    · exact h _ (.head _)
    · exact t.1 y e

/-- All points when shared is true, only the specified point otherwise.
Every relabelling that includes the recorded witnesses preserves truth
in the required direction. Repeated worlds are harmless. -/
def Keeps (v : Val W) (a : Formula) (x : W) (shared : Bool) (xs : List W) :=
  ∀ {U : Type} (f : U → W), Covers xs f →
  ∀ i, (shared = true ∨ f i = x) → holds v a (f i) → holds (fun j => v (f j)) a i

theorem support (v : Val W) (a : Formula) (x : W) (b : Bool) :
    ∃ xs, xs.length ≤ cost b a ∧ Keeps v a x b xs := by
  induction a generalizing x b with
  | top | bot | pos _ | neg _ =>
    exact ⟨[],Nat.le_refl _,fun _ _ _ _ p => p⟩
  | both a c l r =>
    obtain ⟨xs,h,u⟩ := l x b
    obtain ⟨ys,k,w⟩ := r x b
    refine ⟨xs ++ ys,by rw [List.length_append,cost];exact Nat.add_le_add h k,?_⟩
    intro U f m i e p
    obtain ⟨d,g⟩ := cover_append m
    exact ⟨u f d i e p.1,w f g i e p.2⟩
  | either a c l r =>
    cases b with
    | true =>
      obtain ⟨xs,h,u⟩ := l x true
      obtain ⟨ys,k,w⟩ := r x true
      refine ⟨xs ++ ys,by rw [List.length_append];exact Nat.add_le_add h k,?_⟩
      intro U f m i e p
      obtain ⟨d,g⟩ := cover_append m
      exact Or.imp (u f d i e) (w f g i e) p
    | false =>
      by_cases p : holds v a x
      · obtain ⟨xs,h,u⟩ := l x false
        refine ⟨xs,Nat.le_trans h (Nat.le_max_left ..),?_⟩
        intro U f m i e _
        have j := e.resolve_left (by decide)
        exact Or.inl (u f m i e (j.symm ▸ p))
      · obtain ⟨ys,k,w⟩ := r x false
        refine ⟨ys,Nat.le_trans k (Nat.le_max_right ..),?_⟩
        intro U f m i e g
        have j := e.resolve_left (by decide)
        exact Or.inr (w f m i e (Or.resolve_left g (fun q => p (j ▸ q))))
  | box a ih =>
    obtain ⟨xs,h,u⟩ := ih x true
    refine ⟨xs,h,?_⟩
    intro U f m i _ p j
    exact u f m j (.inl rfl) (p (f j))
  | dia a ih =>
    by_cases d : ∃ y, holds v a y
    · obtain ⟨y,p⟩ := d
      obtain ⟨xs,h,u⟩ := ih y false
      refine ⟨y::xs,by rw [List.length_cons,cost];omega,?_⟩
      intro U f m i _ _
      obtain ⟨j,e⟩ := m y (.head _)
      exact ⟨j,u f (fun _ g => m _ (.tail _ g)) j (.inr e) (e.symm ▸ p)⟩
    · exact ⟨[],Nat.zero_le _,fun _ _ _ _ p => False.elim (d p)⟩


/-- The world count can be padded to any k above the corrected cost. -/
theorem bounded_SAT (a : Formula) (k : Nat) (b : cost false a < k) :
    Sat a ↔ SAT a k := by
  constructor
  · rintro ⟨W,v,x,p⟩
    obtain ⟨xs,h,u⟩ := support v a x false
    let f (i : Nat) := if l : i < (x::xs).length then (x::xs).get ⟨i,l⟩ else x
    let g : Fin k → W := fun i => f i.val
    have m : Covers xs g := by
      intro y z
      obtain ⟨j,e⟩ := List.get_of_mem (List.mem_cons_of_mem x z)
      have l := j.isLt
      have q : (x::xs).length ≤ k := by rw [List.length_cons];omega
      refine ⟨⟨j.val,Nat.lt_of_lt_of_le l q⟩,?_⟩
      simp only [g,f,dif_pos l]
      exact e
    let o : Fin k := ⟨0,by omega⟩
    have e : g o = x := by
      have t : 0 < (x::xs).length := Nat.zero_lt_succ _
      simp only [g,o,f,dif_pos t]
      rfl
    refine ⟨fun i => v (f i),(tr_iff (fun i => v (f i)) a o).mpr ?_⟩
    exact u g m o (.inr e) (e.symm ▸ p)
  · intro s
    obtain ⟨v,x,p⟩ := from_SAT (by omega) s
    exact ⟨_,v,x,p⟩

theorem corrected (a : Formula) : Sat a ↔ SAT a (cost false a+1) :=
  bounded_SAT a _ (Nat.lt_succ_self _)

theorem safe_degree (a : Formula) (h : Safe false a) : Sat a ↔ SAT a (dd a+1) := by
  rw [← safe_cost a false h]
  exact corrected a

theorem occurrence_bound (a : Formula) : Sat a ↔ SAT a (diamonds a+1) :=
  bounded_SAT a _ (Nat.lt_succ_of_le (cost_bounds a false).2)

/-- The modal-depth-one fragment satisfies the restriction, regardless
of how many boxes and diamonds occur side by side. -/
theorem shallow_safe (a : Formula) (b : Bool)
    (h : depth a ≤ (if b then 0 else 1)) : Safe b a ∧ (b = true → dd a = 0) := by
  induction a generalizing b with
  | top | bot | pos _ | neg _ => exact ⟨True.intro,fun _ => rfl⟩
  | both a c l r =>
    obtain ⟨p,q⟩ := Nat.max_le.mp h
    obtain ⟨e,g⟩ := l b p
    obtain ⟨f,k⟩ := r b q
    exact ⟨⟨e,f⟩,fun z => by rw [dd,g z,k z]⟩
  | either a c l r =>
    obtain ⟨p,q⟩ := Nat.max_le.mp h
    obtain ⟨e,g⟩ := l b p
    obtain ⟨f,k⟩ := r b q
    exact ⟨⟨e,f,fun z => .inl (g z)⟩,fun z => by rw [dd,g z,k z];rfl⟩
  | box a ih =>
    rw [depth] at h
    cases b with
    | true => exact False.elim (Nat.not_succ_le_zero _ h)
    | false => exact ⟨(ih true (Nat.le_of_succ_le_succ h)).1,fun e => nomatch e⟩
  | dia a ih =>
    rw [depth] at h
    cases b with
    | true => exact False.elim (Nat.not_succ_le_zero _ h)
    | false => exact ⟨(ih false (Nat.le_trans (Nat.le_succ _) h)).1,fun e => nomatch e⟩

theorem shallow_degree (a : Formula) (h : depth a ≤ 1) : Sat a ↔ SAT a (dd a+1) :=
  safe_degree a (shallow_safe a false h).1

/-- The occurrence bound and corrected cost are simultaneously tight
on the chain, including the extra world for the designated point. -/
theorem tight (n : Nat) (b : 0 < n) :
    cost false (chain n) = diamonds (chain n) ∧
    (∀ k, 0 < k → (SAT (chain n) k ↔ diamonds (chain n) < k)) := by
  have d := (chain_stats n b).2.2.1
  have u := (cost_bounds (chain n) false).2
  have v := (tr_size n _ (Nat.zero_lt_succ _)).mp
    ((corrected (chain n)).mp (sat_chain n))
  exact ⟨by omega,fun k p => d.symm ▸ tr_size n k p⟩

/- A separate bound from the propositional alphabet. Number each
possible valuation by the bits on which it differs from the root. -/
open Classical

noncomputable def index (v : Val W) (x y : W) : Nat → Nat
  | 0 => 0
  | p+1 => if v x p ↔ v y p then index v x y p else index v x y p + 2^p

theorem index_lt (v : Val W) (x y : W) (p : Nat) : index v x y p < 2^p := by
  induction p with
  | zero => exact Nat.zero_lt_succ _
  | succ p ih =>
    rw [index,Nat.pow_succ]
    split <;> omega

theorem index_root (v : Val W) (x : W) (p : Nat) : index v x x p = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [index,ih]

theorem index_eq (v : Val W) (x y z : W) (p : Nat)
    (e : index v x y p = index v x z p) : ∀ i, i < p → (v y i ↔ v z i) := by
  induction p with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ p ih =>
    have l := index_lt v x y p
    have r := index_lt v x z p
    rw [index,index] at e
    have h : index v x y p = index v x z p := by
      split at e <;> split at e <;> omega
    intro i b
    by_cases u : i=p
    · subst i
      split at e <;> split at e
      · rename_i q w
        exact q.symm.trans w
      · omega
      · omega
      · rename_i q w
        by_cases a : v x p <;> by_cases d : v y p <;> by_cases f : v z p <;>
          simp [a,d,f] at q w ⊢
    · exact ih h i (by omega)


theorem by_values {U : Type} (v : Val W) (f : U → W) (p : Nat)
    (cover : ∀ y, ∃ j, ∀ t, t < p → (v (f j) t ↔ v y t))
    (a : Formula) (b : width a ≤ p) (y : W) (j : U)
    (e : ∀ t, t < p → (v (f j) t ↔ v y t)) :
    holds v a y → holds (fun i => v (f i)) a j := by
  induction a generalizing y j with
  | top | bot => exact id
  | pos i => exact (e i b).mpr
  | neg i => exact (not_congr (e i b)).mpr
  | both _ _ l r =>
    obtain ⟨u,w⟩ := Nat.max_le.mp b
    exact fun h => ⟨l u y j e h.1,r w y j e h.2⟩
  | either _ _ l r =>
    obtain ⟨u,w⟩ := Nat.max_le.mp b
    exact Or.imp (l u y j e) (r w y j e)
  | box _ ih =>
    exact fun h i => ih b (f i) i (fun _ _ => Iff.rfl) (h (f i))
  | dia _ ih =>
    rintro ⟨z,h⟩
    obtain ⟨i,d⟩ := cover z
    exact ⟨i,ih b z i d h⟩

theorem alphabet_bound (a : Formula) (p k : Nat) (w : width a ≤ p) (b : 2^p ≤ k) :
    Sat a ↔ SAT a k := by
  have l : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos p) b
  constructor
  · rintro ⟨W,v,x,h⟩
    have pick (i : Nat) : ∃ z, ∀ y, index v x y p = i → index v x z p = i := by
      by_cases c : ∃ y, index v x y p = i
      · exact ⟨c.choose,fun _ _ => c.choose_spec⟩
      · exact ⟨x,fun y e => False.elim (c ⟨y,e⟩)⟩
    let f (i : Nat) := (pick i).choose
    let g : Fin k → W := fun i => f i.val
    have rep : ∀ y, ∃ j, ∀ t, t < p → (v (g j) t ↔ v y t) := by
      intro y
      let i : Fin k := ⟨index v x y p,Nat.lt_of_lt_of_le (index_lt ..) b⟩
      exact ⟨i,index_eq v x _ _ p ((pick i.val).choose_spec y rfl)⟩
    let o : Fin k := ⟨0,l⟩
    have d : index v x (g o) p = index v x x p :=
      ((pick 0).choose_spec x (index_root ..)).trans (index_root ..).symm
    exact ⟨fun i => v (f i),(tr_iff (fun i => v (f i)) a o).mpr
      (by_values v g p rep a w x o (index_eq v x _ _ p d) h)⟩
  · intro s
    obtain ⟨v,x,h⟩ := from_SAT l s
    exact ⟨_,v,x,h⟩

theorem zero_iff (a : Formula) : dd a = 0 ↔ diamonds a = 0 := by
  induction a with
  | top | bot | pos _ | neg _ => exact Iff.rfl
  | box _ ih => exact ih
  | dia _ _ => rw [dd,diamonds];omega
  | both _ _ l r | either _ _ l r => rw [dd,diamonds];omega

theorem small_degree (a : Formula) (b : width a ≤ 1 ∨ diamonds a ≤ 1) :
    Sat a ↔ SAT a (dd a+1) := by
  by_cases z : dd a = 0
  · have d := (zero_iff a).mp z
    exact bounded_SAT a _ (by have := (cost_bounds a false).2;omega)
  rcases b with h|h
  · exact alphabet_bound a 1 _ h (by simp;omega)
  · exact bounded_SAT a _ (by have := (cost_bounds a false).2;omega)

/-- Sharp validity range for rectangular resource restrictions.
The same two-letter formula works beyond all three thresholds. -/
theorem budget_iff (p d q : Nat) :
    (∀ a, width a ≤ p → depth a ≤ d → diamonds a ≤ q →
      (Sat a ↔ SAT a (dd a+1))) ↔ p ≤ 1 ∨ d ≤ 1 ∨ q ≤ 1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have s := chain_stats 2 (by decide)
    have t := translation_fails 2 (by decide)
    exact t.2 ((h (chain 2) (by omega) (by omega) (by omega)).mp t.1)
  · intro b a l m u
    rcases b with c | c | c
    · exact small_degree a (.inl (Nat.le_trans l c))
    · exact shallow_degree a (Nat.le_trans m c)
    · exact small_degree a (.inr (Nat.le_trans u c))

end Foundations.S5Degree

