import SampleThreshold
set_option autoImplicit false

namespace Foundations.FibSplit
open Recall Recall.BForm Encoding BinaryTree Blocks LinearSplit
variable {H : Type} {s : Slice H} {v : Val H} {h g w : H} {t k : Nat}

/-- An occurrence of p fixes its whole class, every class can see a false
    value two steps later, and a false value is followed by a true one. -/
def formula : BForm :=
  let p := atom 0
  box (always (conj (implies p (box p))
    (conj (neg (box (next (next p)))) (implies (neg p) (next p)))))

theorem shape : (scopes formula).length=3 ∧ depth formula=2 ∧ BitSyntax.extent formula=1 :=
  ⟨rfl,rfl,rfl⟩

theorem laws (e : dst s v formula 0 h) (r : s 0 h g) (t : Nat) :
    (v 0 t g → ∀ w, s t g w → v 0 t w) ∧
    (∃ w, s t g w ∧ ¬v 0 (t+2) w) ∧ (¬v 0 t g → v 0 (t+1) g) := by
  have a := (glob ..).mp (e g r) t (Nat.zero_le _)
  refine ⟨(imp ..).mp a.1,?_,(imp ..).mp a.2.2⟩
  apply Classical.byContradiction
  intro b
  exact a.2.1 fun w u => Classical.byContradiction fun n => b ⟨w,u,n⟩

theorem root (m : Memory s) (r : s 0 h g) (u : s t g w) : s 0 h w :=
  (m.eqv 0).trans r (past m 0 t _ _ (Nat.zero_le _) u)

theorem next_true (m : Memory s) (e : dst s v formula 0 h) (r : s 0 h g) (t : Nat) :
    ∃ w, s t g w ∧ v 0 (t+1) w := by
  obtain ⟨w,u,a⟩ := (laws e r t).2.1
  exact ⟨w,u,Classical.byContradiction fun f =>
    a ((laws e (root m r u) (t+1)).2.2 f)⟩

/-- Every class in the initial class has two distinct descendants within two ticks. -/
theorem fork (m : Memory s) (e : dst s v formula 0 h) (r : s 0 h g) (t : Nat) :
    ∃ a b, s t g a ∧ s t g b ∧ ¬s (t+2) a b := by
  obtain ⟨a,u,p⟩ := next_true m e r (t+1)
  obtain ⟨b,q,f⟩ := (laws e r t).2.1
  exact ⟨a,b,m.back t g a u,q,fun i => f ((laws e (root m r u) _).1 p b i)⟩

theorem split (m : Memory s) (e : dst s v formula 0 h) : Sharp.Splits s h := by
  intro g r t
  obtain ⟨a,b,x,y,d⟩ := fork m e r t
  by_cases z : s (t+2) g a
  · exact ⟨t+2,b,by omega,y,fun u => d ((m.eqv _).trans ((m.eqv _).symm z) u)⟩
  · exact ⟨t+2,a,by omega,x,z⟩

/-- Fibonacci numbers shifted by one, so that both initial widths are 1. -/
def width : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => width (n+1) + width n

private theorem pair {P : Nat → Prop} (a : P 0) (b : P 1)
    (step : ∀ n, P n → P (n+1) → P (n+2)) (n : Nat) : P n := by
  have both : P n ∧ P (n+1) := by
    induction n with
    | zero => exact ⟨a,b⟩
    | succ n ih => exact ⟨ih.2,step n ih.1 ih.2⟩
  exact both.1

def Reps (s : Slice H) (h : H) (t k : Nat) :=
  ∃ f : Fin k → H, (∀ i, s 0 h (f i)) ∧ ∀ i j, s t (f i) (f j) → i=j

theorem single (m : Memory s) (h : H) (t : Nat) : Reps s h t 1 :=
  ⟨fun _ => h,fun _ => (m.eqv 0).refl _, fun _ _ _ => Fin.ext (by omega)⟩

/-- True descendants indexed by the previous layer and false descendants
    indexed by the layer before it lie in disjoint classes. -/
theorem add (m : Memory s) (e : dst s v formula 0 h) {a b : Nat}
    (l : Reps s h t a) (r : Reps s h (t+1) b) : Reps s h (t+2) (b+a) := by
  obtain ⟨x,rx,dx⟩ := l
  obtain ⟨y,ry,dy⟩ := r
  let no (i : Fin a) := Classical.choose (laws e (rx i) t).2.1
  let yes (j : Fin b) := Classical.choose (next_true m e (ry j) (t+1))
  have nx (i : Fin a) : s t (x i) (no i) ∧ ¬v 0 (t+2) (no i) :=
    Classical.choose_spec (laws e (rx i) t).2.1
  have yy (j : Fin b) : s (t+1) (y j) (yes j) ∧ v 0 (t+2) (yes j) :=
    Classical.choose_spec (next_true m e (ry j) (t+1))
  have d (j : Fin b) (i : Fin a) : ¬s (t+2) (yes j) (no i) :=
    fun c => (nx i).2 ((laws e (root m (ry j) (yy j).1) _).1 (yy j).2 _ c)
  let f (i : Fin (b+a)) := if u : i.val < b then yes ⟨i.val,u⟩ else no ⟨i.val-b,by omega⟩
  refine ⟨f,fun i => ?_,fun i j c => ?_⟩
  · dsimp only [f]
    split
    · exact root m (ry _) (yy _).1
    · exact root m (rx _) (nx _).1
  · dsimp only [f] at c
    split at c <;> split at c
    · have z := congrArg Fin.val (dy _ _ ((m.eqv _).trans (yy _).1
        ((m.eqv _).trans (m.back (t+1) _ _ c) ((m.eqv _).symm (yy _).1))))
      exact Fin.ext z
    · exact False.elim (d _ _ c)
    · exact False.elim (d _ _ ((m.eqv _).symm c))
    · have z := congrArg Fin.val (dx _ _ ((m.eqv _).trans (nx _).1
        ((m.eqv _).trans (m.back t _ _ (m.back (t+1) _ _ c)) ((m.eqv _).symm (nx _).1))))
      dsimp only at z
      exact Fin.ext (by omega)

theorem representatives (m : Memory s) (e : dst s v formula 0 h) (t : Nat) :
    Reps s h t (width t) := by
  apply pair (P:=fun n => Reps s h n (width n)) (single m h 0) (single m h 1) _ t
  intro n l r
  rw [width]
  exact add m e l r

theorem lower (m : Memory s) (e : dst s v formula 0 h) (q : AtMost s h t k) :
    width t ≤ k := by
  obtain ⟨f,r,d⟩ := representatives m e t
  obtain ⟨g,u⟩ := q
  exact limit_of_injection (fun i => g (f i)) fun i j a => d i j ((u _ _ (r i) (r j)).mpr a)

/-- Infinite bit sequences beginning with false and having no consecutive false bits. -/
def Run := {x : Nat → Bool // x 0=false ∧ ∀ i, x i=false → x (i+1)=true}

def bit (g : Run) (n : Nat) := g.val n

theorem first (g : Run) : bit g 0=false := g.property.1
theorem rule (g : Run) (n : Nat) : bit g n=false → bit g (n+1)=true := g.property.2 n
theorem second (g : Run) : bit g 1=true := rule g 0 (first g)
theorem before {g : Run} {n : Nat} (f : bit g (n+1)=false) : bit g n=true := by
  cases a : bit g n with
  | false => exact Bool.noConfusion ((rule g n a).symm.trans f)
  | true => rfl

def base : Run :=
  ⟨fun i => decide (0<i), rfl, fun i _ => decide_eq_true (Nat.succ_pos i)⟩

def agree : Slice Run := fun t g w => ∀ j, j≤t → bit g j=bit w j
def values : Val Run := fun _ t g => bit g t=true

theorem memory : Memory agree :=
  ⟨fun _ => ⟨fun _ _ _ => rfl,fun a j u => (a j u).symm,
    fun a b j u => (a j u).trans (b j u)⟩,fun _ _ _ a j u => a j u.step⟩

theorem link (g w : Run) (t : Nat) :
    agree (t+1) g w ↔ agree t g w ∧ bit g (t+1)=bit w (t+1) := by
  refine ⟨fun u => ⟨memory.back t _ _ u,u _ (Nat.le_refl _)⟩,?_⟩
  rintro ⟨u,b⟩ j a
  rcases Nat.eq_or_lt_of_le a with rfl|q
  · exact b
  · exact u _ (Nat.le_of_lt_succ q)

theorem extend_false (g : Run) (t : Nat) : ∃ w, agree t g w ∧ bit w (t+2)=false := by
  let x := fun i : Nat => if i≤t then bit g i else decide (i≠t+2)
  have r : ∀ i, x i=false → x (i+1)=true := by
    intro i a
    dsimp only [x] at *
    by_cases b : i+1≤t
    · rw [if_pos b]
      rw [if_pos (by omega : i≤t)] at a
      exact rule g i a
    rw [if_neg b]
    apply decide_eq_true
    intro z
    rw [if_neg (by omega : ¬i≤t),decide_eq_true (by omega : i≠t+2)] at a
    exact Bool.noConfusion a
  let w : Run := ⟨x,by simp [x,first],r⟩
  refine ⟨w,fun j u => ?_,?_⟩
  · change bit g j=x j
    exact (if_pos u).symm
  · change x (t+2)=false
    simp [x,show ¬t+2≤t by omega]

theorem model (h : Run) : dst agree values formula 0 h := by
  intro g _
  apply (glob ..).mpr
  intro n _
  refine ⟨(imp ..).mpr ?_,?_,(imp ..).mpr ?_⟩
  · intro p w u
    exact (u _ (Nat.le_refl _)).symm.trans p
  · obtain ⟨w,u,f⟩ := extend_false g n
    exact fun b => Bool.noConfusion (f.symm.trans (b w u))
  · intro d
    apply rule
    cases a : bit g n with
    | false => rfl
    | true => exact False.elim (d a)

/-- The true block uses the whole preceding range. A final false bit
    implies that the penultimate bit is true, so its index skips two layers. -/
def index : Nat → Run → Nat
  | 0,_ => 0
  | 1,_ => 0
  | n+2,g => if bit g (n+2)=true then index (n+1) g else width (n+1)+index n g

theorem bound (t : Nat) (g : Run) : index t g < width t := by
  apply pair (P:=fun n => index n g < width n) (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) _ t
  intro n a b
  rw [index,width]
  split <;> omega

theorem index_eq (t : Nat) (g w : Run) : agree t g w ↔ index t g=index t w := by
  have z : agree 0 g w := by
    intro j u
    rw [Nat.eq_zero_of_le_zero u,first,first]
  apply pair (P:=fun n => agree n g w ↔ index n g=index n w)
    ⟨fun _ => rfl,fun _ => z⟩
    ⟨fun _ => rfl,fun _ => (link g w 0).mpr ⟨z,(second g).trans (second w).symm⟩⟩ _ t
  intro n a b
  have p := bound (n+1) g
  have q := bound (n+1) w
  rw [link g w (n+1),index,index]
  cases x : bit g (n+2) <;> cases y : bit w (n+2)
  · rw [link g w n, before x, before y]
    simp [a]
    omega
  · simp
    omega
  · simp
    omega
  · simp [b]

theorem upper (h : Run) (t : Nat) : AtMost agree h t (width t) := by
  refine ⟨fun g => ⟨index t g,bound t g⟩,fun g w _ _ => ?_⟩
  exact (index_eq t g w).trans ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩

theorem exact_model :
    Memory agree ∧ dst agree values formula 0 base ∧
      ∀ t, AtMost agree base t (width t) ∧ ∀ k, AtMost agree base t k → width t≤k :=
  ⟨memory,model base,fun t => ⟨upper base t,fun _ q => lower memory (model base) q⟩⟩

theorem increasing (n : Nat) : width n ≤ width (n+1) := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_add_right (width (n+1)) (width n)

theorem exponential (n : Nat) : 2^n ≤ width (n*2) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := increasing (n*2)
    rw [Nat.succ_mul,width,Nat.pow_succ]
    omega

theorem growth (C : Nat) : 1+((C+C+4)*2)*C < 2^(C+C+4) := by
  have b := Nat.mul_le_mul (Bridge.exp C) (Bridge.exp C)
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at b ⊢
  rw [Nat.mul_assoc C 2 C,Nat.mul_comm 2 C,← Nat.mul_assoc C C 2]
  have z := Nat.zero_le (C*C)
  omega

theorem beyond (m : Memory s) (e : dst s v formula 0 h) : SampleThreshold.Beyond s h := by
  intro C
  exact ⟨(C+C+4)*2, fun q => Nat.not_le_of_lt (growth C)
    (Nat.le_trans (exponential _) (lower m e q))⟩

/-- The same formula witnesses both lower thresholds. -/
theorem attained : Sharp.Forces formula ∧ SampleThreshold.Forces formula :=
  ⟨⟨⟨Run,agree,values,base,memory,model base⟩, fun m e => split m e⟩,
   ⟨⟨Run,agree,values,base,memory,model base⟩, fun m e => beyond m e⟩⟩

theorem exact_budget (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ Sharp.Forces a ∧
      SampleThreshold.Forces a ∧ (scopes a).length≤k) ↔ 3≤k := by
  constructor
  · rintro ⟨_,_,_,q,_,b⟩
    exact Nat.le_trans (Sharp.minimum q) b
  · intro b
    exact ⟨formula,shape.2.2,shape.2.1,attained.1,attained.2,shape.1.symm ▸ b⟩

end Foundations.FibSplit
