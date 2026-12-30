import UniversalBoundaries
/-!
# Binary coding of simultaneous counterexamples
At most j negative occurrences can be tested at a cost j+1+r
whenever j < 2^r. Zero is reserved for the default continuation.
-/
set_option autoImplicit false
namespace Foundations.LogCheck
open Recall Recall.BForm BinaryTree ThreeSingle FoundationsCheck Blocks Classical
variable {H : Type} {s : Slice H} {v : Val H} {h x y : H} {t i j k r : Nat}

def tag (i : Nat) : Nat → BForm
  | 0 => truth
  | n+1 => conj (tag i n) (if i.testBit n then atom n else neg (atom n))

def bits : Nat → BForm
  | 0 => truth
  | n+1 => conj (bits n) (implies (atom n) (box (atom n)))

def Matches (v : Val H) (t : Nat) (x : H) (i r : Nat) :=
  ∀ b, b<r → (v b t x ↔ i.testBit b=true)

theorem tags (i r : Nat) : dst s v (tag i r) t x ↔ Matches v t x i r := by
  induction r with
  | zero => exact ⟨fun _ b u => False.elim (Nat.not_lt_zero b u),fun _ z => z.2 z.1⟩
  | succ r ih =>
    have step : dst s v (if i.testBit r then atom r else neg (atom r)) t x ↔
        (v r t x ↔ i.testBit r=true) := by cases i.testBit r <;> simp [dst]
    simp only [tag,dst,ih,step]
    constructor
    · rintro ⟨l,w⟩ b q
      by_cases d : b=r
      · exact d.symm ▸ w
      exact l b (by omega)
    exact fun u => ⟨fun b z => u b (by omega),u r (by omega)⟩

theorem matches_unique (a : Matches v t x i r) (b : Matches v t x j r)
    (d : i<2^r) (e : j<2^r) : i=j := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases l : n<r
  · exact Bool.eq_iff_iff.mpr ((a n l).symm.trans (b n l))
  have u := Nat.pow_le_pow_of_le_right (by decide : 0<2) (Nat.le_of_not_lt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d u),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e u)]

theorem sync (r : Nat) : dst s v (bits r) t x ↔
    ∀ i, i<r → v i t x → ∀ y, s t x y → v i t y := by
  induction r with
  | zero => exact ⟨fun _ b u => False.elim (Nat.not_lt_zero b u),fun _ z => z.2 z.1⟩
  | succ r ih =>
    rw [bits]
    change dst s v (bits r) t x ∧ dst s v (implies (atom r) (box (atom r))) t x ↔ _
    rw [ih,imp]
    constructor
    · rintro ⟨l,w⟩ b q
      by_cases d : b=r
      · subst b;exact w
      exact l b (by omega)
    exact fun u => ⟨fun b z => u b (by omega),u r (by omega)⟩

def asks (r : Nat) : Nat → BForm
  | 0 => truth
  | j+1 => conj (asks r j)
    (FibArity.possible (next (conj (tag (j+1) r) (next (always (tag 0 r))))))

def probe (j r : Nat) :=
  conj (always (tag 0 r)) (box (conj (sometimes (always (tag 0 r)))
    (always (conj (bits r) (asks r j)))))

theorem request (r j : Nat) : dst s v (asks r j) t x ↔
    ∀ i, i<j → ∃ y, s t x y ∧ Matches v (t+1) y (i+1) r ∧
      ∀ u, t+2≤u → Matches v u y 0 r := by
  induction j with
  | zero => exact ⟨fun _ b u => False.elim (Nat.not_lt_zero b u),fun _ z => z.2 z.1⟩
  | succ j ih =>
    simp only [asks,dst,ih]
    constructor
    · rintro ⟨l,w⟩ i q
      by_cases d : i=j
      · subst i
        apply Classical.byContradiction
        intro b
        exact w fun y e a => b ⟨y,e,(tags ..).mp a.1,fun u z =>
          (tags ..).mp ((glob ..).mp a.2 u z)⟩
      exact l i (by omega)
    intro u
    obtain ⟨y,e,c,f⟩ := u j (Nat.lt_succ_self _)
    exact ⟨fun i b => u i (by omega),fun w => w y e
      ⟨(tags ..).mpr c,(glob ..).mpr fun n d => (tags ..).mpr (f n d)⟩⟩

theorem resources (j r : Nat) :
    (scopes (probe j r)).length=j+1+r ∧ negCount true (probe j r)=j ∧
    Encoding.depth (probe j r)≤2 ∧ BitSyntax.extent (probe j r)≤max 1 r := by
  have a (i n : Nat) : scopes (tag i n)=[] ∧ Encoding.depth (tag i n)=0 ∧
      (∀ b, negCount b (tag i n)=0) ∧ BitSyntax.extent (tag i n)≤max 1 n := by
    induction n with
    | zero => simp [tag,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      cases w : i.testBit n <;>
        simp [tag,w,scopes,Encoding.depth,negCount,Encoding.embed,Definitions.limit,ih.1,ih.2.1,ih.2.2.1] <;> omega
  have b (n : Nat) : (scopes (bits n)).length=n ∧ Encoding.depth (bits n)≤1 ∧
      negCount true (bits n)=0 ∧ BitSyntax.extent (bits n)≤max 1 n := by
    induction n with
    | zero => simp [bits,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit]
    | succ n ih =>
      unfold BitSyntax.extent at *
      simp [bits,implies,scopes,Encoding.depth,negCount,Encoding.embed,Definitions.limit,ih.1,ih.2.2.1] <;> omega
  have c (n : Nat) : (scopes (asks r n)).length=n ∧ Encoding.depth (asks r n)≤1 ∧
      negCount true (asks r n)=n ∧ BitSyntax.extent (asks r n)≤max 1 r := by
    induction n with
    | zero => simp [asks,truth,scopes,Encoding.depth,negCount,BitSyntax.extent,Encoding.embed,Definitions.limit];omega
    | succ n ih =>
      have x := a (n+1) r
      have y := a 0 r
      unfold BitSyntax.extent at *
      simp [asks,FibArity.possible,always,truth,scopes,Encoding.depth,negCount,Encoding.embed,
        Definitions.limit,x.1,x.2.1,x.2.2.1,y.1,y.2.1,y.2.2.1,ih.1,ih.2.2.1] <;> omega
  have x := a 0 r
  have y := b r
  have z := c j
  unfold BitSyntax.extent at *
  simp [probe,always,sometimes,truth,scopes,Encoding.depth,negCount,Encoding.embed,
    Definitions.limit,x.1,x.2.1,x.2.2.1,y.1,y.2.2.1,z.1,z.2.2.1] <;> omega

def decode (v : Val H) (r : Nat) : Val H
  | 0,t,x => ¬Matches v t x 0 r
  | i+1,t,x => Matches v t x (i+1) r

theorem decode_tag (u : i+1<2^r) :
    dst s (decode v r) (label i) t x ↔ Matches v t x (i+1) r := by
  refine ⟨fun e => e.2,fun b => ⟨(zeros_iff _).mpr ⟨?_,?_⟩,b⟩⟩
  · exact fun a => Nat.succ_ne_zero i (matches_unique b a u (by omega))
  · intro l k a
    have d := matches_unique b (show Matches v t x (l+1) r from a) u (by omega)
    omega

theorem convert (m : Memory s) (z : j<2^r) (p : dst s v (probe j r) 0 h) :
    dst s (decode v r) (NegativeBudget.check j) 0 h := by
  have g (a : H) (d : s 0 h a) (t : Nat) :=
    (glob ..).mp (p.2 a d).2 t (Nat.zero_le _)
  refine ⟨(glob ..).mpr fun n e b => b ((tags ..).mp ((glob ..).mp p.1 n e)),?_⟩
  intro x d
  obtain ⟨a,l,c⟩ := (eventually ..).mp (p.2 x d).1
  refine ⟨(eventually ..).mpr ⟨a,l,(glob ..).mpr fun n e b =>
     b ((tags ..).mp ((glob ..).mp c n e))⟩,(glob ..).mpr ?_⟩
  intro t _
  apply (NegativeBudget.each ..).mpr
  intro i u
  have b : i+1<2^r := by omega
  obtain ⟨y,e,w,f⟩ := (request ..).mp (g x d t).2 i u
  refine (NegativeBudget.req ..).mpr ⟨?_,y,e,(decode_tag b).mpr w,fun a k l => l (f _ (by omega))⟩
  intro q a l
  apply (decode_tag b).mpr
  intro n k
  have x1 := (sync ..).mp (g x d t).1 n k
  have x2 := (sync ..).mp (g a (FibSplit.root m d l) t).1 n k
  exact Iff.trans ⟨fun z => x2 z x ((m.eqv _).symm l),fun z => x1 z a l⟩
    ((decode_tag b).mp q n k)

def number : Option BForm → Nat
  | some (atom i) => i+1
  | _ => 0

def colors : Val Tree
  | _,0,_ => False
  | i,n+1,x => (number (x.val n)).testBit i=true

theorem blank (x : Tree) (l : x.val t=none) : Matches colors (t+1) x 0 r :=
  fun i _ => by simp only [colors,l,number]

theorem realized (j r : Nat) : dst T colors (probe j r) 0 root := by
  refine ⟨(glob ..).mpr ?_,?_⟩
  · rintro (_|n) _
    · exact (tags ..).mpr fun i _ => by simp [colors]
    exact (tags ..).mpr (blank _ rfl)
  intro x _
  obtain ⟨k,g⟩ := x.property
  refine ⟨(eventually ..).mpr ⟨k+1,Nat.zero_le _,(glob ..).mpr ?_⟩,(glob ..).mpr ?_⟩
  · rintro (_|n) h
    · omega
    exact (tags ..).mpr (blank _ (g n (by omega)))
  intro t _
  refine ⟨(sync ..).mpr ?_,(request ..).mpr ?_⟩
  · intro i _ a y d
    cases t with
    | zero => exact a
    | succ t => simpa only [colors,d t (Nat.lt_succ_self t)] using a
  intro i _
  let y := reroute x t (atom i)
  refine ⟨y,fun _ b => (if_pos b).symm,fun n _ => ?_,?_⟩
  · simp [y,colors,reroute,number]
  rintro (_|n) l
  · omega
  exact blank _ (by simp [y,reroute,show ¬n<t by omega,show n≠t by omega])

theorem possible (j r : Nat) : FibExt.Sat (probe j r) :=
  ⟨Tree,T,colors,root,Tmem,realized j r⟩

theorem iff_negative (m : Memory s) (h : H) (z : j<2^r) :
    NegativeBudget.Universal s h j ↔ ∃ v, dst s v (probe j r) 0 h := by
  refine ⟨fun e => e _ (Nat.le_of_eq (resources j r).2.1) (possible j r),?_⟩
  rintro ⟨v,p⟩
  exact (NegativeBudget.criterion m h j).mpr ⟨_,convert m z p⟩

end Foundations.LogCheck
