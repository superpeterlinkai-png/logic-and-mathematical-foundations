import ThreeSingle
set_option autoImplicit false
namespace Foundations.NegativeBudget
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck ThreeSingle Classical
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {i j n k : Nat}

/-- A request names an entire next class, but reserves only one history
    whose mark becomes permanently false after that class. -/
def request (i : Nat) :=
  conj (implies (label i) (box (label i)))
    (FibArity.possible (next (conj (label i) (next (always (neg (atom 0)))))))
def all : Nat → BForm
  | 0 => truth
  | i+1 => conj (all i) (request i)
def check (k : Nat) :=
  conj (always (neg (atom 0)))
    (box (conj (sometimes (always (neg (atom 0)))) (always (all k))))

theorem req (i n : Nat) : dst s v (request i) n x ↔
    (dst s v (label i) n x → dst s v (box (label i)) n x) ∧
    ∃ y, s n x y ∧ dst s v (label i) (n+1) y ∧ ∀ j, n<j → ¬v 0 (j+1) y := by
  constructor
  · intro z
    refine ⟨(imp ..).mp z.1,?_⟩
    exact Classical.byContradiction fun e => z.2 fun y b d =>
      e ⟨y,b,d.1,fun j l => (glob ..).mp d.2 (j+1) (by omega)⟩
  · rintro ⟨p,y,b,d,l⟩
    refine ⟨(imp ..).mpr p,?_⟩
    intro e
    apply e y b
    refine ⟨d,(glob ..).mpr ?_⟩
    rintro (_|j) u
    · exact False.elim (Nat.not_succ_le_zero _ u)
    exact l j (by omega)

theorem each (k n : Nat) :
    dst s v (all k) n x ↔ ∀ i, i<k → dst s v (request i) n x := by
  induction k with
  | zero => exact ⟨fun _ i l => False.elim (Nat.not_lt_zero _ l),fun _ e => e.2 e.1⟩
  | succ k ih =>
    rw [all]
    change (dst s v (all k) n x ∧ dst s v (request k) n x) ↔ _
    rw [ih]
    exact ⟨fun ⟨e,g⟩ i u => by
      by_cases d : i=k
      · rw [d];exact g
      exact e i (by omega),fun b => ⟨fun i u => b i (by omega),b k (by omega)⟩⟩

theorem cost (k : Nat) :
    negCount true (check k)=k ∧ (scopes (check k)).length=2*k+1 ∧ Encoding.depth (check k)≤2 := by
  have l (i : Nat) : scopes (zeros i)=[] ∧ Encoding.depth (zeros i)=0 ∧
      ∀ b, negCount b (zeros i)=0 := by
    induction i with
    | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
    | succ i ih => simp [zeros,scopes,Encoding.depth,negCount,ih.1,ih.2.1,ih.2.2]
  have w : negCount true (all k)=k ∧ (scopes (all k)).length=2*k ∧ Encoding.depth (all k)≤1 := by
    induction k with
    | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨d,u,g⟩ := l k
      simp [all,request,FibArity.possible,FoundationsCheck.label,always,sometimes,truth,implies,negCount,
        scopes,Encoding.depth,d,u,g,ih.1,ih.2.1,Nat.mul_succ]
      omega
  simp [check,always,sometimes,truth,implies,negCount,scopes,Encoding.depth,w.1,w.2.1]
  omega

theorem possible (k : Nat) : FibExt.Sat (check k) := by
  refine ⟨Tree,T,paint,root,Tmem,(glob ..).mpr ?_,?_⟩
  · rintro (_|t) _
    · exact fun e => e
    exact fun e => e rfl
  intro x d
  refine ⟨paint_gamma stopMark (.inl rfl) x d,(glob ..).mpr ?_⟩
  intro n _
  refine (each ..).mpr ?_
  intro i _
  let y := reroute x n (atom i)
  refine (req ..).mpr ⟨?_,y,fun _ b => (if_pos b).symm,?_,?_⟩
  · intro b z j
    cases n with
    | zero => exact False.elim ((zeros_iff _).mp b.1).1
    | succ n =>
      have c := j n (Nat.lt_succ_self n)
      have w (r : Nat) : paint r (n+1) x ↔ paint r (n+1) z := by
        cases r <;> simp [paint,c]
      have d := (zeros_iff _).mp b.1
      exact ⟨(zeros_iff _).mpr ⟨(w 0).mp d.1,fun t h l => d.2 t h ((w _).mpr l)⟩,(w _).mp b.2⟩
  · have e : y.val n=some (atom i) := by simp [y,reroute]
    refine ⟨(zeros_iff _).mpr ⟨?_,?_⟩,e⟩
    · change y.val n≠none
      simp [e]
    · intro j b
      change y.val n≠some (atom j)
      simp [e,show i≠j by omega]
  · intro j b e
    exact e (by simp [y,reroute,show ¬j<n by omega,show j≠n by omega])

def Has (s : Slice H) (v : Val H) (x : H) (n i : Nat) :=
  dst s v (box (label i)) (n+1) x

noncomputable def read (s : Slice H) (v : Val H) (l : List BForm) (x : H) (n : Nat) :=
  if b : ∃ i, Has s v x n i then l.get? b.choose else none

variable {l : List BForm}
theorem blank (m : Memory s) (d : ¬v 0 (n+1) x) : read s v l x n=none := by
  have b : ¬∃ i, Has s v x n i := by
    rintro ⟨i,u⟩
    exact d ((zeros_iff _).mp (u x ((m.eqv _).refl _)).1).1
  exact dif_neg b

theorem filled (m : Memory s) (d : Has s v x n i) :
    read s v l x n=l.get? i := by
  have b : ∃ i, Has s v x n i := ⟨i,d⟩
  rw [read,dif_pos b]
  exact congrArg _ (label_unique (b.choose_spec x ((m.eqv _).refl _)) (d x ((m.eqv _).refl _)))

theorem same_read (m : Memory s) (d : s (n+1) x y) : read s v l x n=read s v l y n := by
  by_cases b : ∃ i, Has s v x n i
  · obtain ⟨i,e⟩ := b
    exact (filled m e).trans (filled m (i:=i) ((equal m d _ v).mp e)).symm
  have z : ¬∃ i, Has s v y n i := fun ⟨i,e⟩ => b ⟨i,(equal m d _ v).mpr e⟩
  rw [read,dif_neg b,read,dif_neg z]

theorem routes (m : Memory s) (e : dst s v (check k) 0 h) (u : l.length≤k) :
    ∃ p, Routes s h l p := by
  have b (x : H) (d : s 0 h x) : Modest (read s v l x) := by
    obtain ⟨n,_,g⟩ := (eventually ..).mp (e.2 x d).1
    exact ⟨n,fun j p => blank m ((glob ..).mp g (j+1) (by omega))⟩
  let p := fun x => if z : s 0 h x then (⟨read s v l x,b x z⟩ : Tree) else root
  have val (x : H) (d : s 0 h x) (n : Nat) : (p x).val n=read s v l x n := by
    simp only [p,dif_pos d]
  have forth (x : H) (d : s 0 h x) (n : Nat) (y : H) (q : s n x y) : T n (p x) (p y) := by
    intro j h'
    rw [val x d,val y (FibSplit.root m d q)]
    exact same_read m (earlier m q h')
  refine ⟨p,Subtype.eq (funext fun n => ?_),forth,?_⟩
  · rw [val h ((m.eqv _).refl _)]
    exact blank m ((glob ..).mp e.1 (n+1) (Nat.zero_le _))
  · intro x d n f g
    obtain ⟨i,w⟩ := List.mem_iff_get.mp g
    have z := (each ..).mp ((glob ..).mp (e.2 x d).2 n (Nat.zero_le _)) i.val (Nat.lt_of_lt_of_le i.isLt u)
    obtain ⟨y,j,w',r'⟩ := ((req ..).mp z).2
    have y0 := FibSplit.root m d j
    have l' := ((req ..).mp ((each ..).mp ((glob ..).mp (e.2 y y0).2 (n+1)
      (Nat.zero_le _)) i.val (Nat.lt_of_lt_of_le i.isLt u))).1 w'
    refine ⟨y,j,Subtype.eq (funext fun t => ?_)⟩
    by_cases q : t<n
    · exact (forth x d n y j t q).symm.trans (if_pos q).symm
    rw [val y (FibSplit.root m d j)]
    by_cases o : t=n
    · subst t
      rw [filled m (i:=i.val) l',List.get?_eq_some.mpr ⟨i.isLt,w⟩]
      simp [reroute]
    rw [blank m (r' t (by omega))]
    simp [reroute,q,o]

def Universal (s : Slice H) (h : H) (k : Nat) :=
  ∀ a, negCount true a≤k → FibExt.Sat a → ∃ v, dst s v a 0 h

theorem criterion (m : Memory s) (h : H) (k : Nat) :
    Universal s h k ↔ ∃ v, dst s v (check k) 0 h := by
  refine ⟨fun z => z _ (Nat.le_of_eq (cost k).1) (possible k),?_⟩
  rintro ⟨v,e⟩ a b z
  obtain ⟨p,c⟩ := routes m e (l:=demand true a) (by rw [ThreeSingle.length];exact b)
  exact enough m c (fun _ w => w) z

end Foundations.NegativeBudget
