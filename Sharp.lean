import TwoSpine
set_option autoImplicit false
namespace Foundations.Sharp
open Recall Recall.BForm Encoding BinaryTree Blocks TraceGame Polarity
variable {H I : Type} {s : Slice H} {v : Val H} {h : H} {a : BForm}

def Splits (s : Slice H) (h : H) :=
  ∀ g, s 0 h g → ∀ n, ∃ u w, n ≤ u ∧ s n g w ∧ ¬s u g w

def Forces (a : BForm) :=
  (∃ (H : Type) (s : Slice H) (v : Val H) (h : H), Memory s ∧ dst s v a 0 h) ∧
  ∀ {H : Type} {s : Slice H} {v : Val H} {h : H}, Memory s → dst s v a 0 h → Splits s h

theorem leaves (m : Memory s) (h : H) (b : Bool) : ¬ Splits (spine s h b) h := by
  intro d
  have y := spine_mem m h b
  obtain ⟨t,g,_,e,f⟩ := d h ((y.eqv 0).refl h) 0
  have out : ¬s t h g := fun u => f ((spine_root m h b t g).mpr u)
  obtain ⟨u,w,k,a,c⟩ := d g e t
  exact c (by rw [departure m h g t out b u k];exact a)

theorem minimum (q : Forces a) : 3 ≤ (scopes a).length := by
  obtain ⟨S,u,w,g,m,e⟩ := q.1
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨b,p⟩ := unique_sign (a:=a) (by omega) true
  have y := (spine_transfer m w g b a 0).1 p e
  exact leaves m g b (q.2 (spine_mem m g b) y)

theorem all_split {k : Nat} {f : Finite k 2} (m : Memory s)
    (e : dst s v (Three.full f) 0 h) : Splits s h := by
  intro g b t
  obtain ⟨w,x,y⟩ := strict_split m e g b t
  exact ⟨(t+1)*12+9,w,by omega,past m t (t*12+9) _ _ (by omega) x,y⟩

def never : Finite 1 2 := .conj (.reply 0) (.neg (.reply 0))

theorem attained :
    ∃ a, Forces a ∧ (scopes a).length=3 ∧ depth a=2 ∧ BitSyntax.extent a=1 := by
  have q : Avoid never :=
    ⟨fun _ _ _ => False,fun _ _ _ _ _ => Iff.rfl,fun _ _ e => e.2 e.1⟩
  obtain ⟨l,g⟩ := Three.promote (Three.complete q)
  have z := Three.shape_bound never
  exact ⟨Three.full never,
    ⟨⟨Path,through,value l,fun _ => false,prefix_mem,g _⟩,fun m e => all_split m e⟩,
    z.2.1,z.2.2.2.1,z.2.2.2.2.2.1⟩

/-- Two top-level occurrences can force one split. -/
def once := conj (neg (box (next (neg (atom 0))))) (next (box (neg (atom 0))))
def fall : Slice Bool := fun n g w => n=0 ∨ g=w
def bit : Val Bool := fun _ _ g => g=true

theorem once_only :
    (scopes once).length=2 ∧ ¬ FlatModel once ∧ Memory fall ∧ dst fall bit once 0 false := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro ⟨S,u,w,g,_,f,a⟩
    exact a.1 fun k b => a.2 k (by rw [f 1];exact b)
  · refine ⟨fun t => ⟨fun _ => .inr rfl,?_,?_⟩,?_⟩
    · exact fun a => a.elim Or.inl (fun b => .inr b.symm)
    · exact fun a b => a.elim Or.inl fun e => b.elim Or.inl fun d => .inr (e.trans d)
    · exact fun _ _ _ e => .inr (e.resolve_left (Nat.succ_ne_zero _))
  · refine ⟨fun l => l true (.inl rfl) rfl,?_⟩
    intro g e a
    exact Bool.noConfusion ((e.resolve_left (by decide)).trans a)

/-- Static relations do not imply finitely many histories. -/
def unbounded := box (conj (sometimes (always (atom 0))) (always (neg (box (atom 0)))))

theorem many : (scopes unbounded).length=2 ∧ FlatModel unbounded := by
  let u : Slice Nat := fun _ _ _ => True
  let w : Val Nat := fun _ n g => g<n
  refine ⟨rfl,Nat,u,w,0,⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,
    fun _ _ _ => id⟩,fun _ => rfl,?_⟩
  intro g _
  refine ⟨(eventually ..).mpr ⟨g+1,Nat.zero_le _,(glob ..).mpr (fun _ b => b)⟩,
    (glob ..).mpr (fun t _ l => Nat.lt_irrefl t (l t trivial))⟩

theorem deadline (s : Slice H) (v : Val H) (h : H) (e : dst s v unbounded 0 h) (xs : List H) :
    ∃ n, ∀ g, g ∈ xs → s 0 h g → ∀ t, n ≤ t → v 0 t g := by
  induction xs with
  | nil => exact ⟨0,fun _ b => False.elim (List.not_mem_nil _ b)⟩
  | cons y ys ih =>
    obtain ⟨n,a⟩ := ih
    by_cases z : s 0 h y
    · obtain ⟨u,_,b⟩ := (eventually ..).mp (e y z).1
      refine ⟨n+u,?_⟩
      intro g p d t k
      rcases List.mem_cons.mp p with rfl|p
      · exact (glob ..).mp b t (by omega)
      · exact a g p d t (by omega)
    · refine ⟨n,?_⟩
      intro g p d
      rcases List.mem_cons.mp p with rfl|p
      · exact False.elim (z d)
      · exact a g p d

theorem no_finite [Tableau.Enum H] (m : Memory s) : ¬ dst s v unbounded 0 h := by
  intro e
  obtain ⟨n,a⟩ := deadline s v h e Tableau.Enum.vals
  have b := (glob ..).mp (e h ((m.eqv 0).refl h)).2 n (Nat.zero_le _)
  exact b fun g y => a g (Tableau.Enum.all g) (past m 0 _ _ _ (Nat.zero_le _) y) n (Nat.le_refl _)

end Foundations.Sharp
