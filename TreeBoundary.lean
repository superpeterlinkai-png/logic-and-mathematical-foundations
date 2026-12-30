import BinaryTree
set_option autoImplicit false
namespace Foundations.BinaryTree.Limit
open Recall Recall.BForm Blocks Encoding
variable {I : Type}

/-- The same eight tests can distinguish the full tree from a set of paths
    which still contains an extension of every finite node. -/
def forks (d : Nat) := conj (neg (box (adv d (atom 0)))) (neg (box (neg (adv d (atom 0)))))
def exampleF := conj (box (sometimes (always (atom 0))))
  (box (always (conj (forks 3) (conj (forks 9) (conj (forks 7)
    (conj (neg (box (neg (adv 15 (atom 0))))) (neg (box (adv 15 (atom 0))))))))))

theorem same_shape : Shape exampleF ∧ BitSyntax.extent exampleF=1 ∧ depth exampleF=2 :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- Keep precisely those paths that eventually take only true edges. -/
abbrev Bundle := {h : Path // ∃ n, ∀ i, n ≤ i → h i = true}
def rel : Slice Bundle := fun t h g => through t h.val g.val
def lastEdge : Label := fun n x => ∃ i : Fin n, i.val+1=n ∧ x i=true
def val : Val Bundle := fun _ n h => lastEdge n (node n h.val)

theorem mem : Memory rel :=
  ⟨fun t => ⟨fun _ => (prefix_mem.eqv t).refl _,
    fun e => (prefix_mem.eqv t).symm e,fun e b => (prefix_mem.eqv t).trans e b⟩,
    fun _ _ _ e => prefix_mem.back _ _ _ e⟩

def fill {n : Nat} (x : Node n) : Bundle :=
  ⟨fun i => if b : i < n then x ⟨i,b⟩ else true,
   n,fun _ e => dif_neg (Nat.not_lt_of_ge e)⟩

theorem all_nodes {n : Nat} (x : Node n) : node n (fill x).val=x := by
  funext i
  exact dif_pos i.isLt

theorem read_edge (h : Bundle) (n : Nat) : val 0 (n+1) h ↔ h.val n = true := by
  constructor
  · rintro ⟨i,e,a⟩
    change h.val i.val=true at a
    rwa [Nat.succ.inj e] at a
  · exact fun e => ⟨⟨n,Nat.lt_succ_self _⟩,rfl,e⟩

theorem both (t d : Nat) (h : Bundle) : dst rel val (forks (d+1)) t h := by
  have step (b : Bool) : ∃ g : Bundle, rel t h g ∧ g.val (t+d)=b := by
    let g := chooseAt h.val (t+d) b
    let q := fill (node (t+d+1) g)
    have e : through (t+d+1) q.val g := (same_node ..).mpr (all_nodes _)
    have c := choose_path h.val (t+d) b
    exact ⟨q,fun i p => (c.1 i (by omega)).trans (e i (by omega)).symm,
      (e (t+d) (by omega)).trans c.2⟩
  obtain ⟨g,e,a⟩ := step false
  obtain ⟨u,p,b⟩ := step true
  constructor
  · intro n
    have z := (read_edge g (t+d)).mp ((advance ..).mp (n g e))
    exact Bool.noConfusion (a.symm.trans z)
  · exact fun n => n u p ((advance ..).mpr ((read_edge u (t+d)).mpr b))

theorem bundled [DecidableEq I] [Tableau.Enum I] (i : I) :
    Tableau.Sat (embed I exampleF) := by
  let M : Tableau.Model I Bundle := ⟨rel,extend I mem,val⟩
  let h : Bundle := ⟨fun _ => true,0,fun _ _ => rfl⟩
  rw [Tableau.initial_iff i]
  refine ⟨Bundle,M,h,(embed_iff ..).mpr ⟨fun g _ => ?_,fun g _ => (glob ..).mpr ?_⟩⟩
  · obtain ⟨n,a⟩ := g.property
    refine (eventually ..).mpr ⟨n+1,Nat.zero_le _,(glob ..).mpr ?_⟩
    intro t e
    cases t with
    | zero => omega
    | succ t => exact (read_edge g t).mpr (a t (by omega))
  · intro t _
    obtain ⟨a,b⟩ := both t 14 g
    exact ⟨both t 2 g,both t 8 g,both t 6 g,b,a⟩

def chain (step : Nat → Path → Path) : Nat → Path
  | 0 => fun _ => false
  | n+1 => step (3*n) (chain step n)

theorem limit_path (step : Nat → Path → Path) (e : ∀ n h, through n h (step n h)) :
    ∃ g : Path, ∀ n, node (3*n) g=node (3*n) (chain step n) := by
  have stable (a b : Nat) (le : a ≤ b) : through (3*a) (chain step a) (chain step b) := by
    induction le with
    | refl => exact (prefix_mem.eqv _).refl _
    | @step t le ih =>
      exact fun j z => (ih j z).trans
        (e (3*t) (chain step t) j (Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left 3 le)))
  refine ⟨fun i => chain step (i/3+1) i,fun n => (same_node ..).mp ?_⟩
  exact fun i z => stable (i/3+1) n (by omega) i (by omega)

theorem no_full : ¬Sat exampleF := by
  rintro ⟨l,s⟩
  have step_exists (n : Nat) (h : Path) :
      ∃ g, through n h g ∧ ¬l (n+3) (node (n+3) g) := by
    have b := ((glob ..).mp ((s h).2 h ((prefix_mem.eqv _).refl _)) n (Nat.zero_le _)).1.1
    apply Classical.byContradiction
    intro bad
    exact b fun g e => (advance ..).mpr
      (Classical.byContradiction fun z => bad ⟨g,e,z⟩)
  let step := fun n h => Classical.choose (step_exists n h)
  have spec (n : Nat) (h : Path) := Classical.choose_spec (step_exists n h)
  obtain ⟨g,hg⟩ := limit_path step (fun n h => (spec n h).1)
  obtain ⟨n,_,p⟩ := (eventually ..).mp ((s g).1 g ((prefix_mem.eqv _).refl _))
  have u : l (3*(n+1)) (node (3*(n+1)) g) := (glob ..).mp p _ (by omega)
  rw [hg,chain,Nat.mul_succ] at u
  exact (spec (3*n) (chain step n)).2 u

end Foundations.BinaryTree.Limit
