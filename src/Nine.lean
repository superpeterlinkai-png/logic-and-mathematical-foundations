import Pipeline
import TreeBoundary
set_option autoImplicit false
namespace Foundations.Nine
open Recall Recall.BForm Encoding BinaryTree TurnOrder.Challenge OneLetter
variable {S I H : Type} {f : BForm} {k r : Nat}

def merge : BForm → BForm
  | .conj (.box a) (.box b) => box (conj a b)
  | a => a

theorem point (p : Shape f) (s : Slice H) (v : Val H) (t : Nat) (h : H) :
    dst s v (merge f) t h ↔ dst s v f t h := by
  obtain ⟨a,b,rfl,_,_⟩ := p
  change (∀ g, s t h g → dst s v a t g ∧ dst s v b t g) ↔
    (∀ g, s t h g → dst s v a t g) ∧ (∀ g, s t h g → dst s v b t g)
  exact ⟨fun z => ⟨fun g e => (z g e).1,fun g e => (z g e).2⟩,
    fun z g e => ⟨z.1 g e,z.2 g e⟩⟩

theorem merge_bounds (p : Shape f) :
    (∃ body, merge f=box body ∧ scopes body=tests) ∧
    (scopes (merge f)).length = 9 ∧ depth (merge f)=depth f ∧
    BitSyntax.extent (merge f)=BitSyntax.extent f ∧ nodes (merge f)+1=nodes f := by
  obtain ⟨a,b,rfl,h,g⟩ := p
  have e : scopes (conj a b)=tests := by rw [scopes,h,g];rfl
  refine ⟨⟨_,rfl,e⟩,?_,?_,?_,?_⟩
  · rw [merge,scopes,e];rfl
  · simp only [merge,depth];omega
  · rfl
  · simp only [merge,nodes];omega

theorem in_system (I : Type) (p : Shape f) :
    Tableau.Sat (embed I (merge f)) ↔ Tableau.Sat (embed I f) := by
  constructor
  · rintro ⟨K,M,h,n,e⟩
    exact ⟨K,M,h,n,(embed_iff ..).mpr ((point p ..).mp ((embed_iff ..).mp e))⟩
  · rintro ⟨K,M,h,n,e⟩
    exact ⟨K,M,h,n,(embed_iff ..).mpr ((point p ..).mpr ((embed_iff ..).mp e))⟩

theorem on_tree (p : Shape f) : BinaryTree.Sat (merge f) ↔ BinaryTree.Sat f :=
  ⟨fun ⟨l,a⟩ => ⟨l,fun h => (point p ..).mp (a h)⟩,
    fun ⟨l,a⟩ => ⟨l,fun h => (point p ..).mpr (a h)⟩⟩

variable (D : Input k 1 r)

def output := merge (OneLetter.goal D)
def bits := BitSyntax.packet (embed (Fin 1) (output D))

theorem pattern : Shape (OneLetter.goal D) := shape D.output

theorem resources :
    (∃ body, output D=box body ∧ scopes body=tests) ∧
    (scopes (output D)).length=9 ∧ depth (output D)=2 ∧ BitSyntax.extent (output D)=1 ∧
    nodes (output D) ≤ 13*Input.bound D.length+199 ∧
    (bits D).length ≤ 2+(13*Input.bound D.length+199)*13 := by
  obtain ⟨s,h,d,v,n⟩ := merge_bounds (pattern D)
  obtain ⟨_,u,a,b,_⟩ := restricted D
  have z : BitSyntax.extent (output D)=1 := v.trans u
  have t : nodes (output D) ≤ 13*Input.bound D.length+199 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq n) b)
  refine ⟨s,h,d.trans a,z,t,?_⟩
  have y := (BitSyntax.bytes (embed (Fin 1) (output D)) [] (Nat.le_of_eq z)).2
  rw [Integration.embed_size,List.length_nil] at y
  rw [bits,BitSyntax.packet,BitSyntax.unary_length]
  omega

theorem reduction [DecidableEq I] [Tableau.Enum I] (i : I) :
    (D.Wins ↔ ¬Tableau.Sat (embed I (output D))) ∧
    (D.Wins ↔ ¬BinaryTree.Sat (output D)) := by
  have tree := (challenge D).trans (not_congr (on_tree (pattern D)).symm)
  have eq := ((on_tree (pattern D)).trans (all_signatures i D)).trans
    (in_system I (pattern D)).symm
  exact ⟨tree.trans (not_congr eq),tree⟩

theorem parsed : (Pipeline.decideBits (bits D)).1=false ↔ D.Wins :=
  (Pipeline.negative (k:=0) (embed (Fin 1) (output D))).trans
    (reduction D (0 : Fin 1)).1.symm

theorem machine (T : Alternating S) (E : Presentation T.machine D) :
    (T.Accept T.start ↔ (Pipeline.decideBits (bits D)).1=false) ∧
    (T.Accept T.start ↔ ¬BinaryTree.Sat (output D)) ∧
    (Pipeline.decideBits (bits D)).2 ≤ TotalCost.tower (6*(bits D).length+8) :=
  ⟨(T.rows E).trans (parsed D).symm,(T.rows E).trans (reduction D (0 : Fin 1)).2,
    (Pipeline.specification _).2⟩

theorem boundary [DecidableEq I] [Tableau.Enum I] (i : I) :
    ∃ g, (∃ body, g=box body ∧ scopes body=tests) ∧
      (scopes g).length=9 ∧ depth g=2 ∧ BitSyntax.extent g=1 ∧
      Tableau.Sat (embed I g) ∧ ¬BinaryTree.Sat g := by
  obtain ⟨z,u,d⟩ := BinaryTree.Limit.same_shape
  obtain ⟨a,b,c,e,_⟩ := merge_bounds z
  exact ⟨_,a,b,c.trans d,e.trans u,
    (in_system I z).mpr (BinaryTree.Limit.bundled i),
    fun h => BinaryTree.Limit.no_full ((on_tree z).mp h)⟩
end Foundations.Nine
