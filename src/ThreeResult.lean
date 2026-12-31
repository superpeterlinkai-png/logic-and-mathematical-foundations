import ThreeComplete
set_option autoImplicit false
namespace Foundations.Three
open Recall Recall.BForm TraceGame Blocks Encoding BinaryTree OneLetter TurnOrder.Challenge
variable {k r : Nat} {I : Type} (D : Input k 1 r)

theorem equivalent [DecidableEq I] [Tableau.Enum I] (i : I) (f : Finite k 2) :
    (Tableau.Sat (embed I (full f)) ↔ Avoid f) ∧
    (Sat (full f) ↔ Avoid f) ∧ (Sat (path f) ↔ Avoid f) :=
  ⟨⟨sound i,fun a => to_dtds i (promote (complete a))⟩,
    ⟨fun a => sound i (to_dtds i a),fun a => promote (complete a)⟩,
    ⟨fun a => sound i (to_dtds i (promote a)),complete⟩⟩

theorem reduction [DecidableEq I] [Tableau.Enum I] (i : I) :
    (D.Wins ↔ ¬Tableau.Sat (embed I (full D.output))) ∧
    (D.Wins ↔ ¬BinaryTree.Sat (path D.output)) := by
  have e := D.correct.trans (determined D.output)
  have a := equivalent i D.output
  exact ⟨e.trans (not_congr a.1.symm),e.trans (not_congr a.2.2.symm)⟩

def bits := BitSyntax.packet (embed (Fin 1) (full D.output))
def cap (n : Nat) := 2+13*(13*Input.bound n+400)

theorem parsed : (Pipeline.decideBits (bits D)).1=false ↔ D.Wins :=
  (Pipeline.negative (k:=0) (embed (Fin 1) (full D.output))).trans
    (reduction D (0 : Fin 1)).1.symm

theorem shape_bound (f : Finite k 2) :
    scopes (conj uniform (path f)) = [p,adv 12 p] ∧ (scopes (full f)).length=3 ∧
    scopes (path f)=[adv 12 p] ∧ depth (full f)=2 ∧ depth (path f)=1 ∧
    BitSyntax.extent (full f)=1 ∧ BitSyntax.extent (path f)=1 := by
  have e : depth (enc (rename (main f)))=0 :=
    (depth_eq _).trans ((ren_size _).2.1.trans (main_depth f))
  have l := pure_scopes _ e
  have a : scopes (word f)=[] := by
    rw [word,scopes,scopes,l]
    rfl
  have b : scopes (path f)=[adv 12 p] := by rw [path,scopes,a];rfl
  have c : scopes (conj uniform (path f))=[p,adv 12 p] := by rw [scopes,b];rfl
  have d : depth (word f)=0 := by
    change max (depth rule) (max (depth copyRule) (depth (enc (rename (main f)))))=0
    rw [e];rfl
  have u : BitSyntax.extent (word f)=1 := by
    change max (BitSyntax.extent rule) (max (BitSyntax.extent copyRule)
      (BitSyntax.extent (enc (rename (main f)))))=1
    rw [one];rfl
  have y : depth (path f)=1 := by
    change max (depth (word f)) (depth splitRule)=1
    rw [d];rfl
  have w : BitSyntax.extent (path f)=1 := by
    change max (BitSyntax.extent (word f)) (BitSyntax.extent splitRule)=1
    rw [u];rfl
  refine ⟨c,?_,b,?_,y,?_,w⟩
  · rw [full,scopes,c];rfl
  · change max (depth uniform) (depth (path f))+1=2
    rw [y];rfl
  · change max (BitSyntax.extent uniform) (BitSyntax.extent (path f))=1
    rw [w];rfl

theorem node_bound (f : Finite k 2) :
    nodes (path f) ≤ nodes (full f) ∧ nodes (full f) ≤ 13*nodes (encode f)+400 := by
  have a := main_bound f
  have l := linear _ ((ren_size _).2.2 a.1)
  rw [(ren_size _).1] at l
  have w : nodes rule + nodes copyRule + nodes splitRule + nodes uniform + 5 ≤ 400 := by decide
  have z : nodes (full f) = nodes uniform + nodes (path f) + 1 + 1 := rfl
  have x : nodes (path f) = nodes rule + (nodes copyRule + nodes (enc (rename (main f))) + 1)
      + 1 + nodes splitRule + 1 := rfl
  omega

theorem cap_mono {m n : Nat} (e : m ≤ n) : cap m ≤ cap n := by
  have a : Input.specBound m ≤ Input.specBound n := by
    unfold Input.specBound
    have b := Nat.mul_le_mul e (show 15+4*m ≤ 15+4*n from by omega)
    have c := Nat.mul_le_mul e (show 52+8*m ≤ 52+8*n from by omega)
    omega
  have b := Nat.mul_le_mul a (show m+25 ≤ n+25 from by omega)
  have c := Nat.mul_le_mul e (show m+3 ≤ n+3 from by omega)
  unfold cap Input.bound
  omega

theorem bit_bound {n : Nat} (h : D.length ≤ n) : (bits D).length ≤ cap n := by
  apply Nat.le_trans _ (cap_mono h)
  have u := (shape_bound D.output).2.2.2.2.2.1
  have a := (BitSyntax.bytes (embed (Fin 1) (full D.output)) [] (Nat.le_of_eq u)).2
  rw [Integration.embed_size,List.length_nil] at a
  have b := (node_bound D.output).2
  have c : nodes (encode D.output) ≤ Input.bound D.length := D.target_size.2
  rw [bits,BitSyntax.packet,BitSyntax.unary_length]
  unfold cap
  omega
end Foundations.Three
