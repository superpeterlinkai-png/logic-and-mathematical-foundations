import Three
set_option autoImplicit false
namespace Foundations.Three
open Recall Recall.BForm TraceGame Blocks Encoding BinaryTree OneLetter TurnOrder.Challenge
variable {k : Nat} {H I : Type} {s : Slice H} {v : Val H} {h : H} {f : Finite k 2}

theorem uniform_iff :
    dst s v uniform 0 h ↔ ∀ n, v 0 n h → ∀ g, s n h g → v 0 n g := by
  simp only [uniform,glob,Nat.zero_le,true_implies,imp]
  exact Iff.rfl

theorem fixed (m : Memory s) (z : dst s v (full f) 0 h)
    (g : H) (e : s 0 h g) (n : Nat) (w : H) (a : s n g w) :
    v 0 n g ↔ v 0 n w := by
  have d := (m.eqv 0).trans e (past m 0 n g w (Nat.zero_le _) a)
  exact ⟨fun y => uniform_iff.mp (z g e).1 n y w a,
    fun y => uniform_iff.mp (z w d).1 n y g ((m.eqv n).symm a)⟩

theorem fork_data (m : Memory s) (z : dst s v (full f) 0 h)
    (g : H) (e : s 0 h g) (t : Nat) (b : Prop) :
    ∃ w, cut s t g w ∧ (data v 0 (t+1) w ↔ b) := by
  obtain ⟨a,c⟩ := (split_iff (z g e).2.1.1).mp (z g e).2.2 t
  by_cases y : b
  · obtain ⟨w,l,u⟩ := c
    have d := (m.eqv 0).trans e (past m 0 _ g w (Nat.zero_le _) l)
    have j := (copy_iff (z w d).2.1.1).mp (z w d).2.1.2.1 (t+1)
    exact ⟨w,m.back _ _ _ l,fun _ => y,fun _ => Classical.byContradiction fun q => u (j q)⟩
  · obtain ⟨w,l,u⟩ := a
    exact ⟨w,l,fun q => False.elim (u q),fun q => False.elim (y q)⟩

theorem extracted (m : Memory s) (z : dst s v (full f) 0 h) :
    Tree f (cut s) (data v) h := by
  have marks : dst s v (box rule) 0 h := fun g e => (z g e).2.1.1
  apply (encode_iff f (cut_mem m)).mp
  intro g a
  have e : s 0 h g := past m 0 9 h g (by decide) a
  have L := (ren_read s v (main f) 0 g (main_depth f)).mp
    ((decode m marks (rename (main f)) 0 g e).mp (z g e).2.1.2.2)
  refine ⟨L.1,L.2.1,(glob ..).mpr ?_,L.2.2⟩
  intro t _
  refine ⟨(binary_iff ..).mpr ?_,(finiteAnd ..).mpr ?_,(either_iff ..).mpr (fork_data m z g e t)⟩
  · exact fixed m z g e (t*12+9)
  · intro j
    apply (binary_iff ..).mpr
    intro w u
    have le : start 11 t+(2*swap (j.val+2)+3) ≤ t*12+9 := by
      have b := (show ∀ i : Fin 2, swap (i.val+2) ≤ 3 from by decide) j
      unfold start
      omega
    exact fixed m z g e _ w (past m _ _ g w le u)

theorem sound [DecidableEq I] [Tableau.Enum I] (i : I)
    (a : Tableau.Sat (embed I (full f))) : Avoid f := by
  obtain ⟨S,M,h,e⟩ := (Tableau.initial_iff i _).mp a
  exact (tree_iff f).mp ⟨S,_,_,h,extracted (forget i M.frame) ((embed_iff ..).mp e)⟩

theorem locality (l : Label) (g : Path) : dst through (value l) uniform 0 g := by
  apply uniform_iff.mpr
  intro n y w e
  change l n (node n w)
  rw [← (same_node ..).mp e]
  exact y

theorem promote (a : Sat (path f)) : Sat (full f) := by
  obtain ⟨l,z⟩ := a
  exact ⟨l,fun _ g _ => ⟨locality l g,z g⟩⟩
end Foundations.Three
