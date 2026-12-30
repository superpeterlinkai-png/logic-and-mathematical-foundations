import Nine
set_option autoImplicit false
namespace Foundations.Three
open Recall Recall.BForm TraceGame Blocks Encoding BinaryTree OneLetter TurnOrder.Challenge
variable {H I : Type} {s : Slice H} {v : Val H} {h : H} {k r : Nat}

-- Record the choice last, so its complement fits just before the next marker.
def swap (i : Nat) : Nat := if i=0 then 3 else if i=3 then 0 else i
def rename : BForm → BForm
  | .atom i => atom (swap i)
  | .neg a => neg (rename a)
  | .conj a b => conj (rename a) (rename b)
  | .box a => box (rename a)
  | .next a => next (rename a)
  | .untilF b a => untilF (rename b) (rename a)

def data (v : Val H) : Val H := fun i => takeV v (swap i)
def cut (s : Slice H) : Slice H := fun t => s (t*12+9)

theorem cut_mem (m : Memory s) : Memory (cut s) :=
  ⟨fun _ => m.eqv _,fun t a b e => past m (t*12+9) ((t+1)*12+9) a b (by omega) e⟩

def main (f : Finite k 2) := conj (neg (atom 0)) (conj (clockRule k)
  (implies (sometimes stop) (neg (code f))))

theorem main_depth (f : Finite k 2) : depth (main f)=0 := by
  change max 0 (max (depth (clockRule k)) (max 0 (depth (code f))))=0
  rw [clock_depth,code_depth]
  rfl

theorem main_bound (f : Finite k 2) :
    BitSyntax.extent (main f) ≤ 4 ∧ nodes (main f) ≤ nodes (encode f) := by
  have b := BitSyntax.names f
  simp only [encode,main,nodes,BitSyntax.extent,embed,Definitions.limit] at *
  constructor <;> omega

theorem ren_size (a : BForm) :
    nodes (rename a)=nodes a ∧ depth (rename a)=depth a ∧
    (BitSyntax.extent a ≤ 4 → BitSyntax.extent (rename a) ≤ 4) := by
  induction a with
  | atom i =>
    change 1=1 ∧ 0=0 ∧ (i+1 ≤ 4 → swap i+1 ≤ 4)
    unfold swap
    split
    · omega
    · split <;> omega
  | neg a ih | box a ih | next a ih =>
    simp only [rename,nodes,depth,ih.1,ih.2.1]
    exact ⟨trivial,trivial,ih.2.2⟩
  | conj a b ih jh | untilF a b ih jh =>
    simp only [rename,nodes,depth,ih.1,ih.2.1,jh.1,jh.2.1]
    refine ⟨trivial,trivial,?_⟩
    exact fun e => Nat.max_le.mpr ⟨ih.2.2 (Nat.max_le.mp e).1,jh.2.2 (Nat.max_le.mp e).2⟩

theorem ren_read (s : Slice H) (v : Val H) (a : BForm) (t : Nat) (g : H)
    (z : depth a=0) :
    dst (takeR s) (takeV v) (rename a) t g ↔ dst (cut s) (data v) a t g := by
  induction a generalizing t with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ z)
  | next _ ih => exact ih _ z
  | box _ _ => exact False.elim (Nat.succ_ne_zero _ z)
  | conj a b ih jh | untilF a b ih jh =>
    have l : depth a=0 := by simp only [depth] at z;omega
    have u : depth b=0 := by simp only [depth] at z;omega
    simp only [rename,dst,fun t => ih t l,fun t => jh t u]

def p := atom 0
def copyRule := always (implies tick (implies (neg (adv 9 p)) (adv 10 p)))
def gate := implies (neg (adv 3 tick)) (adv 2 tick)
def splitRule := always (implies gate (neg (box (adv 12 p))))
def uniform := always (implies p (box p))
def word (f : Finite k 2) := conj rule (conj copyRule (enc (rename (main f))))
def path (f : Finite k 2) := conj (word f) splitRule
def full (f : Finite k 2) := box (conj uniform (path f))

theorem copy_iff (a : dst s v rule 0 h) :
    dst s v copyRule 0 h ↔ ∀ t, ¬ v 0 (t*12+9) h → v 0 (t*12+10) h := by
  simp only [copyRule,glob,imp,(cycle ..).mp a,advance,p,atAtom,atNeg,start]
  constructor
  · exact fun z t => z (t*12) (Nat.zero_le _) ⟨t,rfl⟩
  · rintro z _ _ ⟨t,rfl⟩
    exact z t

theorem gate_iff (a : dst s v rule 0 h) (n : Nat) :
    dst s v gate n h ↔ ∃ t, n=t*12+9 ∨ n=t*12+10 := by
  simp only [gate,imp,atNeg,advance,(cycle ..).mp a,start]
  constructor
  · intro z
    by_cases e : ∃ t, n+3=t*12
    · obtain ⟨t,e⟩ := e
      exact ⟨t-1,.inl (by omega)⟩
    · obtain ⟨t,e⟩ := z e
      exact ⟨t-1,.inr (by omega)⟩
  · rintro ⟨t,e|e⟩ b
    · exact False.elim (b ⟨t+1,by omega⟩)
    · exact ⟨t+1,by omega⟩

def Fork (s : Slice H) (v : Val H) (h : H) (t d : Nat) :=
  ∃ g, s (t*12+d) h g ∧ ¬v 0 ((t+1)*12+d) g

theorem split_iff (a : dst s v rule 0 h) :
    dst s v splitRule 0 h ↔ ∀ t, Fork s v h t 9 ∧ Fork s v h t 10 := by
  have aux (t d : Nat) :
      dst s v (neg (box (adv 12 p))) (t*12+d) h ↔ Fork s v h t d := by
    have move (g : H) : dst s v (adv 12 p) (t*12+d) g ↔ v 0 ((t+1)*12+d) g := by
      rw [advance,p,atAtom,show t*12+d+12=(t+1)*12+d by omega]
    constructor
    · exact fun z => Classical.byContradiction fun n => z fun g e =>
        (move g).mpr (Classical.byContradiction fun b => n ⟨g,e,b⟩)
    · exact fun ⟨g,e,b⟩ z => b ((move g).mp (z g e))
  simp only [splitRule,glob,imp,gate_iff a]
  constructor
  · exact fun z t => ⟨(aux t 9).mp (z _ (Nat.zero_le _) ⟨t,.inl rfl⟩),
      (aux t 10).mp (z _ (Nat.zero_le _) ⟨t,.inr rfl⟩)⟩
  · rintro z _ _ ⟨t,e|e⟩ <;> subst e
    · exact (aux t 9).mpr (z t).1
    · exact (aux t 10).mpr (z t).2
end Foundations.Three
