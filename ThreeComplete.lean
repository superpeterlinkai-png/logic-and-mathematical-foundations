import ThreeSound
set_option autoImplicit false
namespace Foundations.Three
open Recall Recall.BForm TraceGame Blocks Encoding BinaryTree OneLetter TurnOrder.Challenge
variable {k : Nat} {H I : Type} {s : Slice H} {v : Val H} {h : H} {f : Finite k 2}

def pack (v : Val H) : Val H := fun _ n h =>
  n%12 < 2 ∨ (n%12=3 ∧ v 3 (n/12) h) ∨ (n%12=5 ∧ v 1 (n/12) h) ∨
  (n%12=7 ∧ v 2 (n/12) h) ∨ (n%12=9 ∧ v 0 (n/12) h) ∨
  (n%12=10 ∧ ¬v 0 (n/12) h)

theorem pack_rule (s : Slice H) (v : Val H) (h : H) : dst s (pack v) rule 0 h := by
  rw [cycle]
  intro t
  simp only [tick,dst,pack,start]
  constructor
  · intro e
    refine ⟨t/12,?_⟩
    have d : (t+1)%12=10 → (t+1)/12=t/12 := by omega
    rcases e with ⟨a,b⟩
    rcases b with b|b|b|b|b|b
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [d b.1] at b
      rcases a with a|a|a|a|a|a
      all_goals first | omega | exact False.elim (b.2 a.2)
  · rintro ⟨i,e⟩
    exact ⟨.inl (by omega),.inl (by omega)⟩

theorem pack_at (v : Val H) (h : H) (t : Nat) :
    (pack v 0 (t*12+9) h ↔ v 0 t h) ∧
    (pack v 0 (t*12+10) h ↔ ¬ v 0 t h) ∧
    ∀ i : Fin 4, (data (pack v) i.val t h ↔ v i.val t h) := by
  have a (j : Nat) (b : j < 12) : (t*12+j)%12=j := by omega
  have c (j : Nat) (b : j < 12) : (t*12+j)/12=t := by omega
  refine ⟨?_,?_,?_⟩
  · simp [pack,a 9 (by decide),c 9 (by decide)]
  · simp [pack,a 10 (by decide),c 10 (by decide)]
  · intro i
    have e : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases e with e|e|e|e <;>
      simp [data,takeV,swap,start,pack,e,a 3 (by decide),a 5 (by decide),a 7 (by decide),
        a 9 (by decide),c 3 (by decide),c 5 (by decide),c 7 (by decide),c 9 (by decide)]

theorem unpack (s : Slice H) (v : Val H) (a : BForm) (b : BitSyntax.extent a ≤ 4) (t : Nat) (h : H) :
    dst s (data (pack v)) a t h ↔ dst s v a t h := by
  induction a generalizing t h with
  | atom i => exact (pack_at v h t).2.2 ⟨i,b⟩
  | neg a ih => exact not_congr (ih b t h)
  | next a ih => exact ih b (t+1) h
  | box a ih => exact ⟨fun z u e => (ih b t u).mp (z u e),fun z u e => (ih b t u).mpr (z u e)⟩
  | conj a c ih jh | untilF a c ih jh =>
    have z := Nat.max_le.mp (show max (BitSyntax.extent a) (BitSyntax.extent c) ≤ 4 from b)
    simp only [dst,ih z.1,jh z.2]

theorem pure_change (s r : Slice H) (v : Val H) (a : BForm) (t : Nat) (g : H)
    (z : depth a=0) : dst s v a t g ↔ dst r v a t g := by
  induction a generalizing t with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ z)
  | next _ ih => exact ih _ z
  | box _ _ => exact False.elim (Nat.succ_ne_zero _ z)
  | conj a b ih jh | untilF a b ih jh =>
    have l : depth a=0 := by simp only [depth] at z;omega
    have u : depth b=0 := by simp only [depth] at z;omega
    simp only [dst,fun t => ih t l,fun t => jh t u]

variable {σ : Stream k → Stream 2}
def lab (σ : Stream k → Stream 2) : Label := fun n x => pack (source σ) 0 n (pad x)

theorem lab_eq (c : Causal σ) : value (lab σ) = pack (source σ) := by
  funext i n h
  have e := (same_node n (pad (node n h)) h).mpr (extend_node _)
  have b := same_sample (t:=n/12) e (by omega)
  apply propext
  simp only [value,lab,pack,source_local c b]

theorem pack_fork (σ : Stream k → Stream 2) (h : Path) (t : Nat) :
    Fork through (pack (source σ)) h t 9 ∧ Fork through (pack (source σ)) h t 10 := by
  have a (b : Bool) : ∃ g, through (t*12+10) h g ∧ (source σ 0 (t+1) g ↔ b=true) := by
    let n := 12*(t+1)-1
    have e := choose_path h n b
    refine ⟨chooseAt h n b,fun i hi => e.1 i ?_,?_⟩
    · change i < 12*(t+1)-1
      omega
    · change (0 < t+1 ∧ chooseAt h n b n=true) ↔ b=true
      simp only [e.2,Nat.zero_lt_succ,true_and]
  obtain ⟨g,e,x⟩ := a false
  obtain ⟨w,d,y⟩ := a true
  exact ⟨⟨g,prefix_mem.back _ _ _ e,fun u => Bool.noConfusion (x.mp ((pack_at ..).1.mp u))⟩,
    ⟨w,d,fun u => (pack_at ..).2.1.mp u (y.mpr rfl)⟩⟩

theorem packed (c : Causal σ) (no : ∀ y last, ¬TraceGame.read y (σ y) last f 0)
    (h : Path) : dst through (pack (source σ)) (path f) 0 h := by
  have ok : dst through (pack (source σ)) (box rule) 0 h := fun g _ => pack_rule ..
  have u := pack_rule through (source σ) h
  refine ⟨⟨u,(copy_iff u).mpr ?_,?_⟩,(split_iff u).mpr (pack_fork σ h)⟩
  · intro t n
    exact (pack_at ..).2.1.mpr (fun y => n ((pack_at ..).1.mpr y))
  · apply (decode prefix_mem ok (rename (main f)) 0 h ((prefix_mem.eqv 0).refl h)).mpr
    rw [ren_read _ _ _ _ _ (main_depth f),unpack _ _ _ (main_bound f).1]
    have z := (encode_iff f (OneLetter.memory prefix_mem)).mpr (sampled_tree c no h) h
      ((prefix_mem.eqv 0).refl h)
    have q : dst (takeR through) (source σ) (main f) 0 h := ⟨z.1,z.2.1,z.2.2.2⟩
    exact (pure_change _ _ _ _ _ _ (main_depth f)).mp q
theorem complete (a : Avoid f) : Sat (path f) := by
  obtain ⟨σ,c,no⟩ := a
  refine ⟨lab σ,?_⟩
  rw [lab_eq (σ:=σ) c]
  exact packed c no

end Foundations.Three
