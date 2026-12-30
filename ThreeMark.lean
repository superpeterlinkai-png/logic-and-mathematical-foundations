import UniversalityCheck
set_option autoImplicit false

namespace Foundations.ThreeSingle
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck
variable {H : Type} {s : Slice H} {h : H} {v : Val H}

def negCount : Bool → BForm → Nat
  | _, atom _ => 0
  | b, neg a => negCount (!b) a
  | b, next a => negCount b a
  | b, box a => negCount b a + (if b then 0 else 1)
  | b, conj f g | b, untilF f g => negCount b f + negCount b g

def probe : BForm :=
  let p := atom 0
  conj (always (neg p))
    (box (conj (sometimes (always (neg p)))
      (always (conj (implies p (box p))
        (FibArity.possible (next (conj p (next (always (neg p))))))))))

structure Marks (s : Slice H) (h : H) (v : Val H) : Prop where
  main : ∀ n, ¬ v 0 (n+1) h
  stop : ∀ x, s 0 h x → ∃ n, ∀ j, n≤j → ¬v 0 (j+1) x
  same : ∀ x, s 0 h x → ∀ n y, s (n+1) x y → v 0 (n+1) x → v 0 (n+1) y
  choose : ∀ x, s 0 h x → ∀ n, ∃ y, s n x y ∧ v 0 (n+1) y ∧ ∀ j, n<j → ¬v 0 (j+1) y

theorem shape : (scopes probe).length=3 := rfl
theorem cost : negCount true probe=1 ∧ BitSyntax.extent probe=1 := ⟨rfl,rfl⟩

theorem extract (_m : Memory s) (p : dst s v probe 0 h) : Marks s h v := by
  refine ⟨fun n => (glob ..).mp p.1 _ (Nat.zero_le _),?_,?_,?_⟩
  · intro x d
    obtain ⟨k,_,e⟩ := (eventually ..).mp (p.2 x d).1
    exact ⟨k,fun j l => (glob ..).mp e (j+1) (by omega)⟩
  · intro x d n y r b
    exact (imp ..).mp ((glob ..).mp (p.2 x d).2 (n+1) (Nat.zero_le _)).1 b y r
  · intro x d n
    have w := ((glob ..).mp (p.2 x d).2 n (Nat.zero_le _)).2
    exact Classical.byContradiction fun c => w fun y l a =>
      c ⟨y,l,a.1,fun j u => (glob ..).mp a.2 (j+1) (by omega)⟩

theorem sat : FibExt.Sat probe := by
  refine ⟨Tree,T,paint,root,Tmem,(glob ..).mpr ?_,?_⟩
  · rintro (_|j) _
    · exact fun a => a
    exact fun a => a rfl
  · intro x d
    refine ⟨paint_gamma stopMark (.inl rfl) x d, (glob ..).mpr ?_⟩
    intro n _
    refine ⟨(imp ..).mpr ?_,?_⟩
    · intro e y l
      change paint 0 n x at e
      change paint 0 n y
      cases n with
      | zero => exact e
      | succ n => simp only [paint,l n (Nat.lt_succ_self n)] at e ⊢;exact e
    · intro z
      let y := reroute x n (atom 0)
      apply z y (fun _ b => (if_pos b).symm)
      refine ⟨?_,(glob ..).mpr ?_⟩
      · change y.val n≠none
        simp [y,reroute]
      rintro (_|j) l
      · exact False.elim (Nat.not_succ_le_zero _ l)
      exact fun e => e (by simp [y,reroute,show ¬j<n by omega,show j≠n by omega])

end Foundations.ThreeSingle
