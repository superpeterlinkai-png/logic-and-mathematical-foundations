import FibExtThin
import Repair
set_option autoImplicit false

namespace Foundations.FibExt
open Recall Recall.BForm Encoding BinaryTree Polarity LinearSplit
variable {H D : Type} {s : Slice H} {v : Val H} {h : H} {r : Slice D}
  {a : BForm} {π : D → H} {idH : H → Nat} {b : Nat → Nat}

/-- A schedule may decrease occasionally, as long as each lower bound
    eventually holds forever. -/
def Escapes (b : Nat → Nat) := ∀ n, ∃ t, ∀ u, t≤u → n≤b u

def ways : Nat → Nat
  | 0 => 1
  | k+1 => ways k * (k+1)

def cost (k : Nat) := k * ways k

noncomputable def stage (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => @ite Nat (∀ u, t+1≤u → cost (stage b t+1) ≤ b u)
      (Classical.propDecidable _) (stage b t+1) (stage b t)

theorem affordable (b : Nat → Nat) (t u : Nat) (l : t≤u) : cost (stage b t)≤b u := by
  induction t generalizing u with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [stage]
    split
    · next z => exact z u l
    · exact ih _ (by omega)

theorem advances (b : Nat → Nat) {t u : Nat} (l : t≤u) : stage b t≤stage b u := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [stage]; split <;> omega

theorem reaches (e : Escapes b) : Escapes (stage b) := by
  intro n
  induction n with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,l⟩ := ih
    obtain ⟨u,r⟩ := e (cost (n+1))
    refine ⟨t+u+1,fun j d => Nat.le_trans ?_ (advances b d)⟩
    have x := l (t+u) (Nat.le_add_right ..)
    rw [stage]
    split
    · omega
    · next z =>
      have k : n≠stage b (t+u) := fun y => z (by rw [← y];exact fun i c => r i (by omega))
      omega

def nameNumber {f : BForm} : Sample.Names f → Nat
  | none => 0
  | some (i,j,q) => Repair.pair i (Repair.pair j (Sample.rowNumber q).val) + 1

theorem name_inj {f : BForm} (g w : Sample.Names f) (e : nameNumber g=nameNumber w) : g=w := by
  rcases g with _|⟨i,j,q⟩ <;> rcases w with _|⟨l,m,p⟩
  · rfl
  · contradiction
  · contradiction
  · obtain ⟨d,u⟩ := Repair.pair_injective (Nat.succ.inj e)
    obtain ⟨v,z⟩ := Repair.pair_injective u
    exact congrArg some (Prod.ext d (Prod.ext v (Sample.rowNumber_inj _ _ (Fin.ext z))))

/-- A tag reads an integer at coordinate i between 0 and i. Its eventual
    value recovers the old history, while every finite prefix remains free. -/
abbrev Tag := (i : Nat) → Fin (i+1)

def rank (u : Tag) : (k : Nat) → Fin (ways k)
  | 0 => ⟨0,Nat.zero_lt_succ _⟩
  | k+1 => Sample.block (rank u k) (u k)

theorem prefix_iff (u w : Tag) (k : Nat) : rank u k=rank w k ↔ ∀ i, i<k → u i=w i := by
  induction k with
  | zero => exact ⟨fun _ _ z => False.elim (Nat.not_lt_zero _ z),fun _ => rfl⟩
  | succ k ih =>
    rw [rank,rank]
    constructor
    · intro e i l
      obtain ⟨d,f⟩ := Sample.block_inj e
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|z
      · exact f
      exact ih.mp d i z
    · intro d
      rw [ih.mpr (fun i l => d i (by omega)),d k (Nat.lt_succ_self _)]

structure Exit (s : Slice H) (h : H) (idH : H → Nat) where
  date : Nat
  old : H
  tag : Tag
  ok : s date h old
  final : ∃ t, ∀ i, t≤i → (tag i).val=idH old

abbrev Copy (s : Slice H) (h : H) (idH : H → Nat) := Option (Exit s h idH)

def proj : Copy s h idH → H
  | none => h
  | some x => x.old

def zeroTag : Tag := fun _ => ⟨0,Nat.zero_lt_succ _⟩

theorem retag (idH : H → Nat) {t : Nat} {w : H} (d : s t h w) (u : Tag) (k : Nat) :
    ∃ x : Exit s h idH, x.date=t ∧ x.old=w ∧ ∀ i, i<k → x.tag i=u i := by
  let y : Tag := fun i => if _ : k+idH w≤i then ⟨idH w,by omega⟩ else u i
  have a : ∃ t, ∀ i, t≤i → (y i).val=idH w := by
    refine ⟨k+idH w,fun i l => ?_⟩
    simp only [y,dif_pos l]
  refine ⟨⟨t,w,y,d,a⟩,rfl,rfl,fun i l => ?_⟩
  change y i=u i
  exact dif_neg (by omega)

/-- At stage k, only the first k departed cohorts show any tag. -/
def label (k : Nat) (x : Exit s h idH) : Nat :=
  if x.date<k then (rank x.tag k).val else 0

theorem label_iff {x y : Exit s h idH} (d : x.date=y.date) (k : Nat) :
    label k x=label k y ↔ (x.date<k → ∀ i, i<k → x.tag i=y.tag i) := by
  unfold label
  rw [← d]
  by_cases l : x.date<k
  · rw [if_pos l,if_pos l,← prefix_iff]
    exact ⟨fun e _ => Fin.ext e,fun e => congrArg Fin.val (e l)⟩
  rw [if_neg l,if_neg l]
  exact ⟨fun _ q => False.elim (l q),fun _ => rfl⟩

def key (t k : Nat) : Copy s h idH → Option (Nat × Nat)
  | none => none
  | some x => if x.date<t then some (x.date,label k x) else none

noncomputable def bundle (b : Nat → Nat) (s : Slice H) (h : H) (idH : H → Nat) :
    Slice (Copy s h idH) := fun t g w => key t (stage b t) g=key t (stage b t) w

theorem older {x y : Copy s h idH} {t u k l : Nat} (a : t≤u) (z : k≤l)
    (e : key u l x=key u l y) : key t k x=key t k y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      by_cases d : y.date<t
      · simp [key,show y.date<u by omega] at e
      simp [key,d]
  | some x =>
    cases y with
    | none =>
      by_cases d : x.date<t
      · simp [key,show x.date<u by omega] at e
      simp [key,d]
    | some y =>
      by_cases p : x.date<u
      · by_cases q : y.date<u
        · simp only [key,if_pos p,if_pos q,Option.some.injEq,Prod.mk.injEq] at e
          have d := e.1
          have f := (label_iff d l).mp e.2
          have g := (label_iff d k).mpr (fun r i w => f (by omega) i (by omega))
          simp [key,d,g]
        simp [key,p,q] at e
      by_cases q : y.date<u
      · simp [key,p,q] at e
      simp [key,show ¬x.date<t by omega,show ¬y.date<t by omega]

theorem mem (s : Slice H) (h : H) (idH : H → Nat) (b : Nat → Nat) :
    Memory (bundle b s h idH) :=
  ⟨fun _ => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
    fun t _ _ e => older (Nat.le_succ t) (advances b (Nat.le_succ t)) e⟩

theorem bundle_dist (inj : ∀ x y, idH x=idH y → x=y) (e : Escapes b) :
    Distinct (bundle b s h idH) := by
  intro x y z
  unfold bundle at z
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => have d := z (y.date+1);simp [key] at d
  | some x =>
    cases y with
    | none => have d := z (x.date+1);simp [key] at d
    | some y =>
      have p (n : Nat) := z (x.date+y.date+n+1)
      have q (n : Nat) : x.date=y.date ∧
          label (stage b (x.date+y.date+n+1)) x=label (stage b (x.date+y.date+n+1)) y := by
        have d := p n
        simp only [key,if_pos (show x.date<x.date+y.date+n+1 by omega),
          if_pos (show y.date<x.date+y.date+n+1 by omega),Option.some.injEq,Prod.mk.injEq] at d
        exact d
      have f : x.tag=y.tag := by
        funext i
        obtain ⟨n,l⟩ := reaches e (i+x.date+1)
        have m := l (x.date+y.date+n+1) (by omega)
        exact (label_iff (q n).1 _).mp (q n).2 (by omega) i (by omega)
      obtain ⟨u,a⟩ := x.final
      obtain ⟨v,c⟩ := y.final
      have g : x.old=y.old := inj _ _ (by
        rw [← a (u+v) (by omega),← c (u+v) (by omega),f])
      have d := (q 0).1
      cases x
      cases y
      simp only at d f g
      subst_vars
      rfl

end Foundations.FibExt
