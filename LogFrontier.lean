import LogMenus
set_option autoImplicit false
namespace Foundations.LogCheck
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical
variable {j k : Nat}

def letters : Nat → List BForm
  | 0 => []
  | j+1 => atom j :: letters j

theorem letters_spec (j : Nat) : (letters j).length=j ∧ ∀ n, n<j → atom n ∈ letters j := by
  induction j with
  | zero => exact ⟨rfl,fun n h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    refine ⟨by simp [letters,ih.1],?_⟩
    intro n l
    by_cases e : n=j
    · subst n;exact List.Mem.head _
    exact List.Mem.tail _ (ih.2 _ (by omega))

theorem fails (u : 0<j) : ¬NegativeBudget.Universal (F j) (origin j) j := by
  intro a
  obtain ⟨v,b⟩ := (NegativeBudget.criterion (mem j) (origin j) j).mp a
  have marked := (letters_spec j).2
  obtain ⟨p,c⟩ := NegativeBudget.routes (mem j) b (l:=letters j) (Nat.le_of_eq (letters_spec _).1)
  let o : Fin j := ⟨0,u⟩
  let d : W j := Sum.inr (o,o,root)
  obtain ⟨y,e,q⟩ := c.ask d (start _ _) 1 _ (marked 0 u)
  obtain ⟨i,r,w,rfl,_⟩ := only_right (by decide : 1≤1) e
  have blank : (p (.inr (i,r,w))).val 2=none := by rw [q];simp [reroute]
  have witnesses (n : Fin (j+1)) : ∃ k : Fin j, ∃ x,
      (p (.inr (i,k,x))).val 2=if n.val<j then some (atom n.val) else none := by
    split
    · next t =>
      obtain ⟨z,g,h⟩ := c.ask (.inr (i,r,w)) (start _ _) 2 _ (marked n.val t)
      obtain ⟨m,k,x,rfl,g,_⟩ := only_right (by decide : 1≤2) g
      have f := g (Nat.le_refl _)
      subst m
      exact ⟨k,x,by rw [h];simp [reroute]⟩
    exact ⟨r,w,blank⟩
  let f : Fin (j+1) → Fin j := fun n => (witnesses n).choose
  apply Nat.not_succ_le_self j
  apply LinearSplit.limit_of_injection f
  intro n m eq
  obtain ⟨x,h⟩ := (witnesses n).choose_spec
  obtain ⟨z,t⟩ := (witnesses m).choose_spec
  change (p (.inr (i,f n,x))).val 2=_ at h
  change (p (.inr (i,f m,z))).val 2=_ at t
  rw [eq] at h
  have g := h.symm.trans ((c.forth _ (start _ _) 3 _ (three i (f m) x z) 2 (by decide)).trans t)
  apply Fin.ext
  split at g <;> split at g <;> simp at g <;> omega

def threshold (j : Nat) := j+j.log2+2

/-- The sharp cost, including the positive guard shared across all requests. -/
theorem frontier (l : 0<j) (k : Nat) :
    (∀ {H : Type} (s : Slice H) (h : H), Memory s →
      Universal k s h → NegativeBudget.Universal s h j) ↔ threshold j ≤ k := by
  constructor
  · intro b
    by_cases g : threshold j ≤ k
    · exact g
    apply False.elim
    exact fails l (b _ _ (mem j) fun a c =>
      supports j l a (Nat.le_trans c (by unfold threshold at g;omega)))
  intro u H s h m p
  apply (iff_negative m h (Nat.lt_log2_self (n:=j))).mpr
  exact p _ (by rw [(resources ..).1];unfold threshold at u;omega) (possible ..)

/-- Arbitrary suites, with a separately chosen valuation for each formula. -/
def CanTest (j k : Nat) :=
  ∃ P : BForm → Prop, (∀ a, P a → (scopes a).length≤k) ∧
    ∀ {H : Type} (s : Slice H) (h : H), Memory s →
      (NegativeBudget.Universal s h j ↔ ∀ a, P a → ∃ v, dst s v a 0 h)

theorem optimal (l : 0<j) (k : Nat) : CanTest j k ↔ threshold j ≤ k := by
  constructor
  · rintro ⟨P,e,c⟩
    apply (frontier l k).mp
    intro H s h m b
    apply (c _ _ m).mpr
    intro a w
    obtain ⟨v,d⟩ := (c T root Tmem).mp (fun f _ => FoundationsCheck.universal f) a w
    exact b a (e a w) ⟨_,_,_,_,Tmem,d⟩
  intro u
  refine ⟨fun a => a=probe j (j.log2+1),fun a e => ?_,fun s h m => ?_⟩
  · rw [e,(resources ..).1];unfold threshold at u;omega
  rw [iff_negative m h (Nat.lt_log2_self (n:=j))]
  exact ⟨fun d a e => e.symm ▸ d,fun d => d _ rfl⟩

theorem step (l : 0<j) :
    Universal (threshold j - 1) (F j) (origin j) ∧ ¬Universal (threshold j) (F j) (origin j) := by
  refine ⟨supports j l,fun u => fails l ?_⟩
  exact (frontier l _).mpr (Nat.le_refl _) _ _ (mem j) u

end Foundations.LogCheck
