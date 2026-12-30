import HigherMany
/-!
# Marked exits at arbitrary negative budgets

A marked departure is followed by a completely blank tail. Its later
requests may be recoded independently of the tag identifying that exit.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck ThreeSingle ThreePolarity
open FibExt (Leaves)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N B R S : List BForm} {n t k : Nat} {a f : BForm}

def translate (N : List BForm) : BForm → BForm
  | atom i => N.getD i (atom 0)
  | _ => atom 0

def clip (N : List BForm) (n : Nat) (d : Tree) : Tree :=
  ⟨fun j => if n<j then (d.val j).map (translate N) else none,by
    obtain ⟨k,u⟩ := d.property
    exact ⟨k,fun i l => by simp [u i l]⟩⟩

theorem marked_place (m : Memory s) (z : ThreeSingle.Routes s h (LogCheck.letters k) π)
    (b : N.length≤k) (w : Val Tree) (P : List BForm) (o : ∀ j, n<j → (π x).val j=none) :
    Available s h w P N n x := by
  let p := fun y => clip N n (π y)
  have start : p x=root := by
    apply Subtype.eq
    funext j
    by_cases l : n<j
    · simp [p,clip,o j l,root]
    simp [p,clip,l,root]
  have forth (y : H) (u : s 0 h y) (t : Nat) (a : H) (e : s t y a) : T t (p y) (p a) := by
    intro i l
    simp only [p,clip,z.forth y u t a e i l]
  intro d
  let F := fun y => endpt Tmem w d (p y)
  refine ⟨F,⟨?_,?_⟩,?_,x,(m.eqv _).refl _,by dsimp only [F];rw [start,root_ok]⟩
  · intro t _ y u a e i _
    have q := linked Tmem w d (p a) t
    rw [←samePrefix Tmem w d (forth y u t a e)] at q
    exact equal Tmem ((Tmem.eqv _).trans ((Tmem.eqv _).symm (linked Tmem w d (p y) t)) q) i w
  · intro t l y u a e c
    obtain ⟨i,h'⟩ := List.mem_iff_get.mp e
    have v : translate N (atom i.val)=a := by
      simp [translate,List.getD,List.get?_eq_get i.isLt,h']
    obtain ⟨b,q,i'⟩ := z.ask y u t (atom i.val)
      ((LogCheck.letters_spec k).2 _ (Nat.lt_of_lt_of_le i.isLt b))
    have at_t : (p b).val t=some a := by
      simp [p,clip,i',reroute,show n<t from l,v]
    have after : ∀ j, t+1≤j → (p b).val j=none := by
      intro j l'
      simp [p,clip,i',reroute,show ¬j<t by omega,show j≠t by omega]
    refine ⟨b,q,fun e' => c ?_⟩
    dsimp only [F] at e'
    rw [stop Tmem w d (p b) after] at e'
    have y' := (advance Tmem w d (p b) t).2.2 a at_t e'
    rw [←samePrefix Tmem w d (forth y u t b q)] at y'
    exact (equal Tmem (linked Tmem w d (p y) t) a w).mp y'
  intro y _
  have a : T n root (p y) := by
    intro i l
    simp [p,clip,root,show ¬n<i by omega]
  have e := linked Tmem w d (p y) n
  rw [←samePrefix Tmem w d a,stable Tmem w d root (n:=0) (fun _ _ => rfl) (Nat.zero_le n)] at e
  exact e

def Enough (s : Slice H) (h : H) (w : Val Tree) (P N : List BForm) (k : Nat) :=
  ∀ t, ∃ x : Fin k → H, (∀ i, Leaves s h (x i) t) ∧
    (∀ i j, s (t+1) (x i) (x j) → i=j) ∧ ∀ i, Available s h w P N t (x i)

theorem enough_marked (m : Memory s) (e : dst s v (NegativeBudget.check k) 0 h)
    (w : Val Tree) (P : List BForm) (b : N.length≤k) : Enough s h w P N k := by
  obtain ⟨π,p⟩ := NegativeBudget.routes m e (l:=LogCheck.letters k)
    (Nat.le_of_eq (LogCheck.letters_spec k).1)
  intro t
  have give (i : Fin k) : ∃ x, Leaves s h x t ∧
      (π x).val t=some (atom i.val) ∧ Available s h w P N t x := by
    obtain ⟨x,q,z⟩ := p.ask h ((m.eqv _).refl _) t _ ((LogCheck.letters_spec k).2 _ i.isLt)
    have mark : (π x).val t=some (atom i.val) := by simp [z,reroute]
    refine ⟨x,⟨q,?_⟩,mark,marked_place m p b w P ?_⟩
    · intro l
      have g := p.forth h ((m.eqv _).refl _) (t+1) x l t (Nat.lt_succ_self _)
      rw [p.main,mark] at g
      cases g
    intro j a
    simp [z,reroute,show ¬j<t by omega,show j≠t by omega]
  refine ⟨fun i => (give i).choose,fun i => (give i).choose_spec.1,?_,
    fun i => (give i).choose_spec.2.2⟩
  intro i j d
  have b' := p.forth _ (earlier m (give i).choose_spec.1.1 (Nat.zero_le _))
    (t+1) _ d t (Nat.lt_succ_self _)
  rw [(give i).choose_spec.2.1,(give j).choose_spec.2.1] at b'
  exact Fin.ext (BForm.atom.inj (Option.some.inj b'))

theorem spare (m : Memory s) (e : Exits s h (k+1)) (t : Nat) (x : Fin k → H) :
    ∃ z, Leaves s h z t ∧ ∀ i, ¬s (t+1) (x i) z := by
  obtain ⟨y,w,u⟩ := e t
  apply Classical.byContradiction
  intro bad
  have collision (j : Fin (k+1)) : ∃ i, s (t+1) (x i) (y j) :=
    Classical.byContradiction fun q => bad ⟨_,w j,fun i a => q ⟨i,a⟩⟩
  let a := fun j => (collision j).choose
  have inj (i j) (l : a i=a j) : i=j := by
    have p : s (t+1) (x (a i)) (y i) := (collision i).choose_spec
    rw [l] at p
    exact u i j ((m.eqv _).trans ((m.eqv _).symm p) (collision j).choose_spec)
  exact Nat.not_succ_le_self k (LinearSplit.limit_of_injection a inj)

end Foundations.Higher
