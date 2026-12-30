import HigherSigned
import NegativeBudget
/-!
# Two marked exits and one extra exit

A bounded-negative test supplies two distinct departures along which a
specified history can continue. The extra departure has no such guarantee.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck ThreeSingle ThreePolarity
open FibExt (Leaves)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {w : Val Tree}
  {π : H → Tree} {P N B R S : List BForm} {n t : Nat} {a f : BForm}

def request (i j : Nat) :=
  FibArity.possible (conj (always (box (atom i))) (next (neg (atom j))))

def third :=
  always (conj (request 0 1) (conj (request 1 0)
    (FibArity.possible (next (conj (neg (atom 0)) (neg (atom 1)))))))

theorem third_cost : (scopes third).length=5 ∧ negCount true third=3 ∧
    Encoding.depth third=2 ∧ BitSyntax.extent third=2 := ⟨rfl,rfl,rfl,rfl⟩

def Triple (s : Slice H) (h : H) :=
  ∀ t, ∃ x y z, Leaves s h x t ∧ Leaves s h y t ∧ Leaves s h z t ∧
    ¬s (t+1) x y ∧ ¬s (t+1) x z ∧ ¬s (t+1) y z

theorem triple (m : Memory s) (e : dst s v third 0 h) : Triple s h := by
  have both (t : Nat) (g : H) (l : s t h g) : v 0 t g ∧ v 1 t g := by
    have b := (glob ..).mp e t (Nat.zero_le _)
    obtain ⟨a,p,c⟩ := (may ..).mp b.1
    obtain ⟨b',r,d⟩ := (may ..).mp b.2.1
    exact ⟨(glob ..).mp c.1 t (Nat.le_refl _) g ((m.eqv _).trans ((m.eqv _).symm p) l),
      (glob ..).mp d.1 t (Nat.le_refl _) g ((m.eqv _).trans ((m.eqv _).symm r) l)⟩
  intro t
  have b := (glob ..).mp e t (Nat.zero_le _)
  obtain ⟨x,p,c⟩ := (may ..).mp b.1
  obtain ⟨y,q,d⟩ := (may ..).mp b.2.1
  obtain ⟨z,r,f⟩ := (may ..).mp b.2.2
  have a := (glob ..).mp c.1 (t+1) (Nat.le_succ _)
  have g := (glob ..).mp d.1 (t+1) (Nat.le_succ _)
  exact ⟨x,y,z,⟨p,fun l => c.2 (both _ x l).2⟩,⟨q,fun l => d.2 (both _ y l).1⟩,
    ⟨r,fun l => f.1 (both _ z l).1⟩,fun l => d.2 (a y l),
      fun l => f.1 (a z l),fun l => f.2 (g z l)⟩

theorem third_sat : FibExt.Sat third := by
  let w : Val Tree := fun i t x => ∀ j, j<t → x.val j=none ∨ x.val j=some (atom i)
  have give (t i j : Nat) (a : i≠j) : dst T w (request i j) t root := by
    let y := reroute root t (atom i)
    refine (may ..).mpr ⟨y,fun _ l => (if_pos l).symm,(glob ..).mpr ?_,?_⟩
    · intro k _ g e b l
      rw [←e b l]
      by_cases d : b=t
      · exact .inr (by simp [y,reroute,d])
      exact .inl (by simp [y,reroute,root,d])
    · intro b
      have r := b t (Nat.lt_succ_self _)
      simp [y,reroute,a] at r
  refine ⟨Tree,T,w,root,Tmem,(glob ..).mpr ?_⟩
  intro t _
  let y := reroute root t (atom 2)
  refine ⟨give t 0 1 (by decide),give t 1 0 (by decide),
    (may ..).mpr ⟨y,fun _ l => (if_pos l).symm,?_,?_⟩⟩
  all_goals
    intro b
    have r := b t (Nat.lt_succ_self _)
    simp [y,reroute] at r

theorem extra (m : Memory s) (e : Triple s h) (t : Nat) (x y : H) :
    ∃ z, Leaves s h z t ∧ ¬s (t+1) x z ∧ ¬s (t+1) y z := by
  obtain ⟨a,b,c,u,w,r,ab,ac,bc⟩ := e t
  have unique (d f g : H) (q : s (t+1) d f) (p : s (t+1) d g) : s (t+1) f g :=
    (m.eqv _).trans ((m.eqv _).symm q) p
  apply Classical.byContradiction
  intro z
  have one (d : H) (p : Leaves s h d t) : s (t+1) x d ∨ s (t+1) y d :=
    Classical.or_iff_not_imp_left.mpr fun l => Classical.byContradiction fun f => z ⟨d,p,l,f⟩
  rcases one a u with p|p <;> rcases one b w with q|q <;> rcases one c r with v|v
  all_goals solve
    | exact ab (unique _ _ _ p q)
    | exact ac (unique _ _ _ p v)
    | exact bc (unique _ _ _ q v)

structure Place (s : Slice H) (h : H) (w : Val Tree) (π : H → Tree)
    (P N : List BForm) (n : Nat) (x : H) (d : Tree) extends Local s h w π P N (n+1) : Prop where
  range : ∀ y, s 0 h y → T n d (π y)
  entry : ∃ y, s (n+1) x y ∧ π y=d

def Available (s : Slice H) (h : H) (w : Val Tree) (P N : List BForm) (n : Nat) (x : H) :=
  ∀ d, ∃ π, Place s h w π P N n x d

theorem available (m : Memory s) (u : Fill s h w P N) (e : Leaves s h x t) :
    Available s h w P N t x := by
  intro d
  obtain ⟨π,q⟩ := u t d
  exact ⟨π,q.toLocal,q.range,q.entry _ (earlier m e.1 (Nat.zero_le _))⟩

def PairAt (s : Slice H) (h : H) (w : Val Tree) (P N : List BForm) :=
  ∀ t, ∃ x y, Leaves s h x t ∧ Leaves s h y t ∧ ¬s (t+1) x y ∧
    Available s h w P N t x ∧ Available s h w P N t y

def code (f g : BForm) (n : Nat) (d : Tree) : Tree :=
  ⟨fun j => if n<j then (d.val j).map (fun a => if a=atom 0 then f else g) else none,by
    obtain ⟨k,u⟩ := d.property
    exact ⟨k,fun i l => by simp [u i l]⟩⟩

def tokens := [atom 0, atom 1]

theorem coded (m : Memory s) (z : ThreeSingle.Routes s h tokens π) (b : N.length≤2)
    (w : Val Tree) (P : List BForm) (o : ∀ j, n<j → (π x).val j=none) :
    Available s h w P N n x := by
  obtain ⟨f,g,r⟩ := at_most_two _ b
  let p := fun y => code f g n (π y)
  have start : p x=root := by
    apply Subtype.eq
    funext j
    by_cases l : n<j
    · simp [p,code,o j l,root]
    simp [p,code,l,root]
  have forth (y : H) (u : s 0 h y) (t : Nat) (a : H) (e : s t y a) : T t (p y) (p a) := by
    intro i l
    simp only [p,code,z.forth y u t a e i l]
  intro d
  let F := fun y => endpt Tmem w d (p y)
  refine ⟨F,⟨?_,?_⟩,?_,x,(m.eqv _).refl _,by dsimp only [F];rw [start,root_ok]⟩
  · intro t _ y u a e i _
    have q := linked Tmem w d (p a) t
    rw [←samePrefix Tmem w d (forth y u t a e)] at q
    exact equal Tmem ((Tmem.eqv _).trans ((Tmem.eqv _).symm (linked Tmem w d (p y) t)) q) i w
  · intro t l y u a e c
    have h' : ∃ j ∈ tokens, (if j=atom 0 then f else g)=a := by
      rcases r a e with rfl|rfl
      · exact ⟨atom 0,.head _,rfl⟩
      exact ⟨atom 1,.tail _ (.head _),rfl⟩
    obtain ⟨j,k,v⟩ := h'
    obtain ⟨b,q,i⟩ := z.ask y u t j k
    have at_t : (p b).val t=some a := by
      simp [p,code,i,reroute,show n<t from l,v]
    have after : ∀ j, t+1≤j → (p b).val j=none := by
      intro j l'
      simp [p,code,i,reroute,show ¬j<t by omega,show j≠t by omega]
    refine ⟨b,q,fun e' => c ?_⟩
    dsimp only [F] at e'
    rw [stop Tmem w d (p b) after] at e'
    have y' := (advance Tmem w d (p b) t).2.2 a at_t e'
    rw [←samePrefix Tmem w d (forth y u t b q)] at y'
    exact (equal Tmem (linked Tmem w d (p y) t) a w).mp y'
  intro y _
  have a : T n root (p y) := by
    intro i l
    simp [p,code,root,show ¬n<i by omega]
  have e := linked Tmem w d (p y) n
  rw [←samePrefix Tmem w d a,stable Tmem w d root (n:=0) (fun _ _ => rfl) (Nat.zero_le n)] at e
  exact e

theorem pair_at (m : Memory s) (e : dst s v (NegativeBudget.check 2) 0 h)
    (w : Val Tree) (P : List BForm) (b : N.length≤2) : PairAt s h w P N := by
  obtain ⟨π,p⟩ := NegativeBudget.routes m e (l:=tokens) (Nat.le_refl _)
  intro t
  have give (a : BForm) (k : a∈tokens) : ∃ x, Leaves s h x t ∧
      (π x).val t=some a ∧ Available s h w P N t x := by
    obtain ⟨x,q,z⟩ := p.ask h ((m.eqv _).refl _) t a k
    have mark : (π x).val t=some a := by simp [z,reroute]
    refine ⟨x,⟨q,?_⟩,mark,coded m p b w P ?_⟩
    · intro l
      have g := p.forth h ((m.eqv _).refl _) (t+1) x l t (Nat.lt_succ_self _)
      rw [p.main,mark] at g
      cases g
    intro j a
    simp [z,reroute,show ¬j<t by omega,show j≠t by omega]
  obtain ⟨x,u,r,f⟩ := give _ (.head _)
  obtain ⟨y,k,g,o⟩ := give _ (.tail _ (.head _))
  refine ⟨x,y,u,k,?_,f,o⟩
  intro d
  have j := p.forth x (earlier m u.1 (Nat.zero_le _)) (t+1) y d t (Nat.lt_succ_self _)
  rw [r,g] at j
  cases j
end Foundations.Higher
