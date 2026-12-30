import OneScope
set_option autoImplicit false

/- The dependency in a record runs strictly to earlier rows. The acceptance
   request is separate and may point into the future or to this very record. -/
namespace Foundations.Two
open Recall Recall.BForm Blocks Encoding BinaryTree
variable {J A K H I : Type}

structure Grid (J A K : Type) where
  start : J → A
  near : J → K → J
  update : J → (K → A) → A
  final : J → A → Prop

structure Claim (J A : Type) where
  time : Nat
  col : J
  sym : A

structure Record (J A K : Type) where
  offer : Claim J A
  goal : Claim J A
  prev : K → A

namespace Grid
variable (B : Grid J A K)

def cell : Nat → J → A
  | 0 => B.start
  | t+1 => fun j => B.update j (fun k => cell t (B.near j k))

def Reaches := ∃ t j, B.final j (B.cell t j)

def Legal (d : Record J A K) := B.final d.goal.col d.goal.sym ∧
  d.offer.sym = match d.offer.time with
    | 0 => B.start d.offer.col
    | _+1 => B.update d.offer.col d.prev

def Asks (d : Record J A K) (c : Claim J A) :=
  c=d.goal ∨ (c.time+1=d.offer.time ∧ ∃ k, c.col=B.near d.offer.col k ∧ c.sym=d.prev k)

def Keeps (R : H → Record J A K) :=
  (∀ g, B.Legal (R g)) ∧ ∀ g c, B.Asks (R g) c → ∃ w, (R w).offer=c

theorem forced {R : H → Record J A K} (e : B.Keeps R) (n : Nat) (g : H)
    (u : (R g).offer.time=n) : (R g).offer.sym = B.cell n (R g).offer.col := by
  induction n generalizing g with
  | zero =>
    have z := (e.1 g).2
    rw [u] at z
    exact z
  | succ n ih =>
    have z := (e.1 g).2
    rw [u] at z
    rw [z,cell]
    apply congrArg (B.update _)
    funext k
    let c : Claim J A := ⟨n,B.near (R g).offer.col k,(R g).prev k⟩
    obtain ⟨w,h⟩ := e.2 g c (.inr ⟨u.symm,k,rfl,rfl⟩)
    have y := ih w (congrArg Claim.time h)
    rw [h] at y
    exact y

theorem sound {R : H → Record J A K} (e : B.Keeps R) (g : H) : B.Reaches := by
  obtain ⟨w,h⟩ := e.2 g (R g).goal (.inl rfl)
  have eq := B.forced e (R g).goal.time w (congrArg Claim.time h)
  rw [h] at eq
  exact ⟨_,_,eq ▸ (e.1 g).1⟩

def actual (goal : Claim J A) (x : Nat × J) : Record J A K :=
  ⟨⟨x.1,x.2,B.cell x.1 x.2⟩,goal,fun k => B.cell (x.1-1) (B.near x.2 k)⟩

theorem complete {t : Nat} {j : J} (e : B.final j (B.cell t j)) :
    B.Keeps (B.actual ⟨t,j,B.cell t j⟩) := by
  constructor
  · rintro ⟨_ | n,i⟩ <;> exact ⟨e,rfl⟩
  · rintro ⟨n,i⟩ c (rfl|⟨a,k,h,z⟩)
    · exact ⟨(t,j),rfl⟩
    · change c.time+1=n at a
      subst n
      refine ⟨(c.time,c.col),?_⟩
      change c.col=B.near i k at h
      change c.sym=B.cell c.time (B.near i k) at z
      change Claim.mk c.time c.col (B.cell c.time c.col)=c
      rw [←h] at z
      exact congrArg (Claim.mk c.time c.col) z.symm

/-- The only inner test is at the very position of the request. -/
def query (valid ask : BForm) : BForm :=
  box (conj valid (always (implies ask (neg (box (atom 0))))))

theorem shape {valid ask : BForm} (a : depth valid=0) (b : depth ask=0)
    (c : BitSyntax.extent valid=1) (d : BitSyntax.extent ask=1) :
    (scopes (query valid ask)).length=2 ∧ depth (query valid ask)=2 ∧
    BitSyntax.extent (query valid ask)=1 := by
  have e := pure_scopes _ a
  have f := pure_scopes _ b
  constructor
  · simp only [query,always,implies,sometimes,truth,scopes,e,f];rfl
  constructor
  · simp only [query,always,implies,sometimes,truth,depth,a,b];rfl
  · unfold BitSyntax.extent at *
    simp only [query,always,implies,sometimes,truth,embed,Definitions.limit,c,d];rfl

abbrev Bit := Nat → Prop
def holds (q : Bit) (f : BForm) (t : Nat) := Polarity.read (fun _ => q) f t

/-- Specifications for the pure-LTL part, independent of history operators.
    An idle slot may be false, but an actual request must use a ticket. -/
structure Coding (valid ask : BForm) (slot : Claim J A → Nat) : Prop where
  clean : depth valid=0 ∧ depth ask=0
  parse : ∀ q, holds q valid 0 → ∃ d, B.Legal d ∧
    (∀ c, B.Asks d c → holds q ask (slot c)) ∧ (∀ c, ¬q (slot c) → d.offer=c)
  write : ∀ d, B.Legal d → ∃ q, holds q valid 0 ∧ ¬q (slot d.offer) ∧
    ∀ n, holds q ask n → ∃ c, B.Asks d c ∧ n=slot c

theorem along (s : Slice H) (v : Val H) (h : H) (f : BForm) (a : depth f=0)
    (b : BitSyntax.extent f ≤ 1) (t : Nat) :
    dst s v f t h ↔ holds (fun n => v 0 n h) f t := by
  unfold holds Polarity.read
  induction f generalizing t with
  | atom j =>
    change j+1 ≤ 1 at b
    rw [show j=0 by omega]
    exact Iff.rfl
  | next _ ih => exact ih a b _
  | neg _ ih => exact not_congr (ih a b _)
  | box _ _ => exact False.elim (Nat.succ_ne_zero _ a)
  | conj x y ih jh | untilF x y ih jh =>
    have m := Nat.max_le.mp (show max (BitSyntax.extent x) (BitSyntax.extent y) ≤ 1 from b)
    have l : depth x=0 := by simp only [depth] at a;omega
    have r : depth y=0 := by simp only [depth] at a;omega
    simp only [dst,ih l m.1,jh r m.2]

variable {valid ask : BForm} {slot : Claim J A → Nat}
theorem decode (c : B.Coding valid ask slot) (a : BitSyntax.extent valid ≤ 1)
    (b : BitSyntax.extent ask ≤ 1) {s : Slice H} {v : Val H} {h : H}
    (m : Memory s) (e : dst s v (query valid ask) 0 h) : B.Reaches := by
  let U := {g // s 0 h g}
  let w (g : U) := fun n => v 0 n g.val
  have Z (g : U) := c.parse (w g) ((along _ _ _ valid c.clean.1 a 0).mp (e g.val g.property).1)
  let R (g : U) := Classical.choose (Z g)
  have z (g : U) := Classical.choose_spec (Z g)
  apply B.sound (R:=R) _ (⟨h,(m.eqv 0).refl h⟩ : U)
  refine ⟨fun g => (z g).1,?_⟩
  intro g y r
  have hit := (along s v g.val ask c.clean.2 b (slot y)).mpr ((z g).2.1 y r)
  have test := (imp ..).mp ((glob ..).mp (e g.val g.property).2 (slot y) (Nat.zero_le _)) hit
  apply Classical.byContradiction
  intro no
  apply test
  intro u p
  let d : U := ⟨u,(m.eqv 0).trans g.property (past m 0 _ _ _ (Nat.zero_le _) p)⟩
  exact Classical.byContradiction fun j => no ⟨d,(z d).2.2 y j⟩

theorem two_boxes [DecidableEq I] [Tableau.Enum I] (i : I)
    (c : B.Coding valid ask slot) (a : BitSyntax.extent valid ≤ 1)
    (b : BitSyntax.extent ask ≤ 1) :
    Tableau.Sat (embed I (query valid ask)) ↔ B.Reaches := by
  rw [Tableau.initial_iff i]
  constructor
  · rintro ⟨S,M,h,e⟩
    exact B.decode c a b (forget i M.frame) ((embed_iff ..).mp e)
  · rintro ⟨t,j,y⟩
    let R := B.actual ⟨t,j,B.cell t j⟩
    have ok : B.Keeps R := B.complete y
    have z (g : Nat × J) := c.write (R g) (ok.1 g)
    let w (g : Nat × J) := Classical.choose (z g)
    have W (g : Nat × J) := Classical.choose_spec (z g)
    let u : Slice (Nat × J) := fun _ _ _ => True
    have m : Memory u :=
      ⟨fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ => id⟩
    let v : Val (Nat × J) := fun _ n g => w g n
    refine ⟨Nat × J,⟨u,extend I m,v⟩,(t,j),(embed_iff ..).mpr ?_⟩
    intro g _
    refine ⟨(along u v g valid c.clean.1 a 0).mpr (W g).1,(glob ..).mpr ?_⟩
    intro n _
    apply (imp ..).mpr
    intro r l
    obtain ⟨x,p,e⟩ := (W g).2.2 n ((along u v g ask c.clean.2 b n).mp r)
    obtain ⟨d,f⟩ := ok.2 g x p
    have y := l d trivial
    rw [e,←f] at y
    exact (W d).2.1 y
end Grid
end Foundations.Two
