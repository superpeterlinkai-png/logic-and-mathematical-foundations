import ThreePolarity
import TreeRank
/-!
# Two four-occurrence tests

A pulse is assigned to a history, not to an entire class. The first test
supplies a marked successor as well as fresh, permanently unmarked histories.
The second test reserves two different successors off the distinguished path.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm BinaryTree Blocks FoundationsCheck ThreeSingle
open FibArity (possible)
variable {H : Type} {s : Slice H} {h : H} {v : Val H}

theorem may (a : BForm) (t : Nat) : dst s v (possible a) t h ↔ ∃ x, s t h x ∧ dst s v a t x :=
  ⟨fun e => Classical.byContradiction fun u => e fun x b p => u ⟨x,b,p⟩,
    fun ⟨x,b,p⟩ e => e x b p⟩

def pulse :=
  conj (atom 1) (next (always (conj (neg (atom 0)) (neg (atom 1)))))

def reserve :=
  conj (always (conj (neg (atom 0)) (neg (atom 1))))
    (box (conj (sometimes (always (neg (atom 0))))
      (always (conj (implies (atom 0) (box (atom 0)))
        (conj (possible (next (conj (atom 0) (next (always (neg (atom 0)))))))
          (possible pulse))))))

def exits :=
  always (conj (box (neg (atom 2)))
    (conj (possible (next (conj (atom 2) (box (atom 3)))))
      (possible (next (conj (atom 2) (neg (atom 3)))))))

theorem costs :
    (scopes reserve).length=4 ∧ (scopes exits).length=4 ∧
    Encoding.depth reserve=2 ∧ Encoding.depth exits=2 ∧
    negCount true reserve=2 ∧ negCount true exits=2 ∧
    (ThreePolarity.inner false reserve).length=1 ∧
    (ThreePolarity.inner false exits).length=1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Supply (s : Slice H) (h : H) (v : Val H) extends Marks s h v : Prop where
  quiet : ∀ i, ¬v 1 i h
  fresh : ∀ x, s 0 h x → ∀ t, ∃ y, s t x y ∧ v 1 t y ∧
    ∀ n, t≤n → ¬v 0 (n+1) y ∧ ¬v 1 (n+1) y

theorem weak (e : dst s v reserve 0 h) : dst s v ThreeSingle.probe 0 h := by
  refine ⟨(glob ..).mpr (fun t l => ((glob ..).mp e.1 t l).1),fun x b =>
    ⟨(e.2 x b).1,(glob ..).mpr ?_⟩⟩
  intro t l
  have d := (glob ..).mp (e.2 x b).2 t l
  exact ⟨d.1,d.2.1⟩

theorem supply (m : Memory s) (e : dst s v reserve 0 h) : Supply s h v := by
  refine ⟨extract m (weak e),fun t => ((glob ..).mp e.1 t (Nat.zero_le _)).2,?_⟩
  intro x b t
  obtain ⟨y,u,p⟩ := (may ..).mp ((glob ..).mp (e.2 x b).2 t (Nat.zero_le _)).2.2
  exact ⟨y,u,p.1,fun n l => (glob ..).mp p.2 (n+1) (Nat.succ_le_succ l)⟩

theorem reserve_sat : FibExt.Sat reserve := by
  let S : Slice (Tree × Nat) := Sample.pull T Prod.fst
  let w : Val (Tree × Nat) := fun j t x =>
    if j=0 then paint 0 t x.1 else x.2=t+1
  have e : dst T paint ThreeSingle.probe 0 root := by
    refine ⟨(glob ..).mpr ?_,?_⟩
    · rintro (_|j) _
      · exact fun z => z
      exact fun z => z rfl
    intro x d
    refine ⟨paint_gamma stopMark (.inl rfl) x d, (glob ..).mpr ?_⟩
    intro n _
    refine ⟨(imp ..).mpr ?_,?_⟩
    · intro b y l
      change paint 0 n x at b
      change paint 0 n y
      cases n with
      | zero => exact b
      | succ n => simp only [paint,l n (Nat.lt_succ_self n)] at b ⊢;exact b
    intro z
    let y := reroute x n (atom 0)
    apply z y (fun _ b => (if_pos b).symm)
    refine ⟨?_,(glob ..).mpr ?_⟩
    · change y.val n≠none
      simp [y,reroute]
    rintro (_|j) l
    · exact False.elim (Nat.not_succ_le_zero _ l)
    exact fun b => b (by simp [y,reroute,show ¬j<n by omega,show j≠n by omega])
  refine ⟨_,S,w,(root,0),Sample.memory Tmem Prod.fst,(glob ..).mpr ?_,?_⟩
  · intro n l
    exact ⟨(glob ..).mp e.1 n l,Nat.zero_ne_add_one _⟩
  intro x d
  obtain ⟨b,_,u⟩ := (eventually ..).mp (e.2 x.1 d).1
  refine ⟨(eventually ..).mpr ⟨b,Nat.zero_le _,(glob ..).mpr fun i l =>
    (glob ..).mp u i l⟩,(glob ..).mpr ?_⟩
  intro t l
  obtain ⟨j,g⟩ := (glob ..).mp (e.2 x.1 d).2 t l
  refine ⟨(imp ..).mpr (fun p y a => (imp ..).mp j p y.1 a),?_,?_⟩
  · obtain ⟨y,p,z⟩ := (may ..).mp g
    exact (may ..).mpr ⟨(y,0),p,z.1,(glob ..).mpr fun i k => (glob ..).mp z.2 i k⟩
  let y : Tree := ⟨fun i => if i<t then x.1.val i else none,
    t,fun _ q => if_neg (Nat.not_lt.mpr q)⟩
  refine (may ..).mpr ⟨(y,t+1),fun _ q => (if_pos q).symm,rfl,(glob ..).mpr ?_⟩
  rintro (_|i) b
  · omega
  change ¬y.val i≠none ∧ t+1≠i+1+1
  exact ⟨fun p => p (if_neg (by omega)),by omega⟩

def Split (s : Slice H) (h : H) :=
  ∀ t, ∃ x y, FibExt.Leaves s h x t ∧ FibExt.Leaves s h y t ∧ ¬s (t+1) x y

theorem split (e : dst s v exits 0 h) : Split s h := by
  intro t
  have a := ((glob ..).mp e (t+1) (Nat.zero_le _)).1
  have b := ((glob ..).mp e t (Nat.zero_le _)).2
  obtain ⟨x,u,p⟩ := (may ..).mp b.1
  obtain ⟨y,w,q⟩ := (may ..).mp b.2
  exact ⟨x,y,⟨u,fun z => a x z p.1⟩,⟨w,fun z => a y z q.1⟩,fun z => q.2 (p.2 y z)⟩

theorem exits_sat : FibExt.Sat exits := by
  let w : Val Tree := fun j t x =>
    if j=2 then ¬T t root x else x.val (t-1)=some (atom 3)
  refine ⟨Tree,T,w,root,Tmem,(glob ..).mpr ?_⟩
  intro t _
  have out (i : Nat) : w 2 (t+1) (reroute root t (atom i)) := by
    intro u
    have b := u t (Nat.lt_succ_self _)
    simp [root,reroute] at b
  refine ⟨fun _ b e => e b,?_,?_⟩
  · refine (may ..).mpr ⟨reroute root t (atom 3),fun _ l => (if_pos l).symm,out 3,?_⟩
    intro y d
    have b := d t (Nat.lt_succ_self _)
    change w 3 (t+1) y
    simp [w,←b,reroute]
  · refine (may ..).mpr ⟨reroute root t (atom 2),fun _ l => (if_pos l).symm,out 2,?_⟩
    change ¬w 3 (t+1) (reroute root t (atom 2))
    simp [w,reroute]

end Foundations.Higher
