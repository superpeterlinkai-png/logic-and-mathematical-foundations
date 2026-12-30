import PowerReserve
set_option autoImplicit false
namespace Foundations.Power
open Recall Recall.BForm BinaryTree ThreeSingle ThreePolarity FoundationsCheck Blocks Classical Higher
open LogCheck (tag bits asks tags Matches sync request matches_unique)
variable {H : Type} {s : Slice H} {h x y : H} {v : Val H} {t p j : Nat}

theorem possible (p : Nat) : FibExt.Sat (check p) := by
  have e := LogCheck.realized (2^p-1) p
  let r := Sample.pull T (@Prod.fst Tree Nat)
  let w : Val (Tree × Nat) := fun i t a => if i=p then a.2=t+1 else LogCheck.colors i t a.1
  have eq (a : Tree × Nat) (t i : Nat) : Matches w t a i p ↔ Matches LogCheck.colors t a.1 i p := by
    unfold Matches
    exact forall_congr' fun b => forall_congr' fun l => by simp [w,show b≠p by omega]
  refine ⟨_,r,w,(root,0),Sample.memory Tmem Prod.fst,(glob ..).mpr ?_,?_⟩
  · intro t l
    exact ⟨(tags ..).mpr ((eq _ _ _).mpr ((tags ..).mp ((glob ..).mp e.1 t l))),
      show ¬w p t (root,0) by simp [w]⟩
  intro x u
  obtain ⟨g,k⟩ := e.2 x.1 u
  obtain ⟨t,l,c⟩ := (eventually ..).mp g
  refine ⟨(eventually ..).mpr ⟨t,l,(glob ..).mpr fun j q =>
    (tags ..).mpr ((eq _ _ _).mpr ((tags ..).mp ((glob ..).mp c j q)))⟩,(glob ..).mpr ?_⟩
  intro n d
  have b := (glob ..).mp k n d
  refine ⟨⟨(sync ..).mpr ?_,(request ..).mpr ?_⟩,(may ..).mpr ?_⟩
  · intro i j o y f
    have neq : i≠p := by omega
    simpa only [w,if_neg neq] using (sync ..).mp b.1 i j
      (by simpa only [w,if_neg neq] using o) y.1 f
  · intro i z
    obtain ⟨y,f,q,g⟩ := (request ..).mp b.2 i z
    exact ⟨(y,0),f,(eq _ _ _).mpr q,fun a e => (eq _ _ _).mpr (g _ e)⟩
  let y : Tree := ⟨fun i => if i<n then x.1.val i else none,
      n,fun i b => if_neg (by omega)⟩
  refine ⟨(y,n+1),show T n x.1 y from fun i l => (if_pos l).symm,
    show w p n (y,n+1) by simp [w],(glob ..).mpr ?_⟩
  rintro (_|j) z
  · omega
  refine ⟨(tags ..).mpr ((eq _ _ _).mpr (LogCheck.blank _ ?_)),?_⟩
  · exact if_neg (by omega)
  show ¬ w p (j+1) (y,n+1)
  simp [w];omega

def Anchored (p : Nat) (s : Slice H) (h : H) :=
  ∀ a b, negCount false a + negCount false b ≤ p →
    FibExt.Sat (conj a (box b)) → ∃ v, dst s v (conj a (box b)) 0 h

theorem full (m : Memory s) (r : Rich s h v (2^p)) : Anchored p s h := by
  intro a b l sat
  obtain ⟨w,z⟩ := FoundationsCheck.universal _ sat
  let P := demand false a ++ demand false b
  let N := demand true a ++ demand true b
  have cp : 2^P.length≤2^p := Nat.pow_le_pow_of_le_right (by decide)
    (by simpa [P,ThreeSingle.length] using l)
  obtain ⟨π,q,f⟩ := lift m r w P cp 0 root
  have c := grouped_local (N:=N) q (Nat.le_refl _)
  have u : Route s h w π P N P N :=
    ⟨c,f rfl,fun t => c.pos t (Nat.zero_le _) h ((m.eqv _).refl _),
      fun t => c.neg t (Nat.zero_le _) h ((m.eqv _).refl _)⟩
  refine ⟨_,(Higher.follow m u a 0 h ((m.eqv _).refl _) false (by simp)).1
    (fun _ e => List.mem_append_of_mem_left _ e)
    (fun _ e => List.mem_append_of_mem_left _ e) ?_,?_⟩
  · rw [f rfl];exact z.1
  intro y e
  exact (Higher.follow m u b 0 y e false (by simp)).1
    (fun _ g => List.mem_append_of_mem_right _ g)
    (fun _ g => List.mem_append_of_mem_right _ g) (z.2 _ (fun _ t => by omega))

theorem anchored_iff (m : Memory s) (h : H) (u : 0<p) :
    Anchored p s h ↔ ∃ v, dst s v (check p) 0 h := by
  refine ⟨fun e => e (always (tailMark p)) (core p) (Nat.le_of_eq (cost p).2.1) (possible p),?_⟩
  rintro ⟨v,e⟩
  obtain ⟨r⟩ := resources m u e
  exact full m r

theorem upper (m : Memory s) (u : 0<p) (a : LogCheck.Universal (2^p+p+1) s h) :
    Anchored p s h :=
  (anchored_iff m h u).mpr (a _ (Nat.le_of_eq (cost p).1) (possible p))

end Foundations.Power
